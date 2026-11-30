"""Rung 1 Native Module-A Boolean Complexity Core (`units/complexity/circuit_mod_a.py`).

Pure `2LTT-SILICON-A` Module-A formalization (`axiom_mask = 0x0000`, `caps = 0`) with
ZERO `SilVM-0` inside any mathematical `Spec`:
  * Full binary basis `B2` (`OpB2 := (Bool x Bool) x (Bool x Bool)`, all 16 binary gates),
    monotone basis `{AND, OR}`, De Morgan / unate basis `U2 = B2 \\ {XOR, XNOR}`, and
    bounded-depth `AC^0` (Depth-2 DNF/CNF + general Depth-d unbounded fan-in circuits);
  * Pure DAG Boolean circuits `Circuit(n, s)` with strict topological acyclicity and
    pure `Nat.rec` wire-table evaluation `eval_circuit`;
  * Pure mathematical `3SAT`, `Clique(v, k)`, `Permanent`, and Resolution proof complexity;
  * Mandatory Ring-2 Anti-Vacuity Proofs (`ANTI-VAC-PVSNP-2a`, `ANTI-VAC-PVSNP-2b`,
    `ANTI-VAC-PVSNP-2b-param`, `ANTI-VAC-PVSNP-3`) at `axiom_mask = 0x0000`, `caps = 0`,
    certified by opposite-CCX `siv3_check_gcc_o2.exe == siv3.exe` parity.

100% pure-integer, zero floats, zero `bench/` imports.
"""

from __future__ import annotations

import ctypes
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402

Expr = B.Expr
ImportHandle = B.ImportHandle

# ---------------------------------------------------------------------------
# Frozen Paths, Magics & Basis Identifiers
# ---------------------------------------------------------------------------

FRONTIER_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\frontier_pvsnp")
C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

PVSNPCKT_MAGIC: int = 0x5056534E50434B54  # "PVSNPCKT"
PVSNP3ST_MAGIC: int = 0x5056534E50335354  # "PVSNP3ST"
PVSNPGEL_MAGIC: int = 0x5056534E5047454C  # "PVSNPGEL"

BASIS_B2: int = 0
BASIS_U2: int = 1
BASIS_MON: int = 2
BASIS_DNF_AC0: int = 3

TARGET_FN_CONST0: int = 0
TARGET_FN_PARITY: int = 1
TARGET_FN_MOD3_0: int = 2
TARGET_FN_MOD3_1: int = 3
TARGET_FN_MOD3_2: int = 4
TARGET_FN_TH2: int = 5
TARGET_FN_CLIQUE3: int = 6
TARGET_FN_MOD3_TREE_AND: int = 7

W64_MASK: int = (1 << 64) - 1
_OK_LINE_RE = re.compile(r"^OK ([0-9a-f]{64}) (\d+) (\d+)$")


# ---------------------------------------------------------------------------
# Frozen Pure-Integer WordSlice Packers (Matched by Clean-Room `oracle_pvsnp.py`)
# ---------------------------------------------------------------------------

def pack_circuit_slice(
    n_vars: int,
    basis_id: int,
    out_wire: int,
    target_fn_id: int,
    expected_tt: int,
    gates: Sequence[Tuple[int, int, int]],
) -> Tuple[int, ...]:
    """Pack circuit witness into canonical `PVSNPCKT` WordSlice words."""
    words: List[int] = [
        PVSNPCKT_MAGIC,
        1,
        int(n_vars) & W64_MASK,
        len(gates) & W64_MASK,
        int(basis_id) & W64_MASK,
        int(out_wire) & W64_MASK,
        int(target_fn_id) & W64_MASK,
        int(expected_tt) & W64_MASK,
    ]
    for op, in1, in2 in gates:
        w = (int(op) & 0xF) | ((int(in1) & 0xFFFF) << 4) | ((int(in2) & 0xFFFF) << 20)
        words.append(w & W64_MASK)
    return tuple(words)


def pack_sat3_slice(
    n_vars: int,
    clauses: Sequence[Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]],
    witness_bits: int,
) -> Tuple[int, ...]:
    """Pack 3-CNF + assignment witness into canonical `PVSNP3ST` WordSlice words.

    Each literal is `(neg_flag: 0|1, var_idx: int)`.
    """
    words: List[int] = [
        PVSNP3ST_MAGIC,
        1,
        int(n_vars) & W64_MASK,
        len(clauses) & W64_MASK,
        int(witness_bits) & W64_MASK,
    ]
    for l0, l1, l2 in clauses:
        p0 = (int(l0[0]) & 1) | ((int(l0[1]) & 0x7FFF) << 1)
        p1 = (int(l1[0]) & 1) | ((int(l1[1]) & 0x7FFF) << 1)
        p2 = (int(l2[0]) & 1) | ((int(l2[1]) & 0x7FFF) << 1)
        words.append((p0 | (p1 << 16) | (p2 << 32)) & W64_MASK)
    return tuple(words)


def pack_gate_elim_slice(
    basis_id: int,
    family_id: int,
    slope_num: int,
    slope_den: int,
    offset_c: int,
    base_n0: int,
    base_size_lb: int,
    branches: Sequence[Tuple[int, int, int, int]],
) -> Tuple[int, ...]:
    """Pack inductive gate-elimination case-tree certificate into `PVSNPGEL` words.

    Each branch is `(branch_id, vars_removed, gates_eliminated, branch_kind)`.
    """
    words: List[int] = [
        PVSNPGEL_MAGIC,
        1,
        int(basis_id) & W64_MASK,
        int(family_id) & W64_MASK,
        int(slope_num) & W64_MASK,
        int(slope_den) & W64_MASK,
        int(offset_c) & W64_MASK,
        int(base_n0) & W64_MASK,
        int(base_size_lb) & W64_MASK,
        len(branches) & W64_MASK,
    ]
    for bid, vrem, gelim, bkind in branches:
        w = (
            (int(bid) & 0xFF)
            | ((int(vrem) & 0xFF) << 8)
            | ((int(gelim) & 0xFF) << 16)
            | ((int(bkind) & 0xFF) << 24)
        )
        words.append(w & W64_MASK)
    return tuple(words)


# ---------------------------------------------------------------------------
# Opposite-CCX Dual-CPU Ring-2 Verifier (`siv3_check_gcc_o2.exe == siv3.exe`)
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


def verify_opposite_ccx_parity(slab_path: Path) -> Dict[str, Any]:
    """Run Checker A (C99) and Checker B (Rust) on opposite L3 CCXs with CSPRNG --nonce."""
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
    out_a, err_a = pa.communicate(timeout=180)
    out_b, err_b = pb.communicate(timeout=180)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    ma = _OK_LINE_RE.match(sa)
    mb = _OK_LINE_RE.match(sb)
    ok = (pa.returncode == 0 and pb.returncode == 0 and ma is not None and mb is not None and sa == sb)
    return {
        "ok": ok,
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "rc_a": pa.returncode,
        "rc_b": pb.returncode,
        "stdout_a": sa,
        "stdout_b": sb,
        "stderr_a": err_a.strip(),
        "stderr_b": err_b.strip(),
        "r_n": ma.group(1) if ok and ma else "",
        "units": int(ma.group(2)) if ok and ma else 0,
        "vm_steps": int(ma.group(3)) if ok and ma else 0,
        "wall_ns": wall_ns,
    }


# ---------------------------------------------------------------------------
# Pure Module-A Helper Macros (Zero `Expr.__call__` Pitfalls!)
# ---------------------------------------------------------------------------

def lam_const(dom: Expr, body: Expr) -> Expr:
    return B.lam("_", dom, lambda _: body)


def bool_if(res_ty: Expr, on_false: Expr, on_true: Expr, b: Expr) -> Expr:
    return B.bool_rec(lam_const(B.bool_t(), res_ty), on_false, on_true, b)


def not_f(a: Expr) -> Expr:
    return B.arrow(a, B.empty())


def and_f(a: Expr, b: Expr) -> Expr:
    return B.prod(a, b)


def pair_f(a: Expr, b: Expr, x: Expr, y: Expr) -> Expr:
    return B.pair(B.prod(a, b), x, y)


def or_f(a: Expr, b: Expr) -> Expr:
    return B.sigma("tag", B.bool_t(), lambda tag: bool_if(B.sort_f(0), a, b, tag))


def inl_f(a: Expr, b: Expr, x: Expr) -> Expr:
    return B.pair(or_f(a, b), B.false_v(), x)


def inr_f(a: Expr, b: Expr, y: Expr) -> Expr:
    return B.pair(or_f(a, b), B.true_v(), y)


def bool_not(b: Expr) -> Expr:
    return bool_if(B.bool_t(), B.true_v(), B.false_v(), b)


def bool_and(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), B.false_v(), b, a)


def bool_or(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), b, B.true_v(), a)


def bool_xor(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), b, bool_not(b), a)


def bool_eq(a: Expr, b: Expr) -> Expr:
    return bool_if(B.bool_t(), bool_not(b), b, a)


def bool_to_w64(b: Expr) -> Expr:
    return bool_if(B.w64(), B.w64_lit(0), B.w64_lit(1), b)


def exfalso_f(target_ty: Expr, e: Expr) -> Expr:
    return B.empty_rec(lam_const(B.empty(), target_ty), e)


# ---------------------------------------------------------------------------
# Pure Module-A Prelude (`CompPrelude`, All `KIND_DEF` Pure `OP_PI` Imports)
# ---------------------------------------------------------------------------

class CompPrelude:
    """Self-contained Module-A logic, Bool, Nat arithmetic/order & Pigeonhole prelude."""

    def __init__(self, sb: B.SlabBuilder, *, include_pigeonhole: bool = True) -> None:
        self.sb = sb

        self.d_transport = sb.add_import_def(
            B.pi(
                "A", B.sort_f(0),
                lambda a: B.pi(
                    "P", B.arrow(a, B.sort_f(0)),
                    lambda p: B.pis(
                        [("x", a), ("y", a)],
                        lambda x, y: B.arrow(B.idf(a, x, y), B.arrow(B.app(p, x), B.app(p, y))),
                    ),
                ),
            ),
            B.lam(
                "A", B.sort_f(0),
                lambda a: B.lam(
                    "P", B.arrow(a, B.sort_f(0)),
                    lambda p: B.lams(
                        [("x", a), ("y", a)],
                        lambda x, y: B.lam(
                            "eq", B.idf(a, x, y),
                            lambda eq: B.lam(
                                "px", B.app(p, x),
                                lambda px: B.j_f(
                                    a, x,
                                    B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.app(p, yv))),
                                    px, y, eq,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        self.d_sym = sb.add_import_def(
            B.pi("A", B.sort_f(0), lambda a: B.pis([("x", a), ("y", a)], lambda x, y: B.arrow(B.idf(a, x, y), B.idf(a, y, x)))),
            B.lam(
                "A", B.sort_f(0),
                lambda a: B.lams(
                    [("x", a), ("y", a)],
                    lambda x, y: B.lam(
                        "eq", B.idf(a, x, y),
                        lambda eq: B.j_f(
                            a, x,
                            B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.idf(a, yv, x))),
                            B.refl_f(a, x), y, eq,
                        ),
                    ),
                ),
            ),
        )

        self.d_trans = sb.add_import_def(
            B.pi(
                "A", B.sort_f(0),
                lambda a: B.pis(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.arrow(B.idf(a, x, y), B.arrow(B.idf(a, y, z), B.idf(a, x, z))),
                ),
            ),
            B.lam(
                "A", B.sort_f(0),
                lambda a: B.lams(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.lam(
                        "p", B.idf(a, x, y),
                        lambda p: B.lam(
                            "q", B.idf(a, y, z),
                            lambda q: B.j_f(
                                a, y,
                                B.lam("zv", a, lambda zv: lam_const(B.idf(a, y, zv), B.idf(a, x, zv))),
                                p, z, q,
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
                    "f", B.arrow(a, b),
                    lambda f: B.pis(
                        [("x", a), ("y", a)],
                        lambda x, y: B.arrow(B.idf(a, x, y), B.idf(b, B.app(f, x), B.app(f, y))),
                    ),
                ),
            ),
            B.lams(
                [("A", B.sort_f(0)), ("B", B.sort_f(0))],
                lambda a, b: B.lam(
                    "f", B.arrow(a, b),
                    lambda f: B.lams(
                        [("x", a), ("y", a)],
                        lambda x, y: B.lam(
                            "p", B.idf(a, x, y),
                            lambda p: B.j_f(
                                a, x,
                                B.lam("yv", a, lambda yv: lam_const(B.idf(a, x, yv), B.idf(b, B.app(f, x), B.app(f, yv)))),
                                B.refl_f(b, B.app(f, x)), y, p,
                            ),
                        ),
                    ),
                ),
            ),
        )

        self.d_true_ne_false = sb.add_import_def(
            B.arrow(B.idf(B.bool_t(), B.true_v(), B.false_v()), B.empty()),
            B.lam(
                "h", B.idf(B.bool_t(), B.true_v(), B.false_v()),
                lambda h: self.transport(
                    B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.sort_f(0), B.empty(), B.unit(), b)),
                    B.true_v(), B.false_v(), h, B.tt(),
                ),
            ),
        )

        self.d_false_ne_true = sb.add_import_def(
            B.arrow(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.empty()),
            B.lam(
                "h", B.idf(B.bool_t(), B.false_v(), B.true_v()),
                lambda h: self.transport(
                    B.bool_t(),
                    B.lam("b", B.bool_t(), lambda b: bool_if(B.sort_f(0), B.unit(), B.empty(), b)),
                    B.false_v(), B.true_v(), h, B.tt(),
                ),
            ),
        )

        self.d_bool_cases_eq = sb.add_import_def(
            B.pis(
                [("b", B.bool_t()), ("R", B.sort_f(0))],
                lambda b, r: B.arrow(
                    B.arrow(B.idf(B.bool_t(), b, B.false_v()), r),
                    B.arrow(B.arrow(B.idf(B.bool_t(), b, B.true_v()), r), r),
                ),
            ),
            B.lams(
                [("b", B.bool_t()), ("R", B.sort_f(0))],
                lambda b, r: B.lam(
                    "ff", B.arrow(B.idf(B.bool_t(), b, B.false_v()), r),
                    lambda ff: B.lam(
                        "ft", B.arrow(B.idf(B.bool_t(), b, B.true_v()), r),
                        lambda ft: B.app(
                            B.bool_rec(B.lam("x", B.bool_t(), lambda x: B.arrow(B.idf(B.bool_t(), b, x), r)), ff, ft, b),
                            B.refl_f(B.bool_t(), b),
                        ),
                    ),
                ),
            ),
        )

        self.d_or_elim = sb.add_import_def(
            B.pis(
                [("A", B.sort_f(0)), ("B", B.sort_f(0)), ("C", B.sort_f(0))],
                lambda a, b, c: B.arrow(B.arrow(a, c), B.arrow(B.arrow(b, c), B.arrow(or_f(a, b), c))),
            ),
            B.lams(
                [("A", B.sort_f(0)), ("B", B.sort_f(0)), ("C", B.sort_f(0))],
                lambda a, b, c: B.lam(
                    "fl", B.arrow(a, c),
                    lambda fl: B.lam(
                        "fr", B.arrow(b, c),
                        lambda fr: B.lam(
                            "e", or_f(a, b),
                            lambda e: B.app(
                                B.bool_rec(B.lam("tag", B.bool_t(), lambda tag: B.arrow(bool_if(B.sort_f(0), a, b, tag), c)), fl, fr, B.fst(e)),
                                B.snd(e),
                            ),
                        ),
                    ),
                ),
            ),
        )

        # Bool algebraic helper lemmas
        self.d_bool_xor_not_r = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), bool_xor(a, bool_not(b)), bool_not(bool_xor(a, b)))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_xor(av, bool_not(b)), bool_not(bool_xor(av, b)))),
                    B.refl_f(B.bool_t(), bool_not(b)),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bool_not(bool_not(bv)), bool_not(bool_not(bv)))),
                        B.refl_f(B.bool_t(), B.false_v()),
                        B.refl_f(B.bool_t(), B.true_v()),
                        b,
                    ),
                    a,
                ),
            ),
        )
        self.d_bool_xor_not_l = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), bool_xor(bool_not(a), b), bool_not(bool_xor(a, b)))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), bool_xor(bool_not(av), b), bool_not(bool_xor(av, b)))),
                    B.refl_f(B.bool_t(), bool_not(b)),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), bv, bool_not(bool_not(bv)))),
                        B.refl_f(B.bool_t(), B.false_v()),
                        B.refl_f(B.bool_t(), B.true_v()),
                        b,
                    ),
                    a,
                ),
            ),
        )
        self.d_bool_not_eq_absurd = sb.add_import_def(
            B.pi("b", B.bool_t(), lambda b: B.arrow(B.idf(B.bool_t(), b, bool_not(b)), B.empty())),
            B.lam(
                "b", B.bool_t(),
                lambda b: B.bool_rec(
                    B.lam("bv", B.bool_t(), lambda bv: B.arrow(B.idf(B.bool_t(), bv, bool_not(bv)), B.empty())),
                    B.const(self.d_false_ne_true),
                    B.const(self.d_true_ne_false),
                    b,
                ),
            ),
        )
        self.d_bool_eq_sound = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.arrow(B.idf(B.bool_t(), bool_eq(a, b), B.true_v()), B.idf(B.bool_t(), a, b))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.arrow(B.idf(B.bool_t(), bool_eq(av, b), B.true_v()), B.idf(B.bool_t(), av, b))),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.arrow(B.idf(B.bool_t(), bool_not(bv), B.true_v()), B.idf(B.bool_t(), B.false_v(), bv))),
                        B.lam("_", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda _: B.refl_f(B.bool_t(), B.false_v())),
                        B.lam("h", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda h: exfalso_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), self.false_ne_true(h))),
                        b,
                    ),
                    B.lam("h", B.idf(B.bool_t(), b, B.true_v()), lambda h: self.sym(B.bool_t(), b, B.true_v(), h)),
                    a,
                ),
            ),
        )
        self.d_bool_and_elim = sb.add_import_def(
            B.pis(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.arrow(B.idf(B.bool_t(), bool_and(a, b), B.true_v()), and_f(B.idf(B.bool_t(), a, B.true_v()), B.idf(B.bool_t(), b, B.true_v()))),
            ),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.arrow(B.idf(B.bool_t(), bool_and(av, b), B.true_v()), and_f(B.idf(B.bool_t(), av, B.true_v()), B.idf(B.bool_t(), b, B.true_v())))),
                    B.lam("h", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda h: exfalso_f(and_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v())), self.false_ne_true(h))),
                    B.lam("h", B.idf(B.bool_t(), b, B.true_v()), lambda h: pair_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), B.refl_f(B.bool_t(), B.true_v()), h)),
                    a,
                ),
            ),
        )
        self.d_bool_or_elim_true = sb.add_import_def(
            B.pis(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.arrow(B.idf(B.bool_t(), bool_or(a, b), B.true_v()), or_f(B.idf(B.bool_t(), a, B.true_v()), B.idf(B.bool_t(), b, B.true_v()))),
            ),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.arrow(B.idf(B.bool_t(), bool_or(av, b), B.true_v()), or_f(B.idf(B.bool_t(), av, B.true_v()), B.idf(B.bool_t(), b, B.true_v())))),
                    B.lam("h", B.idf(B.bool_t(), b, B.true_v()), lambda h: inr_f(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), h)),
                    B.lam("_", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda _: inl_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), B.idf(B.bool_t(), b, B.true_v()), B.refl_f(B.bool_t(), B.true_v()))),
                    a,
                ),
            ),
        )

        # Nat operations (pure Module A, zero SilVM-0!)
        self.nat_add = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.nat())),
            B.lam("a", B.nat(), lambda a: B.lam("b", B.nat(), lambda b: B.nat_rec(lam_const(B.nat(), B.nat()), b, B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: B.succ(acc))), a))),
        )
        self.nat_mul = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.nat())),
            B.lam("a", B.nat(), lambda a: B.lam("b", B.nat(), lambda b: B.nat_rec(lam_const(B.nat(), B.nat()), B.zero(), B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: self.add(b, acc))), a))),
        )
        self.nat_pow = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.nat())),
            B.lam("base", B.nat(), lambda base: B.lam("e", B.nat(), lambda e: B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(1), B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: self.mul(base, acc))), e))),
        )
        self.nat_pow2 = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam("n", B.nat(), lambda n: B.nat_rec(lam_const(B.nat(), B.nat()), B.nat_lit(1), B.lam("_", B.nat(), lambda _: B.lam("acc", B.nat(), lambda acc: self.add(acc, acc))), n)),
        )
        self.nat_pred = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam("n", B.nat(), lambda n: B.nat_rec(lam_const(B.nat(), B.nat()), B.zero(), B.lam("k", B.nat(), lambda k: lam_const(B.nat(), k)), n)),
        )
        self.nat_is_zero = sb.add_import_def(
            B.arrow(B.nat(), B.bool_t()),
            B.lam("n", B.nat(), lambda n: B.nat_rec(lam_const(B.nat(), B.bool_t()), B.true_v(), lam_const(B.nat(), lam_const(B.bool_t(), B.false_v())), n)),
        )
        self.nat_eq_b = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.bool_t())),
            B.lam(
                "a", B.nat(),
                lambda a: B.nat_rec(
                    lam_const(B.nat(), B.arrow(B.nat(), B.bool_t())),
                    B.const(self.nat_is_zero),
                    B.lam(
                        "_", B.nat(),
                        lambda _: B.lam(
                            "ih", B.arrow(B.nat(), B.bool_t()),
                            lambda ih: B.lam(
                                "b", B.nat(),
                                lambda b: B.nat_rec(
                                    lam_const(B.nat(), B.bool_t()),
                                    B.false_v(),
                                    B.lam("b0", B.nat(), lambda b0: lam_const(B.bool_t(), B.app(ih, b0))),
                                    b,
                                ),
                            ),
                        ),
                    ),
                    a,
                ),
            ),
        )
        self.nat_mod3 = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "n", B.nat(),
                lambda n: B.nat_rec(
                    lam_const(B.nat(), B.nat()),
                    B.zero(),
                    B.lam(
                        "_", B.nat(),
                        lambda _: B.lam(
                            "r", B.nat(),
                            lambda r: B.nat_rec(
                                lam_const(B.nat(), B.nat()),
                                B.nat_lit(1),
                                B.lam(
                                    "r1", B.nat(),
                                    lambda r1: lam_const(
                                        B.nat(),
                                        B.nat_rec(
                                            lam_const(B.nat(), B.nat()),
                                            B.nat_lit(2),
                                            lam_const(B.nat(), lam_const(B.nat(), B.zero())),
                                            r1,
                                        ),
                                    ),
                                ),
                                r,
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        self.nat_div2 = sb.add_import_def(
            B.arrow(B.nat(), B.nat()),
            B.lam(
                "n", B.nat(),
                lambda n: B.fst(
                    B.nat_rec(
                        lam_const(B.nat(), B.prod(B.nat(), B.bool_t())),
                        pair_f(B.nat(), B.bool_t(), B.zero(), B.false_v()),
                        B.lam(
                            "_", B.nat(),
                            lambda _: B.lam(
                                "st", B.prod(B.nat(), B.bool_t()),
                                lambda st: B.bool_rec(
                                    lam_const(B.bool_t(), B.prod(B.nat(), B.bool_t())),
                                    pair_f(B.nat(), B.bool_t(), B.fst(st), B.true_v()),
                                    pair_f(B.nat(), B.bool_t(), B.succ(B.fst(st)), B.false_v()),
                                    B.snd(st),
                                ),
                            ),
                        ),
                        n,
                    )
                ),
            ),
        )
        self.nat_mod2_b = sb.add_import_def(
            B.arrow(B.nat(), B.bool_t()),
            B.lam("n", B.nat(), lambda n: B.nat_rec(lam_const(B.nat(), B.bool_t()), B.false_v(), B.lam("_", B.nat(), lambda _: B.lam("b", B.bool_t(), lambda b: bool_not(b))), n)),
        )
        self.w64_of_nat = sb.add_import_def(
            B.arrow(B.nat(), B.w64()),
            B.lam(
                "n", B.nat(),
                lambda n: B.nat_rec(
                    lam_const(B.nat(), B.w64()),
                    B.w64_lit(0),
                    B.lam("_", B.nat(), lambda _: B.lam("acc", B.w64(), lambda acc: B.w64_add_lo(acc, B.w64_lit(1), B.w64_lit(0)))),
                    n,
                ),
            ),
        )

        # Core Nat equality & order lemmas
        self.nat_add_zero_r = self._def_nat_add_zero_r()
        self.nat_add_succ_r = self._def_nat_add_succ_r()
        self.nat_add_assoc = self._def_nat_add_assoc()
        self.nat_add_comm = self._def_nat_add_comm()
        self.nat_succ_inj = self._def_nat_succ_inj()
        self.nat_zero_ne_succ = self._def_nat_zero_ne_succ()
        self.nat_le_refl_d = self._def_nat_le_refl()
        self.nat_le_trans_d = self._def_nat_le_trans()
        self.nat_le_succ_r_d = self._def_nat_le_succ_r()
        self.nat_le_pred_both_d = self._def_nat_le_pred_both()
        self.nat_not_succ_le_zero_d = self._def_nat_not_succ_le_zero()
        self.nat_le_mono_add_d = self._def_nat_le_mono_add()
        self.nat_lt_irrefl_d = self._def_nat_lt_irrefl()
        self.nat_eq_b_refl_d = self._def_nat_eq_b_refl()
        self.nat_eq_b_sound_d = self._def_nat_eq_b_sound()
        self.nat_eq_dec_d = self._def_nat_eq_dec()
        self.nat_lt_succ_cases_d = self._def_nat_lt_succ_cases()
        self.nat_eq_b_false_of_ne_d = self._def_nat_eq_b_false_of_ne()

        if include_pigeonhole:
            self.pigeonhole_d = self._def_pigeonhole()
        else:
            self.pigeonhole_d = None

    # --- Shorthands ---
    def transport(self, ty: Expr, pred: Expr, x: Expr, y: Expr, eq_xy: Expr, px: Expr) -> Expr:
        return B.app(B.const(self.d_transport), ty, pred, x, y, eq_xy, px)

    def sym(self, ty: Expr, x: Expr, y: Expr, p: Expr) -> Expr:
        return B.app(B.const(self.d_sym), ty, x, y, p)

    def trans(self, ty: Expr, x: Expr, y: Expr, z: Expr, p: Expr, q: Expr) -> Expr:
        return B.app(B.const(self.d_trans), ty, x, y, z, p, q)

    def cong(self, ty_a: Expr, ty_b: Expr, fn: Expr, x: Expr, y: Expr, p: Expr) -> Expr:
        return B.app(B.const(self.d_cong), ty_a, ty_b, fn, x, y, p)

    def true_ne_false(self, h: Expr) -> Expr:
        return B.app(B.const(self.d_true_ne_false), h)

    def false_ne_true(self, h: Expr) -> Expr:
        return B.app(B.const(self.d_false_ne_true), h)

    def bool_cases_eq(self, b: Expr, r: Expr, ff: Callable[[Expr], Expr], ft: Callable[[Expr], Expr]) -> Expr:
        return B.app(B.const(self.d_bool_cases_eq), b, r, B.lam("hf", B.idf(B.bool_t(), b, B.false_v()), ff), B.lam("ht", B.idf(B.bool_t(), b, B.true_v()), ft))

    def or_elim(self, a: Expr, b: Expr, c: Expr, fl: Expr, fr: Expr, e: Expr) -> Expr:
        return B.app(B.const(self.d_or_elim), a, b, c, fl, fr, e)

    def add(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_add), a, b)

    def mul(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_mul), a, b)

    def pow(self, b: Expr, e: Expr) -> Expr:
        return B.app(B.const(self.nat_pow), b, e)

    def pow2(self, n: Expr) -> Expr:
        return B.app(B.const(self.nat_pow2), n)

    def pred(self, n: Expr) -> Expr:
        return B.app(B.const(self.nat_pred), n)

    def eq_b(self, a: Expr, b: Expr) -> Expr:
        return B.app(B.const(self.nat_eq_b), a, b)

    def mod3(self, n: Expr) -> Expr:
        return B.app(B.const(self.nat_mod3), n)

    def div2(self, n: Expr) -> Expr:
        return B.app(B.const(self.nat_div2), n)

    def mod2_b(self, n: Expr) -> Expr:
        return B.app(B.const(self.nat_mod2_b), n)

    def w64_nat(self, n: Expr) -> Expr:
        return B.app(B.const(self.w64_of_nat), n)

    def nat_le(self, a: Expr, b: Expr) -> Expr:
        return B.sigma("d", B.nat(), lambda d: B.idf(B.nat(), self.add(a, d), b))

    def nat_lt(self, a: Expr, b: Expr) -> Expr:
        return self.nat_le(B.succ(a), b)

    def nat_le_const(self, a_int: int, b_int: int) -> Expr:
        assert a_int <= b_int
        diff = b_int - a_int
        return B.pair(self.nat_le(B.nat_lit(a_int), B.nat_lit(b_int)), B.nat_lit(diff), B.refl_f(B.nat(), B.nat_lit(b_int)))

    def nat_lt_const(self, a_int: int, b_int: int) -> Expr:
        assert a_int < b_int
        return self.nat_le_const(a_int + 1, b_int)

    def contradict_le_const(self, a_int: int, b_int: int, h_le: Expr) -> Expr:
        """Prove `Empty` from `h_le : NatLe a_int b_int` when `a_int > b_int`."""
        assert a_int > b_int
        cur_a, cur_b, cur_h = a_int, b_int, h_le
        while cur_b > 0:
            cur_h = B.app(B.const(self.nat_le_pred_both_d), B.nat_lit(cur_a - 1), B.nat_lit(cur_b - 1), cur_h)
            cur_a -= 1
            cur_b -= 1
        return B.app(B.const(self.nat_not_succ_le_zero_d), B.nat_lit(cur_a - 1), cur_h)

    # --- Internal Verified Nat Lemmas ---
    def _def_nat_add_zero_r(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: B.idf(B.nat(), self.add(a, B.zero()), a))
        body = B.lam(
            "a", B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(k, B.zero()), k)),
                B.refl_f(B.nat(), B.zero()),
                B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.nat(), self.add(k, B.zero()), k), lambda ih: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, B.zero()), k, ih))),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_succ_r(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.idf(B.nat(), self.add(a, B.succ(b)), B.succ(self.add(a, b))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(k, B.succ(b)), B.succ(self.add(k, b)))),
                B.refl_f(B.nat(), B.succ(b)),
                B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.nat(), self.add(k, B.succ(b)), B.succ(self.add(k, b))), lambda ih: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, B.succ(b)), B.succ(self.add(k, b)), ih))),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_assoc(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.idf(B.nat(), self.add(self.add(a, b), c), self.add(a, self.add(b, c))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(self.add(k, b), c), self.add(k, self.add(b, c)))),
                B.refl_f(B.nat(), self.add(b, c)),
                B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.nat(), self.add(self.add(k, b), c), self.add(k, self.add(b, c))), lambda ih: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(self.add(k, b), c), self.add(k, self.add(b, c)), ih))),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_add_comm(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.idf(B.nat(), self.add(a, b), self.add(b, a)))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.nat(), self.add(k, b), self.add(b, k))),
                self.sym(B.nat(), self.add(b, B.zero()), b, B.app(B.const(self.nat_add_zero_r), b)),
                B.lam(
                    "k", B.nat(),
                    lambda k: B.lam(
                        "ih", B.idf(B.nat(), self.add(k, b), self.add(b, k)),
                        lambda ih: self.trans(
                            B.nat(), B.succ(self.add(k, b)), B.succ(self.add(b, k)), self.add(b, B.succ(k)),
                            self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(k, b), self.add(b, k), ih),
                            self.sym(B.nat(), self.add(b, B.succ(k)), B.succ(self.add(b, k)), B.app(B.const(self.nat_add_succ_r), b, k)),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_succ_inj(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(B.idf(B.nat(), B.succ(a), B.succ(b)), B.idf(B.nat(), a, b)))
        body = B.lams([("a", B.nat()), ("b", B.nat())], lambda a, b: B.lam("h", B.idf(B.nat(), B.succ(a), B.succ(b)), lambda h: self.cong(B.nat(), B.nat(), B.const(self.nat_pred), B.succ(a), B.succ(b), h)))
        return self.sb.add_import_def(ty, body)

    def _def_nat_zero_ne_succ(self) -> ImportHandle:
        ty = B.pi("n", B.nat(), lambda n: B.arrow(B.idf(B.nat(), B.zero(), B.succ(n)), B.empty()))
        body = B.lam("n", B.nat(), lambda n: B.lam("h", B.idf(B.nat(), B.zero(), B.succ(n)), lambda h: self.true_ne_false(self.cong(B.nat(), B.bool_t(), B.const(self.nat_is_zero), B.zero(), B.succ(n), h))))
        return self.sb.add_import_def(ty, body)

    def _def_nat_le_refl(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: self.nat_le(a, a))
        body = B.lam("a", B.nat(), lambda a: B.pair(self.nat_le(a, a), B.zero(), B.app(B.const(self.nat_add_zero_r), a)))
        return self.sb.add_import_def(ty, body)

    def _def_nat_le_trans(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat()), ("c", B.nat())], lambda a, b, c: B.arrow(self.nat_le(a, b), B.arrow(self.nat_le(b, c), self.nat_le(a, c))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat())],
            lambda a, b, c: B.lam(
                "hab", self.nat_le(a, b),
                lambda hab: B.lam(
                    "hbc", self.nat_le(b, c),
                    lambda hbc: B.pair(
                        self.nat_le(a, c),
                        self.add(B.fst(hab), B.fst(hbc)),
                        self.trans(
                            B.nat(), self.add(a, self.add(B.fst(hab), B.fst(hbc))), self.add(self.add(a, B.fst(hab)), B.fst(hbc)), c,
                            self.sym(B.nat(), self.add(self.add(a, B.fst(hab)), B.fst(hbc)), self.add(a, self.add(B.fst(hab), B.fst(hbc))), B.app(B.const(self.nat_add_assoc), a, B.fst(hab), B.fst(hbc))),
                            self.trans(
                                B.nat(), self.add(self.add(a, B.fst(hab)), B.fst(hbc)), self.add(b, B.fst(hbc)), c,
                                self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(x, B.fst(hbc))), self.add(a, B.fst(hab)), b, B.snd(hab)),
                                B.snd(hbc),
                            ),
                        ),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_le_succ_r(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(self.nat_le(a, b), self.nat_le(a, B.succ(b))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.lam(
                "h", self.nat_le(a, b),
                lambda h: B.pair(
                    self.nat_le(a, B.succ(b)),
                    B.succ(B.fst(h)),
                    self.trans(
                        B.nat(), self.add(a, B.succ(B.fst(h))), B.succ(self.add(a, B.fst(h))), B.succ(b),
                        B.app(B.const(self.nat_add_succ_r), a, B.fst(h)),
                        self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), self.add(a, B.fst(h)), b, B.snd(h)),
                    ),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_le_pred_both(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(self.nat_le(B.succ(a), B.succ(b)), self.nat_le(a, b)))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.lam(
                "h", self.nat_le(B.succ(a), B.succ(b)),
                lambda h: B.pair(self.nat_le(a, b), B.fst(h), B.app(B.const(self.nat_succ_inj), self.add(a, B.fst(h)), b, B.snd(h))),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_not_succ_le_zero(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: B.arrow(self.nat_le(B.succ(a), B.zero()), B.empty()))
        body = B.lam(
            "a", B.nat(),
            lambda a: B.lam(
                "h", self.nat_le(B.succ(a), B.zero()),
                lambda h: B.app(B.const(self.nat_zero_ne_succ), self.add(a, B.fst(h)), self.sym(B.nat(), B.succ(self.add(a, B.fst(h))), B.zero(), B.snd(h))),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_le_mono_add(self) -> ImportHandle:
        ty = B.pis(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())],
            lambda a, b, c, d: B.arrow(self.nat_le(a, b), B.arrow(self.nat_le(c, d), self.nat_le(self.add(a, c), self.add(b, d)))),
        )

        def mk(a: Expr, b: Expr, c: Expr, d: Expr, hab: Expr, hcd: Expr) -> Expr:
            # (a + c) + (d1 + d2) = (a + d1) + (c + d2) = b + d
            d1, d2 = B.fst(hab), B.fst(hcd)
            s1 = B.app(B.const(self.nat_add_assoc), a, c, self.add(d1, d2))
            s2_a = self.sym(B.nat(), self.add(self.add(c, d1), d2), self.add(c, self.add(d1, d2)), B.app(B.const(self.nat_add_assoc), c, d1, d2))
            s2_b = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(x, d2)), self.add(c, d1), self.add(d1, c), B.app(B.const(self.nat_add_comm), c, d1))
            s2_c = B.app(B.const(self.nat_add_assoc), d1, c, d2)
            s2_mid = self.trans(B.nat(), self.add(c, self.add(d1, d2)), self.add(self.add(c, d1), d2), self.add(self.add(d1, c), d2), s2_a, s2_b)
            s2 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(a, x)), self.add(c, self.add(d1, d2)), self.add(d1, self.add(c, d2)), self.trans(B.nat(), self.add(c, self.add(d1, d2)), self.add(self.add(d1, c), d2), self.add(d1, self.add(c, d2)), s2_mid, s2_c))
            s3 = self.sym(B.nat(), self.add(self.add(a, d1), self.add(c, d2)), self.add(a, self.add(d1, self.add(c, d2))), B.app(B.const(self.nat_add_assoc), a, d1, self.add(c, d2)))
            s4 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(x, self.add(c, d2))), self.add(a, d1), b, B.snd(hab))
            s5 = self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: self.add(b, x)), self.add(c, d2), d, B.snd(hcd))
            t12 = self.trans(B.nat(), self.add(self.add(a, c), self.add(d1, d2)), self.add(a, self.add(c, self.add(d1, d2))), self.add(a, self.add(d1, self.add(c, d2))), s1, s2)
            t34 = self.trans(B.nat(), self.add(a, self.add(d1, self.add(c, d2))), self.add(self.add(a, d1), self.add(c, d2)), self.add(b, self.add(c, d2)), s3, s4)
            t14 = self.trans(B.nat(), self.add(self.add(a, c), self.add(d1, d2)), self.add(a, self.add(d1, self.add(c, d2))), self.add(b, self.add(c, d2)), t12, t34)
            eq_tot = self.trans(B.nat(), self.add(self.add(a, c), self.add(d1, d2)), self.add(b, self.add(c, d2)), self.add(b, d), t14, s5)
            return B.pair(self.nat_le(self.add(a, c), self.add(b, d)), self.add(d1, d2), eq_tot)

        body = B.lams(
            [("a", B.nat()), ("b", B.nat()), ("c", B.nat()), ("d", B.nat())],
            lambda a, b, c, d: B.lam("hab", self.nat_le(a, b), lambda hab: B.lam("hcd", self.nat_le(c, d), lambda hcd: mk(a, b, c, d, hab, hcd))),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_lt_irrefl(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: B.arrow(self.nat_lt(a, a), B.empty()))
        body = B.lam(
            "a", B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.arrow(self.nat_lt(k, k), B.empty())),
                B.lam("h", self.nat_le(B.nat_lit(1), B.zero()), lambda h: B.app(B.const(self.nat_not_succ_le_zero_d), B.zero(), h)),
                B.lam(
                    "k", B.nat(),
                    lambda k: B.lam(
                        "ih", B.arrow(self.nat_lt(k, k), B.empty()),
                        lambda ih: B.lam(
                            "h", self.nat_lt(B.succ(k), B.succ(k)),
                            lambda h: B.app(ih, B.app(B.const(self.nat_le_pred_both_d), B.succ(k), k, h)),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_eq_b_refl(self) -> ImportHandle:
        ty = B.pi("a", B.nat(), lambda a: B.idf(B.bool_t(), self.eq_b(a, a), B.true_v()))
        body = B.lam(
            "a", B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.idf(B.bool_t(), self.eq_b(k, k), B.true_v())),
                B.refl_f(B.bool_t(), B.true_v()),
                B.lam("k", B.nat(), lambda k: B.lam("ih", B.idf(B.bool_t(), self.eq_b(k, k), B.true_v()), lambda ih: ih)),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_eq_b_sound(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(B.idf(B.bool_t(), self.eq_b(a, b), B.true_v()), B.idf(B.nat(), a, b)))
        body = B.lam(
            "a", B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.pi("b", B.nat(), lambda b: B.arrow(B.idf(B.bool_t(), self.eq_b(k, b), B.true_v()), B.idf(B.nat(), k, b)))),
                B.lam(
                    "b", B.nat(),
                    lambda b: B.nat_rec(
                        B.lam("m", B.nat(), lambda m: B.arrow(B.idf(B.bool_t(), self.eq_b(B.zero(), m), B.true_v()), B.idf(B.nat(), B.zero(), m))),
                        B.lam("_", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda _: B.refl_f(B.nat(), B.zero())),
                        B.lam("m", B.nat(), lambda m: lam_const(B.arrow(B.idf(B.bool_t(), self.eq_b(B.zero(), m), B.true_v()), B.idf(B.nat(), B.zero(), m)), B.lam("h", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda h: exfalso_f(B.idf(B.nat(), B.zero(), B.succ(m)), self.false_ne_true(h))))),
                        b,
                    ),
                ),
                B.lam(
                    "k", B.nat(),
                    lambda k: B.lam(
                        "ih", B.pi("b", B.nat(), lambda b: B.arrow(B.idf(B.bool_t(), self.eq_b(k, b), B.true_v()), B.idf(B.nat(), k, b))),
                        lambda ih: B.lam(
                            "b", B.nat(),
                            lambda b: B.nat_rec(
                                B.lam("m", B.nat(), lambda m: B.arrow(B.idf(B.bool_t(), self.eq_b(B.succ(k), m), B.true_v()), B.idf(B.nat(), B.succ(k), m))),
                                B.lam("h", B.idf(B.bool_t(), B.false_v(), B.true_v()), lambda h: exfalso_f(B.idf(B.nat(), B.succ(k), B.zero()), self.false_ne_true(h))),
                                B.lam("m", B.nat(), lambda m: lam_const(B.arrow(B.idf(B.bool_t(), self.eq_b(B.succ(k), m), B.true_v()), B.idf(B.nat(), B.succ(k), m)), B.lam("h", B.idf(B.bool_t(), self.eq_b(k, m), B.true_v()), lambda h: self.cong(B.nat(), B.nat(), B.lam("x", B.nat(), lambda x: B.succ(x)), k, m, B.app(ih, m, h))))),
                                b,
                            ),
                        ),
                    ),
                ),
                a,
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_eq_b_false_of_ne(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: B.arrow(not_f(B.idf(B.nat(), a, b)), B.idf(B.bool_t(), self.eq_b(a, b), B.false_v())))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: B.lam(
                "hne", not_f(B.idf(B.nat(), a, b)),
                lambda hne: self.bool_cases_eq(
                    self.eq_b(a, b),
                    B.idf(B.bool_t(), self.eq_b(a, b), B.false_v()),
                    lambda hf: hf,
                    lambda ht: exfalso_f(B.idf(B.bool_t(), self.eq_b(a, b), B.false_v()), B.app(hne, B.app(B.const(self.nat_eq_b_sound_d), a, b, ht))),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_eq_dec(self) -> ImportHandle:
        ty = B.pis([("a", B.nat()), ("b", B.nat())], lambda a, b: or_f(B.idf(B.nat(), a, b), not_f(B.idf(B.nat(), a, b))))
        body = B.lams(
            [("a", B.nat()), ("b", B.nat())],
            lambda a, b: self.bool_cases_eq(
                self.eq_b(a, b),
                or_f(B.idf(B.nat(), a, b), not_f(B.idf(B.nat(), a, b))),
                lambda hf: inr_f(
                    B.idf(B.nat(), a, b), not_f(B.idf(B.nat(), a, b)),
                    B.lam(
                        "heq", B.idf(B.nat(), a, b),
                        lambda heq: self.true_ne_false(
                            self.trans(
                                B.bool_t(), B.true_v(), self.eq_b(a, a), B.false_v(),
                                self.sym(B.bool_t(), self.eq_b(a, a), B.true_v(), B.app(B.const(self.nat_eq_b_refl_d), a)),
                                self.trans(B.bool_t(), self.eq_b(a, a), self.eq_b(a, b), B.false_v(), self.cong(B.nat(), B.bool_t(), B.lam("y", B.nat(), lambda y: self.eq_b(a, y)), a, b, heq), hf),
                            )
                        ),
                    ),
                ),
                lambda ht: inl_f(B.idf(B.nat(), a, b), not_f(B.idf(B.nat(), a, b)), B.app(B.const(self.nat_eq_b_sound_d), a, b, ht)),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_nat_lt_succ_cases(self) -> ImportHandle:
        # i < succ b -> (i = b) \/ (i < b)
        ty = B.pis([("i", B.nat()), ("b", B.nat())], lambda i, b: B.arrow(self.nat_lt(i, B.succ(b)), or_f(B.idf(B.nat(), i, b), self.nat_lt(i, b))))
        body = B.lams(
            [("i", B.nat()), ("b", B.nat())],
            lambda i, b: B.lam(
                "hlt", self.nat_lt(i, B.succ(b)),
                lambda hlt: B.app(
                    B.nat_rec(
                        B.lam("d", B.nat(), lambda d: B.arrow(B.idf(B.nat(), self.add(B.succ(i), d), B.succ(b)), or_f(B.idf(B.nat(), i, b), self.nat_lt(i, b)))),
                        B.lam(
                            "heq", B.idf(B.nat(), self.add(B.succ(i), B.zero()), B.succ(b)),
                            lambda heq: inl_f(
                                B.idf(B.nat(), i, b), self.nat_lt(i, b),
                                B.app(
                                    B.const(self.nat_succ_inj), i, b,
                                    self.trans(B.nat(), B.succ(i), self.add(B.succ(i), B.zero()), B.succ(b), self.sym(B.nat(), self.add(B.succ(i), B.zero()), B.succ(i), B.app(B.const(self.nat_add_zero_r), B.succ(i))), heq),
                                ),
                            ),
                        ),
                        B.lam(
                            "d0", B.nat(),
                            lambda d0: lam_const(
                                B.arrow(B.idf(B.nat(), self.add(B.succ(i), d0), B.succ(b)), or_f(B.idf(B.nat(), i, b), self.nat_lt(i, b))),
                                B.lam(
                                    "heq", B.idf(B.nat(), self.add(B.succ(i), B.succ(d0)), B.succ(b)),
                                    lambda heq: inr_f(
                                        B.idf(B.nat(), i, b), self.nat_lt(i, b),
                                        B.pair(
                                            self.nat_lt(i, b), d0,
                                            B.app(
                                                B.const(self.nat_succ_inj), self.add(B.succ(i), d0), b,
                                                self.trans(B.nat(), B.succ(self.add(B.succ(i), d0)), self.add(B.succ(i), B.succ(d0)), B.succ(b), self.sym(B.nat(), self.add(B.succ(i), B.succ(d0)), B.succ(self.add(B.succ(i), d0)), B.app(B.const(self.nat_add_succ_r), B.succ(i), d0)), heq),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        B.fst(hlt),
                    ),
                    B.snd(hlt),
                ),
            ),
        )
        return self.sb.add_import_def(ty, body)

    def _def_pigeonhole(self) -> ImportHandle:
        # Pigeonhole Principle:
        # Π (b a : Nat) (f : Nat -> Nat), (Π i, i < a -> f i < b) ->
        #   (Π i j, i < a -> j < a -> f i = f j -> i = j) -> a <= b
        fn_ty = B.arrow(B.nat(), B.nat())
        in_bnd = lambda a, b, f: B.pi("i", B.nat(), lambda i: B.arrow(self.nat_lt(i, a), self.nat_lt(B.app(f, i), b)))
        is_inj = lambda a, f: B.pis(
            [("i", B.nat()), ("j", B.nat())],
            lambda i, j: B.arrow(self.nat_lt(i, a), B.arrow(self.nat_lt(j, a), B.arrow(B.idf(B.nat(), B.app(f, i), B.app(f, j)), B.idf(B.nat(), i, j)))),
        )
        p_motive = lambda b: B.pi("a", B.nat(), lambda a: B.pi("f", fn_ty, lambda f: B.arrow(in_bnd(a, b, f), B.arrow(is_inj(a, f), self.nat_le(a, b)))))

        # Helper: i < a -> i < succ a
        lt_to_succ = lambda i, a, h: B.app(B.const(self.nat_le_succ_r_d), B.succ(i), a, h)
        # Helper: i < succ a -> i != a -> i < a
        lt_of_ne = lambda i, a, hlt, hne: self.or_elim(
            B.idf(B.nat(), i, a), self.nat_lt(i, a), self.nat_lt(i, a),
            B.lam("heq", B.idf(B.nat(), i, a), lambda heq: exfalso_f(self.nat_lt(i, a), B.app(hne, heq))),
            B.lam("hl", self.nat_lt(i, a), lambda hl: hl),
            B.app(B.const(self.nat_lt_succ_cases_d), i, a, hlt),
        )

        # Base b = 0
        base_pf = B.lam(
            "a", B.nat(),
            lambda a: B.nat_rec(
                B.lam("k", B.nat(), lambda k: B.pi("f", fn_ty, lambda f: B.arrow(in_bnd(k, B.zero(), f), B.arrow(is_inj(k, f), self.nat_le(k, B.zero()))))),
                B.lam("f", fn_ty, lambda f: B.lam("_hb", in_bnd(B.zero(), B.zero(), f), lambda _: B.lam("_hi", is_inj(B.zero(), f), lambda _: B.pair(self.nat_le(B.zero(), B.zero()), B.zero(), B.refl_f(B.nat(), B.zero()))))),
                B.lam(
                    "k", B.nat(),
                    lambda k: lam_const(
                        B.pi("f", fn_ty, lambda f: B.arrow(in_bnd(k, B.zero(), f), B.arrow(is_inj(k, f), self.nat_le(k, B.zero())))),
                        B.lam(
                            "f", fn_ty,
                            lambda f: B.lam(
                                "hb", in_bnd(B.succ(k), B.zero(), f),
                                lambda hb: B.lam(
                                    "_hi", is_inj(B.succ(k), f),
                                    lambda _: exfalso_f(
                                        self.nat_le(B.succ(k), B.zero()),
                                        B.app(B.const(self.nat_not_succ_le_zero_d), B.app(f, B.zero()), B.app(hb, B.zero(), B.pair(self.nat_lt(B.zero(), B.succ(k)), k, B.refl_f(B.nat(), B.succ(k))))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                a,
            ),
        )

        # Step b -> succ b (use KIND_DEF for lift_le & swap_fn so open terms never duplicate!)
        d_le_succ_both = self.sb.add_import_def(
            B.pis([("x", B.nat()), ("y", B.nat())], lambda x, y: B.arrow(self.nat_le(x, y), self.nat_le(B.succ(x), B.succ(y)))),
            B.lams(
                [("x", B.nat()), ("y", B.nat())],
                lambda x, y: B.lam(
                    "hle", self.nat_le(x, y),
                    lambda hle: B.pair(
                        self.nat_le(B.succ(x), B.succ(y)),
                        B.fst(hle),
                        self.cong(B.nat(), B.nat(), B.lam("u", B.nat(), lambda u: B.succ(u)), self.add(x, B.fst(hle)), y, B.snd(hle)),
                    ),
                ),
            ),
        )
        d_php_swap = self.sb.add_import_def(
            B.arrow(fn_ty, B.arrow(B.nat(), B.arrow(B.nat(), fn_ty))),
            B.lams(
                [("f", fn_ty), ("b", B.nat()), ("fk", B.nat()), ("i", B.nat())],
                lambda f, b, fk, i: bool_if(B.nat(), B.app(f, i), fk, self.eq_b(B.app(f, i), b)),
            ),
        )
        d_php_swap_eq_f = self.sb.add_import_def(
            B.pis(
                [("f", fn_ty), ("b", B.nat()), ("fk", B.nat()), ("i", B.nat())],
                lambda f, b, fk, i: B.arrow(B.idf(B.bool_t(), self.eq_b(B.app(f, i), b), B.false_v()), B.idf(B.nat(), B.app(B.const(d_php_swap), f, b, fk, i), B.app(f, i))),
            ),
            B.lams(
                [("f", fn_ty), ("b", B.nat()), ("fk", B.nat()), ("i", B.nat())],
                lambda f, b, fk, i: B.lam(
                    "hf", B.idf(B.bool_t(), self.eq_b(B.app(f, i), b), B.false_v()),
                    lambda hf: self.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), B.app(f, i), fk, c)), self.eq_b(B.app(f, i), b), B.false_v(), hf),
                ),
            ),
        )
        d_php_swap_eq_t = self.sb.add_import_def(
            B.pis(
                [("f", fn_ty), ("b", B.nat()), ("fk", B.nat()), ("i", B.nat())],
                lambda f, b, fk, i: B.arrow(B.idf(B.bool_t(), self.eq_b(B.app(f, i), b), B.true_v()), B.idf(B.nat(), B.app(B.const(d_php_swap), f, b, fk, i), fk)),
            ),
            B.lams(
                [("f", fn_ty), ("b", B.nat()), ("fk", B.nat()), ("i", B.nat())],
                lambda f, b, fk, i: B.lam(
                    "ht", B.idf(B.bool_t(), self.eq_b(B.app(f, i), b), B.true_v()),
                    lambda ht: self.cong(B.bool_t(), B.nat(), B.lam("c", B.bool_t(), lambda c: bool_if(B.nat(), B.app(f, i), fk, c)), self.eq_b(B.app(f, i), b), B.true_v(), ht),
                ),
            ),
        )
        d_php_swap_bnd = self.sb.add_import_def(
            B.pis(
                [("b", B.nat()), ("k", B.nat()), ("f", fn_ty)],
                lambda b, k, f: B.arrow(in_bnd(B.succ(k), B.succ(b), f), B.arrow(self.nat_lt(B.app(f, k), b), in_bnd(k, b, B.app(B.const(d_php_swap), f, b, B.app(f, k))))),
            ),
            B.lams(
                [("b", B.nat()), ("k", B.nat()), ("f", fn_ty)],
                lambda b, k, f: B.lam(
                    "hb", in_bnd(B.succ(k), B.succ(b), f),
                    lambda hb: B.lam(
                        "hfk_lt_b", self.nat_lt(B.app(f, k), b),
                        lambda hfk_lt_b: B.lam(
                            "i", B.nat(),
                            lambda i: B.lam(
                                "hi_lt", self.nat_lt(i, k),
                                lambda hi_lt: self.bool_cases_eq(
                                    self.eq_b(B.app(f, i), b),
                                    self.nat_lt(B.app(B.const(d_php_swap), f, b, B.app(f, k), i), b),
                                    lambda hf: self.transport(
                                        B.nat(), B.lam("v", B.nat(), lambda v: self.nat_lt(v, b)), B.app(f, i), B.app(B.const(d_php_swap), f, b, B.app(f, k), i),
                                        self.sym(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, i), B.app(B.const(d_php_swap_eq_f), f, b, B.app(f, k), i, hf)),
                                        lt_of_ne(
                                            B.app(f, i), b, B.app(hb, i, lt_to_succ(i, k, hi_lt)),
                                            B.lam(
                                                "heq", B.idf(B.nat(), B.app(f, i), b),
                                                lambda heq: self.true_ne_false(
                                                    self.trans(
                                                        B.bool_t(), B.true_v(), self.eq_b(b, b), B.false_v(),
                                                        self.sym(B.bool_t(), self.eq_b(b, b), B.true_v(), B.app(B.const(self.nat_eq_b_refl_d), b)),
                                                        self.trans(B.bool_t(), self.eq_b(b, b), self.eq_b(B.app(f, i), b), B.false_v(), self.cong(B.nat(), B.bool_t(), B.lam("u", B.nat(), lambda u: self.eq_b(u, b)), b, B.app(f, i), self.sym(B.nat(), B.app(f, i), b, heq)), hf),
                                                    )
                                                ),
                                            ),
                                        ),
                                    ),
                                    lambda ht: self.transport(
                                        B.nat(), B.lam("v", B.nat(), lambda v: self.nat_lt(v, b)), B.app(f, k), B.app(B.const(d_php_swap), f, b, B.app(f, k), i),
                                        self.sym(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, k), B.app(B.const(d_php_swap_eq_t), f, b, B.app(f, k), i, ht)),
                                        hfk_lt_b,
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        d_php_swap_inj = self.sb.add_import_def(
            B.pis(
                [("b", B.nat()), ("k", B.nat()), ("f", fn_ty)],
                lambda b, k, f: B.arrow(is_inj(B.succ(k), f), is_inj(k, B.app(B.const(d_php_swap), f, b, B.app(f, k)))),
            ),
            B.lams(
                [("b", B.nat()), ("k", B.nat()), ("f", fn_ty)],
                lambda b, k, f: B.lam(
                    "hi", is_inj(B.succ(k), f),
                    lambda hi: B.lams(
                        [("i", B.nat()), ("j", B.nat())],
                        lambda i, j: B.lam(
                            "hi_lt", self.nat_lt(i, k),
                            lambda hi_lt: B.lam(
                                "hj_lt", self.nat_lt(j, k),
                                lambda hj_lt: B.lam(
                                    "hgeq", B.idf(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(B.const(d_php_swap), f, b, B.app(f, k), j)),
                                    lambda hgeq: self.bool_cases_eq(
                                        self.eq_b(B.app(f, i), b),
                                        B.idf(B.nat(), i, j),
                                        lambda hci_f: self.bool_cases_eq(
                                            self.eq_b(B.app(f, j), b),
                                            B.idf(B.nat(), i, j),
                                            lambda hcj_f: B.app(
                                                hi, i, j, lt_to_succ(i, k, hi_lt), lt_to_succ(j, k, hj_lt),
                                                self.trans(
                                                    B.nat(), B.app(f, i), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, j),
                                                    self.sym(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, i), B.app(B.const(d_php_swap_eq_f), f, b, B.app(f, k), i, hci_f)),
                                                    self.trans(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(B.const(d_php_swap), f, b, B.app(f, k), j), B.app(f, j), hgeq, B.app(B.const(d_php_swap_eq_f), f, b, B.app(f, k), j, hcj_f)),
                                                ),
                                            ),
                                            lambda hcj_t: exfalso_f(
                                                B.idf(B.nat(), i, j),
                                                B.app(
                                                    B.const(self.nat_lt_irrefl_d), k,
                                                    self.transport(
                                                        B.nat(), B.lam("x", B.nat(), lambda x: self.nat_lt(x, k)), i, k,
                                                        B.app(
                                                            hi, i, k, lt_to_succ(i, k, hi_lt), B.pair(self.nat_lt(k, B.succ(k)), B.zero(), B.app(B.const(self.nat_add_zero_r), B.succ(k))),
                                                            self.trans(
                                                                B.nat(), B.app(f, i), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, k),
                                                                self.sym(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, i), B.app(B.const(d_php_swap_eq_f), f, b, B.app(f, k), i, hci_f)),
                                                                self.trans(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(B.const(d_php_swap), f, b, B.app(f, k), j), B.app(f, k), hgeq, B.app(B.const(d_php_swap_eq_t), f, b, B.app(f, k), j, hcj_t)),
                                                            ),
                                                        ),
                                                        hi_lt,
                                                    ),
                                                ),
                                            ),
                                        ),
                                        lambda hci_t: self.bool_cases_eq(
                                            self.eq_b(B.app(f, j), b),
                                            B.idf(B.nat(), i, j),
                                            lambda hcj_f: exfalso_f(
                                                B.idf(B.nat(), i, j),
                                                B.app(
                                                    B.const(self.nat_lt_irrefl_d), k,
                                                    self.transport(
                                                        B.nat(), B.lam("x", B.nat(), lambda x: self.nat_lt(x, k)), j, k,
                                                        B.app(
                                                            hi, j, k, lt_to_succ(j, k, hj_lt), B.pair(self.nat_lt(k, B.succ(k)), B.zero(), B.app(B.const(self.nat_add_zero_r), B.succ(k))),
                                                            self.sym(
                                                                B.nat(), B.app(f, k), B.app(f, j),
                                                                self.trans(
                                                                    B.nat(), B.app(f, k), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, j),
                                                                    self.sym(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(f, k), B.app(B.const(d_php_swap_eq_t), f, b, B.app(f, k), i, hci_t)),
                                                                    self.trans(B.nat(), B.app(B.const(d_php_swap), f, b, B.app(f, k), i), B.app(B.const(d_php_swap), f, b, B.app(f, k), j), B.app(f, j), hgeq, B.app(B.const(d_php_swap_eq_f), f, b, B.app(f, k), j, hcj_f)),
                                                                ),
                                                            ),
                                                        ),
                                                        hj_lt,
                                                    ),
                                                ),
                                            ),
                                            lambda hcj_t: B.app(
                                                hi, i, j, lt_to_succ(i, k, hi_lt), lt_to_succ(j, k, hj_lt),
                                                self.trans(
                                                    B.nat(), B.app(f, i), b, B.app(f, j),
                                                    B.app(B.const(self.nat_eq_b_sound_d), B.app(f, i), b, hci_t),
                                                    self.sym(B.nat(), B.app(f, j), b, B.app(B.const(self.nat_eq_b_sound_d), B.app(f, j), b, hcj_t)),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )

        def step_fn(b: Expr, ih: Expr) -> Expr:
            def step_a(k: Expr, f: Expr, hb: Expr, hi: Expr) -> Expr:
                lt_k_sk = B.pair(self.nat_lt(k, B.succ(k)), B.zero(), B.app(B.const(self.nat_add_zero_r), B.succ(k)))
                fk = B.app(f, k)
                lift_le = lambda hle: B.app(B.const(d_le_succ_both), k, b, hle)

                def case_fk_eq_b(hfk_b: Expr) -> Expr:
                    hb_sub = B.lam(
                        "i", B.nat(),
                        lambda i: B.lam(
                            "hi_lt", self.nat_lt(i, k),
                            lambda hi_lt: lt_of_ne(
                                B.app(f, i), b, B.app(hb, i, lt_to_succ(i, k, hi_lt)),
                                B.lam(
                                    "hfi_b", B.idf(B.nat(), B.app(f, i), b),
                                    lambda hfi_b: B.app(
                                        B.const(self.nat_lt_irrefl_d), k,
                                        self.transport(
                                            B.nat(), B.lam("x", B.nat(), lambda x: self.nat_lt(x, k)), i, k,
                                            B.app(hi, i, k, lt_to_succ(i, k, hi_lt), lt_k_sk, self.trans(B.nat(), B.app(f, i), b, fk, hfi_b, self.sym(B.nat(), fk, b, hfk_b))),
                                            hi_lt,
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    )
                    hi_sub = B.lams(
                        [("i", B.nat()), ("j", B.nat())],
                        lambda i, j: B.lam("hi1", self.nat_lt(i, k), lambda hi1: B.lam("hj1", self.nat_lt(j, k), lambda hj1: B.app(hi, i, j, lt_to_succ(i, k, hi1), lt_to_succ(j, k, hj1)))),
                    )
                    return lift_le(B.app(ih, k, f, hb_sub, hi_sub))

                def case_fk_ne_b(hfk_ne: Expr) -> Expr:
                    hfk_lt_b = lt_of_ne(fk, b, B.app(hb, k, lt_k_sk), hfk_ne)
                    return lift_le(
                        B.app(
                            ih, k, B.app(B.const(d_php_swap), f, b, fk),
                            B.app(B.const(d_php_swap_bnd), b, k, f, hb, hfk_lt_b),
                            B.app(B.const(d_php_swap_inj), b, k, f, hi),
                        )
                    )

                return self.or_elim(
                    B.idf(B.nat(), fk, b), not_f(B.idf(B.nat(), fk, b)), self.nat_le(B.succ(k), B.succ(b)),
                    B.lam("heq", B.idf(B.nat(), fk, b), case_fk_eq_b),
                    B.lam("hne", not_f(B.idf(B.nat(), fk, b)), case_fk_ne_b),
                    B.app(B.const(self.nat_eq_dec_d), fk, b),
                )

            return B.lam(
                "a", B.nat(),
                lambda a: B.nat_rec(
                    B.lam("k", B.nat(), lambda k: B.pi("f", fn_ty, lambda f: B.arrow(in_bnd(k, B.succ(b), f), B.arrow(is_inj(k, f), self.nat_le(k, B.succ(b)))))),
                    B.lam("f", fn_ty, lambda f: B.lam("_hb", in_bnd(B.zero(), B.succ(b), f), lambda _: B.lam("_hi", is_inj(B.zero(), f), lambda _: B.pair(self.nat_le(B.zero(), B.succ(b)), B.succ(b), B.refl_f(B.nat(), B.succ(b)))))),
                    B.lam(
                        "k", B.nat(),
                        lambda k: lam_const(
                            B.pi("f", fn_ty, lambda f: B.arrow(in_bnd(k, B.succ(b), f), B.arrow(is_inj(k, f), self.nat_le(k, B.succ(b))))),
                            B.lam("f", fn_ty, lambda f: B.lam("hb", in_bnd(B.succ(k), B.succ(b), f), lambda hb: B.lam("hi", is_inj(B.succ(k), f), lambda hi: step_a(k, f, hb, hi)))),
                        ),
                    ),
                    a,
                ),
            )

        ty = B.pi("b", B.nat(), p_motive)
        body = B.lam("b", B.nat(), lambda b: B.nat_rec(B.lam("bv", B.nat(), p_motive), base_pf, B.lam("bv", B.nat(), lambda bv: B.lam("ih", p_motive(bv), lambda ih: step_fn(bv, ih))), b))
        return self.sb.add_import_def(ty, body)


# ---------------------------------------------------------------------------
# Pure Module-A Circuit, AC^0, 3SAT, Clique, Permanent & Resolution Core
# (ZERO `SilVM-0` Inside Any `Spec`!)
# ---------------------------------------------------------------------------

class CircuitCore:
    """Native Module-A Boolean circuit & complexity specification library (`axiom_mask = 0`)."""

    def __init__(self, sb: B.SlabBuilder, pr: CompPrelude) -> None:
        self.sb = sb
        self.pr = pr

        self.assign_ty = B.arrow(B.nat(), B.bool_t())
        self.boolfn_ty = B.arrow(self.assign_ty, B.bool_t())
        self.op_b2_ty = B.prod(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()))
        self.gate_ty = B.prod(self.op_b2_ty, B.prod(B.nat(), B.nat()))
        self.lit_ty = B.prod(B.bool_t(), B.nat())
        self.clause3_ty = B.prod(B.prod(self.lit_ty, self.lit_ty), self.lit_ty)
        self.cube_ty = B.arrow(B.nat(), B.prod(B.bool_t(), B.bool_t()))

        # Canonical B2 gate evaluator (pure Bool.rec, zero SilVM-0!)
        self.eval_b2 = sb.add_import_def(
            B.arrow(self.op_b2_ty, B.arrow(B.bool_t(), B.arrow(B.bool_t(), B.bool_t()))),
            B.lam(
                "op", self.op_b2_ty,
                lambda op: B.lam(
                    "a", B.bool_t(),
                    lambda a: B.lam(
                        "b", B.bool_t(),
                        lambda b: bool_if(
                            B.bool_t(),
                            bool_if(B.bool_t(), B.fst(B.fst(op)), B.snd(B.fst(op)), b),
                            bool_if(B.bool_t(), B.fst(B.snd(op)), B.snd(B.snd(op)), b),
                            a,
                        ),
                    ),
                ),
            ),
        )

        # OpB2 constructors for all 16 codes (bijective with 4-bit truth table!)
        self.op_const0 = self.mk_op_b2(0)
        self.op_and = self.mk_op_b2(8)
        self.op_or = self.mk_op_b2(14)
        self.op_xor = self.mk_op_b2(6)
        self.op_xnor = self.mk_op_b2(9)
        self.op_nand = self.mk_op_b2(7)
        self.op_nor = self.mk_op_b2(1)

        # Definitional-to-propositional bridge lemmas for eval_b2 on XOR / AND / OR
        self.d_eval_b2_xor = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_xor, a, b), bool_xor(a, b))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_xor, av, b), bool_xor(av, b))),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_xor, B.false_v(), bv), bv)),
                        B.refl_f(B.bool_t(), B.false_v()),
                        B.refl_f(B.bool_t(), B.true_v()),
                        b,
                    ),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_xor, B.true_v(), bv), bool_not(bv))),
                        B.refl_f(B.bool_t(), B.true_v()),
                        B.refl_f(B.bool_t(), B.false_v()),
                        b,
                    ),
                    a,
                ),
            ),
        )
        self.d_eval_b2_and = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_and, a, b), bool_and(a, b))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_and, av, b), bool_and(av, b))),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_and, B.false_v(), bv), B.false_v())),
                        B.refl_f(B.bool_t(), B.false_v()),
                        B.refl_f(B.bool_t(), B.false_v()),
                        b,
                    ),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_and, B.true_v(), bv), bv)),
                        B.refl_f(B.bool_t(), B.false_v()),
                        B.refl_f(B.bool_t(), B.true_v()),
                        b,
                    ),
                    a,
                ),
            ),
        )
        self.d_eval_b2_or = sb.add_import_def(
            B.pis([("a", B.bool_t()), ("b", B.bool_t())], lambda a, b: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_or, a, b), bool_or(a, b))),
            B.lams(
                [("a", B.bool_t()), ("b", B.bool_t())],
                lambda a, b: B.bool_rec(
                    B.lam("av", B.bool_t(), lambda av: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_or, av, b), bool_or(av, b))),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_or, B.false_v(), bv), bv)),
                        B.refl_f(B.bool_t(), B.false_v()),
                        B.refl_f(B.bool_t(), B.true_v()),
                        b,
                    ),
                    B.bool_rec(
                        B.lam("bv", B.bool_t(), lambda bv: B.idf(B.bool_t(), B.app(B.const(self.eval_b2), self.op_or, B.true_v(), bv), B.true_v())),
                        B.refl_f(B.bool_t(), B.true_v()),
                        B.refl_f(B.bool_t(), B.true_v()),
                        b,
                    ),
                    a,
                ),
            ),
        )

        # Basis predicates in Sort(F, 0)
        self.basis_b2_d = sb.add_import_def(B.arrow(self.op_b2_ty, B.sort_f(0)), lam_const(self.op_b2_ty, B.unit()))
        self.basis_mon_d = sb.add_import_def(
            B.arrow(self.op_b2_ty, B.sort_f(0)),
            B.lam("op", self.op_b2_ty, lambda op: or_f(B.idf(self.op_b2_ty, op, self.op_and), B.idf(self.op_b2_ty, op, self.op_or))),
        )
        self.basis_u2_d = sb.add_import_def(
            B.arrow(self.op_b2_ty, B.sort_f(0)),
            B.lam("op", self.op_b2_ty, lambda op: and_f(not_f(B.idf(self.op_b2_ty, op, self.op_xor)), not_f(B.idf(self.op_b2_ty, op, self.op_xnor)))),
        )

        # Input wire initializer: 0->false, 1->true, 2+i->x i
        self.eval_init_d = sb.add_import_def(
            B.arrow(self.assign_ty, B.arrow(B.nat(), B.bool_t())),
            B.lam(
                "x", self.assign_ty,
                lambda x: B.lam(
                    "w", B.nat(),
                    lambda w: B.nat_rec(
                        lam_const(B.nat(), B.bool_t()),
                        B.false_v(),
                        B.lam(
                            "w1", B.nat(),
                            lambda w1: lam_const(
                                B.bool_t(),
                                B.nat_rec(
                                    lam_const(B.nat(), B.bool_t()),
                                    B.true_v(),
                                    B.lam("i", B.nat(), lambda i: lam_const(B.bool_t(), B.app(x, i))),
                                    w1,
                                ),
                            ),
                        ),
                        w,
                    ),
                ),
            ),
        )

        # Pure Nat.rec topological DAG evaluator `eval_table(n, gates, x, k) : Nat -> Bool`
        gates_ty = B.arrow(B.nat(), self.gate_ty)
        self.eval_table_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(gates_ty, B.arrow(self.assign_ty, B.arrow(B.nat(), B.arrow(B.nat(), B.bool_t()))))),
            B.lams(
                [("n", B.nat()), ("gates", gates_ty), ("x", self.assign_ty), ("k", B.nat())],
                lambda n, gates, x, k: B.nat_rec(
                    lam_const(B.nat(), B.arrow(B.nat(), B.bool_t())),
                    B.app(B.const(self.eval_init_d), x),
                    B.lam(
                        "g", B.nat(),
                        lambda g: B.lam(
                            "prev", B.arrow(B.nat(), B.bool_t()),
                            lambda prev: B.lam(
                                "w", B.nat(),
                                lambda w: bool_if(
                                    B.bool_t(),
                                    B.app(prev, w),
                                    B.app(
                                        B.const(self.eval_b2),
                                        B.fst(B.app(gates, g)),
                                        B.app(prev, B.fst(B.snd(B.app(gates, g)))),
                                        B.app(prev, B.snd(B.snd(B.app(gates, g)))),
                                    ),
                                    pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, g))),
                                ),
                            ),
                        ),
                    ),
                    k,
                ),
            ),
        )

        # Acyclicity & Circuit type (pure Sort(F, 0), zero SilVM-0!)
        self.acyclic_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(gates_ty, B.sort_f(0)))),
            B.lams(
                [("n", B.nat()), ("s", B.nat()), ("gates", gates_ty)],
                lambda n, s, gates: B.pi(
                    "g", B.nat(),
                    lambda g: B.arrow(
                        pr.nat_lt(g, s),
                        and_f(
                            pr.nat_lt(B.fst(B.snd(B.app(gates, g))), pr.add(B.nat_lit(2), pr.add(n, g))),
                            pr.nat_lt(B.snd(B.snd(B.app(gates, g))), pr.add(B.nat_lit(2), pr.add(n, g))),
                        ),
                    ),
                ),
            ),
        )
        self.circuit_ty_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.sort_f(0))),
            B.lams(
                [("n", B.nat()), ("s", B.nat())],
                lambda n, s: B.sigma(
                    "gates", gates_ty,
                    lambda gates: B.sigma(
                        "out_w", B.nat(),
                        lambda out_w: and_f(
                            B.app(B.const(self.acyclic_d), n, s, gates),
                            pr.nat_lt(out_w, pr.add(B.nat_lit(2), pr.add(n, s))),
                        ),
                    ),
                ),
            ),
        )
        self.eval_circuit_d = sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("s", B.nat())],
                lambda n, s: B.arrow(B.app(B.const(self.circuit_ty_d), n, s), B.arrow(self.assign_ty, B.bool_t())),
            ),
            B.lams(
                [("n", B.nat()), ("s", B.nat())],
                lambda n, s: B.lam(
                    "c", B.app(B.const(self.circuit_ty_d), n, s),
                    lambda c: B.lam("x", self.assign_ty, lambda x: B.app(B.const(self.eval_table_d), n, B.fst(c), x, s, B.fst(B.snd(c)))),
                ),
            ),
        )

        # Restriction & Flip on Assignment
        self.flip_assign_d = sb.add_import_def(
            B.arrow(self.assign_ty, B.arrow(B.nat(), self.assign_ty)),
            B.lams(
                [("x", self.assign_ty), ("v", B.nat()), ("i", B.nat())],
                lambda x, v, i: bool_if(B.bool_t(), B.app(x, i), bool_not(B.app(x, i)), pr.eq_b(i, v)),
            ),
        )
        self.restrict_assign_d = sb.add_import_def(
            B.arrow(self.assign_ty, B.arrow(B.nat(), B.arrow(B.bool_t(), self.assign_ty))),
            B.lams(
                [("x", self.assign_ty), ("v", B.nat()), ("b", B.bool_t()), ("i", B.nat())],
                lambda x, v, b, i: bool_if(B.bool_t(), B.app(x, i), b, pr.eq_b(i, v)),
            ),
        )

        # Target Pure Boolean Functions (ZERO SilVM-0!)
        self.const_false_d = sb.add_import_def(self.boolfn_ty, lam_const(self.assign_ty, B.false_v()))
        self.parity_fn_d = sb.add_import_def(
            B.arrow(B.nat(), self.boolfn_ty),
            B.lam(
                "n", B.nat(),
                lambda n: B.lam(
                    "x", self.assign_ty,
                    lambda x: B.nat_rec(
                        lam_const(B.nat(), B.bool_t()),
                        B.false_v(),
                        B.lam("k", B.nat(), lambda k: B.lam("acc", B.bool_t(), lambda acc: bool_xor(acc, B.app(x, k)))),
                        n,
                    ),
                ),
            ),
        )
        self.hamming_wt_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(self.assign_ty, B.nat())),
            B.lam(
                "n", B.nat(),
                lambda n: B.lam(
                    "x", self.assign_ty,
                    lambda x: B.nat_rec(
                        lam_const(B.nat(), B.nat()),
                        B.zero(),
                        B.lam("k", B.nat(), lambda k: B.lam("acc", B.nat(), lambda acc: bool_if(B.nat(), acc, B.succ(acc), B.app(x, k)))),
                        n,
                    ),
                ),
            ),
        )
        self.mod3_fn_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), self.boolfn_ty)),
            B.lams(
                [("n", B.nat()), ("r", B.nat()), ("x", self.assign_ty)],
                lambda n, r, x: pr.eq_b(pr.mod3(B.app(B.const(self.hamming_wt_d), n, x)), pr.mod3(r)),
            ),
        )
        self.th2_fn_d = sb.add_import_def(
            B.arrow(B.nat(), self.boolfn_ty),
            B.lams(
                [("n", B.nat()), ("x", self.assign_ty)],
                lambda n, x: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.false_v(),
                    B.lam("w1", B.nat(), lambda w1: lam_const(B.bool_t(), B.nat_rec(lam_const(B.nat(), B.bool_t()), B.false_v(), lam_const(B.nat(), lam_const(B.bool_t(), B.true_v())), w1))),
                    B.app(B.const(self.hamming_wt_d), n, x),
                ),
            ),
        )

        # AC^0 Depth-2 DNF & General Depth-d AC^0 Definitions
        self.eval_cube_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(self.cube_ty, B.arrow(self.assign_ty, B.bool_t()))),
            B.lams(
                [("n", B.nat()), ("cube", self.cube_ty), ("x", self.assign_ty)],
                lambda n, cube, x: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.true_v(),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "acc", B.bool_t(),
                            lambda acc: bool_if(
                                B.bool_t(),
                                acc,
                                bool_and(bool_eq(B.app(x, k), B.snd(B.app(cube, k))), acc),
                                B.fst(B.app(cube, k)),
                            ),
                        ),
                    ),
                    n,
                ),
            ),
        )
        dnf_ty = B.arrow(B.nat(), self.cube_ty)
        self.eval_dnf_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(dnf_ty, B.arrow(self.assign_ty, B.bool_t())))),
            B.lams(
                [("n", B.nat()), ("m", B.nat()), ("dnf", dnf_ty), ("x", self.assign_ty)],
                lambda n, m, dnf, x: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.false_v(),
                    B.lam("j", B.nat(), lambda j: B.lam("acc", B.bool_t(), lambda acc: bool_or(B.app(B.const(self.eval_cube_d), n, B.app(dnf, j), x), acc))),
                    m,
                ),
            ),
        )
        # General depth-d unbounded fan-in AC^0 layer evaluator
        # Layer spec: (is_or : Bool, width_prev : Nat, fanin_mask : Nat -> (Bool x Bool))
        ac0_gate_ty = B.prod(B.bool_t(), self.cube_ty)
        ac0_layer_ty = B.arrow(B.nat(), ac0_gate_ty)
        self.eval_ac0_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(B.arrow(B.nat(), ac0_layer_ty), B.arrow(self.assign_ty, B.bool_t())))),
            B.lams(
                [("width", B.nat()), ("depth", B.nat()), ("layers", B.arrow(B.nat(), ac0_layer_ty)), ("x", self.assign_ty)],
                lambda width, depth, layers, x: B.app(
                    B.nat_rec(
                        lam_const(B.nat(), self.assign_ty),
                        x,
                        B.lam(
                            "d", B.nat(),
                            lambda d: B.lam(
                                "prev", self.assign_ty,
                                lambda prev: B.lam(
                                    "idx", B.nat(),
                                    lambda idx: (
                                        lambda g: bool_if(
                                            B.bool_t(),
                                            B.app(B.const(self.eval_cube_d), width, B.snd(g), prev),
                                            bool_not(
                                                B.app(
                                                    B.const(self.eval_cube_d),
                                                    width,
                                                    B.lam("j", B.nat(), lambda j: pair_f(B.bool_t(), B.bool_t(), B.fst(B.app(B.snd(g), j)), bool_not(B.snd(B.app(B.snd(g), j))))),
                                                    prev,
                                                )
                                            ),
                                            B.fst(g),
                                        )
                                    )(B.app(B.app(layers, d), idx)),
                                ),
                            ),
                        ),
                        depth,
                    ),
                    B.zero(),
                ),
            ),
        )

        # Pure 3SAT Evaluator & Specs (ZERO SilVM-0!)
        self.eval_lit_d = sb.add_import_def(
            B.arrow(self.lit_ty, B.arrow(self.assign_ty, B.bool_t())),
            B.lams([("lit", self.lit_ty), ("x", self.assign_ty)], lambda lit, x: bool_if(B.bool_t(), B.app(x, B.snd(lit)), bool_not(B.app(x, B.snd(lit))), B.fst(lit))),
        )
        self.eval_clause3_d = sb.add_import_def(
            B.arrow(self.clause3_ty, B.arrow(self.assign_ty, B.bool_t())),
            B.lams(
                [("cl", self.clause3_ty), ("x", self.assign_ty)],
                lambda cl, x: bool_or(
                    bool_or(B.app(B.const(self.eval_lit_d), B.fst(B.fst(cl)), x), B.app(B.const(self.eval_lit_d), B.snd(B.fst(cl)), x)),
                    B.app(B.const(self.eval_lit_d), B.snd(cl), x),
                ),
            ),
        )
        cnf3_ty = B.arrow(B.nat(), self.clause3_ty)
        self.eval_cnf3_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(cnf3_ty, B.arrow(self.assign_ty, B.bool_t()))),
            B.lams(
                [("m", B.nat()), ("cnf", cnf3_ty), ("x", self.assign_ty)],
                lambda m, cnf, x: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.true_v(),
                    B.lam("j", B.nat(), lambda j: B.lam("acc", B.bool_t(), lambda acc: bool_and(B.app(B.const(self.eval_clause3_d), B.app(cnf, j), x), acc))),
                    m,
                ),
            ),
        )

        # Pure Clique(v, k), Clique3(v), Permanent, and Resolution Proof Complexity Specs
        # Edge index for i < j: edge_idx(i, j) = i * v + j (standard adjacency matrix row-major)
        self.clique_spec_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(self.assign_ty, B.sort_f(0)))),
            B.lams(
                [("v", B.nat()), ("k", B.nat()), ("edges", self.assign_ty)],
                lambda v, k, edges: B.sigma(
                    "verts", B.arrow(B.nat(), B.nat()),
                    lambda verts: and_f(
                        B.pi("a", B.nat(), lambda a: B.arrow(pr.nat_lt(a, k), pr.nat_lt(B.app(verts, a), v))),
                        B.pis(
                            [("a", B.nat()), ("b", B.nat())],
                            lambda a, b: B.arrow(
                                pr.nat_lt(a, b),
                                B.arrow(
                                    pr.nat_lt(b, k),
                                    and_f(
                                        pr.nat_lt(B.app(verts, a), B.app(verts, b)),
                                        B.idf(B.bool_t(), B.app(edges, pr.add(pr.mul(B.app(verts, a), v), B.app(verts, b))), B.true_v()),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.is_perm_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.arrow(B.nat(), B.nat()), B.sort_f(0))),
            B.lams(
                [("n", B.nat()), ("p", B.arrow(B.nat(), B.nat()))],
                lambda n, p: and_f(
                    B.pi("i", B.nat(), lambda i: B.arrow(pr.nat_lt(i, n), pr.nat_lt(B.app(p, i), n))),
                    B.pis(
                        [("i", B.nat()), ("j", B.nat())],
                        lambda i, j: B.arrow(pr.nat_lt(i, n), B.arrow(pr.nat_lt(j, n), B.arrow(B.idf(B.nat(), B.app(p, i), B.app(p, j)), B.idf(B.nat(), i, j)))),
                    ),
                ),
            ),
        )
        # Permanent term: product of M(i, p(i)) over i < n (pure Nat.rec)
        mat_ty = B.arrow(B.nat(), B.arrow(B.nat(), B.nat()))
        self.perm_term_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(mat_ty, B.arrow(B.arrow(B.nat(), B.nat()), B.nat()))),
            B.lams(
                [("n", B.nat()), ("mat", mat_ty), ("p", B.arrow(B.nat(), B.nat()))],
                lambda n, mat, p: B.nat_rec(
                    lam_const(B.nat(), B.nat()),
                    B.nat_lit(1),
                    B.lam("i", B.nat(), lambda i: B.lam("acc", B.nat(), lambda acc: pr.mul(B.app(mat, i, B.app(p, i)), acc))),
                    n,
                ),
            ),
        )
        # Pure Resolution clause evaluator (OR of literals in a Cube-shaped clause map)
        self.eval_res_clause_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(self.cube_ty, B.arrow(self.assign_ty, B.bool_t()))),
            B.lams(
                [("n", B.nat()), ("cl", self.cube_ty), ("x", self.assign_ty)],
                lambda n, cl, x: B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    B.false_v(),
                    B.lam(
                        "k", B.nat(),
                        lambda k: B.lam(
                            "acc", B.bool_t(),
                            lambda acc: bool_if(B.bool_t(), acc, bool_or(bool_eq(B.app(x, k), B.snd(B.app(cl, k))), acc), B.fst(B.app(cl, k))),
                        ),
                    ),
                    n,
                ),
            ),
        )
        # Valid SYNTACTIC binary-resolution proof of length `steps` deriving the empty clause from `cnf`.
        # Each step `t < steps` is EITHER an input clause from `cnf(j)` (`j < m`) OR the syntactic
        # binary resolvent of two strictly earlier clauses `a < t`, `b < t` on a pivot variable `p < n`
        # (positive in `a`, negative in `b`, eliminated from `t`, with every non-pivot literal of `a`
        # and `b` preserved with exact polarity and no ungrounded literals introduced).
        res_seq_ty = B.arrow(B.nat(), self.cube_ty)
        self.clause_eq_on_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(self.cube_ty, B.arrow(self.cube_ty, B.sort_f(0)))),
            B.lams(
                [("n", B.nat()), ("c1", self.cube_ty), ("c2", self.cube_ty)],
                lambda n, c1, c2: B.pi(
                    "v", B.nat(),
                    lambda v: B.arrow(
                        pr.nat_lt(v, n),
                        and_f(
                            B.idf(B.bool_t(), B.fst(B.app(c1, v)), B.fst(B.app(c2, v))),
                            B.arrow(
                                B.idf(B.bool_t(), B.fst(B.app(c1, v)), B.true_v()),
                                B.idf(B.bool_t(), B.snd(B.app(c1, v)), B.snd(B.app(c2, v))),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.cnf3_to_cube_d = sb.add_import_def(
            B.arrow(self.clause3_ty, self.cube_ty),
            B.lams(
                [("cl3", self.clause3_ty), ("v", B.nat())],
                lambda cl3, v: (
                    lambda l0, l1, l2: (
                        lambda m0, m1, m2: pair_f(
                            B.bool_t(), B.bool_t(),
                            bool_or(m0, bool_or(m1, m2)),
                            bool_if(B.bool_t(), bool_if(B.bool_t(), bool_not(B.fst(l2)), bool_not(B.fst(l1)), m1), bool_not(B.fst(l0)), m0),
                        )
                    )(pr.eq_b(v, B.snd(l0)), pr.eq_b(v, B.snd(l1)), pr.eq_b(v, B.snd(l2)))
                )(B.fst(B.fst(cl3)), B.snd(B.fst(cl3)), B.snd(cl3)),
            ),
        )
        self.is_resolvent_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(self.cube_ty, B.arrow(self.cube_ty, B.arrow(self.cube_ty, B.sort_f(0)))))),
            B.lams(
                [("n", B.nat()), ("p", B.nat()), ("ca", self.cube_ty), ("cb", self.cube_ty), ("cr", self.cube_ty)],
                lambda n, p, ca, cb, cr: and_f(
                    pr.nat_lt(p, n),
                    and_f(
                        # Pivot `p` appears positively in `ca`, negatively in `cb`, and is eliminated in `cr`
                        and_f(
                            and_f(B.idf(B.bool_t(), B.fst(B.app(ca, p)), B.true_v()), B.idf(B.bool_t(), B.snd(B.app(ca, p)), B.true_v())),
                            and_f(
                                and_f(B.idf(B.bool_t(), B.fst(B.app(cb, p)), B.true_v()), B.idf(B.bool_t(), B.snd(B.app(cb, p)), B.false_v())),
                                B.idf(B.bool_t(), B.fst(B.app(cr, p)), B.false_v()),
                            ),
                        ),
                        # Non-pivot variables `v != p`: active in `cr` iff active in `ca` or `cb`, with matching polarity
                        B.pi(
                            "v", B.nat(),
                            lambda v: B.arrow(
                                pr.nat_lt(v, n),
                                B.arrow(
                                    not_f(B.idf(B.nat(), v, p)),
                                    and_f(
                                        B.idf(B.bool_t(), B.fst(B.app(cr, v)), bool_or(B.fst(B.app(ca, v)), B.fst(B.app(cb, v)))),
                                        and_f(
                                            B.arrow(B.idf(B.bool_t(), B.fst(B.app(ca, v)), B.true_v()), B.idf(B.bool_t(), B.snd(B.app(cr, v)), B.snd(B.app(ca, v)))),
                                            B.arrow(B.idf(B.bool_t(), B.fst(B.app(cb, v)), B.true_v()), B.idf(B.bool_t(), B.snd(B.app(cr, v)), B.snd(B.app(cb, v)))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.res_proof_spec_d = sb.add_import_def(
            B.arrow(B.nat(), B.arrow(B.nat(), B.arrow(cnf3_ty, B.arrow(B.nat(), B.arrow(res_seq_ty, B.sort_f(0)))))),
            B.lams(
                [("n", B.nat()), ("m", B.nat()), ("cnf", cnf3_ty), ("steps", B.nat()), ("seq", res_seq_ty)],
                lambda n, m, cnf, steps, seq: and_f(
                    # Every step `t < steps` is an input clause OR a syntactic binary resolvent of two earlier steps
                    B.pi(
                        "t", B.nat(),
                        lambda t: B.arrow(
                            pr.nat_lt(t, steps),
                            or_f(
                                B.sigma(
                                    "j", B.nat(),
                                    lambda j: and_f(
                                        pr.nat_lt(j, m),
                                        B.app(B.const(self.clause_eq_on_d), n, B.app(seq, t), B.app(B.const(self.cnf3_to_cube_d), B.app(cnf, j))),
                                    ),
                                ),
                                B.sigma(
                                    "a", B.nat(),
                                    lambda a: B.sigma(
                                        "b", B.nat(),
                                        lambda b: B.sigma(
                                            "p", B.nat(),
                                            lambda p: and_f(
                                                and_f(pr.nat_lt(a, t), pr.nat_lt(b, t)),
                                                B.app(B.const(self.is_resolvent_d), n, p, B.app(seq, a), B.app(seq, b), B.app(seq, t)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    # Final step derives the syntactic empty clause (no active literals for any v < n)
                    and_f(
                        pr.nat_lt(B.zero(), steps),
                        B.pi("v", B.nat(), lambda v: B.arrow(pr.nat_lt(v, n), B.idf(B.bool_t(), B.fst(B.app(seq, pr.pred(steps), v)), B.false_v()))),
                    ),
                ),
            ),
        )

        # Pure Module-A `WordSlice` Decoders (ZERO `SilVM-0`! Bind `PVSNPCKT`, `PVSNP3ST`, `PVSNPGEL` into verified items!)
        self.d_w64_to_nat_6 = sb.add_import_def(
            B.arrow(B.w64(), B.nat()),
            B.lam(
                "w", B.w64(),
                lambda w: pr.add(
                    bool_if(B.nat(), B.zero(), B.nat_lit(1), B.w64_bit(w, B.w64_lit(0))),
                    pr.add(
                        bool_if(B.nat(), B.zero(), B.nat_lit(2), B.w64_bit(w, B.w64_lit(1))),
                        pr.add(
                            bool_if(B.nat(), B.zero(), B.nat_lit(4), B.w64_bit(w, B.w64_lit(2))),
                            pr.add(
                                bool_if(B.nat(), B.zero(), B.nat_lit(8), B.w64_bit(w, B.w64_lit(3))),
                                pr.add(
                                    bool_if(B.nat(), B.zero(), B.nat_lit(16), B.w64_bit(w, B.w64_lit(4))),
                                    bool_if(B.nat(), B.zero(), B.nat_lit(32), B.w64_bit(w, B.w64_lit(5))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        self.d_ws_ckt_gate = sb.add_import_def(
            B.arrow(B.word_slice(), B.arrow(B.nat(), self.gate_ty)),
            B.lams(
                [("ws", B.word_slice()), ("g", B.nat())],
                lambda ws, g: (
                    lambda gw: pair_f(
                        self.op_b2_ty,
                        B.prod(B.nat(), B.nat()),
                        pair_f(
                            B.prod(B.bool_t(), B.bool_t()),
                            B.prod(B.bool_t(), B.bool_t()),
                            pair_f(B.bool_t(), B.bool_t(), B.w64_bit(gw, B.w64_lit(0)), B.w64_bit(gw, B.w64_lit(1))),
                            pair_f(B.bool_t(), B.bool_t(), B.w64_bit(gw, B.w64_lit(2)), B.w64_bit(gw, B.w64_lit(3))),
                        ),
                        pair_f(
                            B.nat(),
                            B.nat(),
                            B.app(B.const(self.d_w64_to_nat_6), B.w64_shr(gw, B.w64_lit(4))),
                            B.app(B.const(self.d_w64_to_nat_6), B.w64_shr(gw, B.w64_lit(20))),
                        ),
                    )
                )(B.slice_get(ws, B.w64_add_lo(B.w64_lit(8), pr.w64_nat(g), B.w64_lit(0)))),
            ),
        )
        self.d_ws_3st_clause = sb.add_import_def(
            B.arrow(B.word_slice(), B.arrow(B.nat(), self.clause3_ty)),
            B.lams(
                [("ws", B.word_slice()), ("j", B.nat())],
                lambda ws, j: (
                    lambda cw: (
                        lambda l0, l1, l2: pair_f(B.prod(self.lit_ty, self.lit_ty), self.lit_ty, pair_f(self.lit_ty, self.lit_ty, l0, l1), l2)
                    )(
                        pair_f(B.bool_t(), B.nat(), B.w64_bit(cw, B.w64_lit(0)), B.app(B.const(self.d_w64_to_nat_6), B.w64_shr(cw, B.w64_lit(1)))),
                        pair_f(B.bool_t(), B.nat(), B.w64_bit(cw, B.w64_lit(16)), B.app(B.const(self.d_w64_to_nat_6), B.w64_shr(cw, B.w64_lit(17)))),
                        pair_f(B.bool_t(), B.nat(), B.w64_bit(cw, B.w64_lit(32)), B.app(B.const(self.d_w64_to_nat_6), B.w64_shr(cw, B.w64_lit(33)))),
                    )
                )(B.slice_get(ws, B.w64_add_lo(B.w64_lit(5), pr.w64_nat(j), B.w64_lit(0)))),
            ),
        )
        self.d_ws_3st_witness = sb.add_import_def(
            B.arrow(B.word_slice(), self.assign_ty),
            B.lams(
                [("ws", B.word_slice()), ("i", B.nat())],
                lambda ws, i: B.w64_bit(B.slice_get(ws, B.w64_lit(4)), pr.w64_nat(i)),
            ),
        )

    # --- Helpers ---
    def mk_op_b2(self, code: int) -> Expr:
        b00 = B.true_v() if ((code >> 0) & 1) else B.false_v()
        b01 = B.true_v() if ((code >> 1) & 1) else B.false_v()
        b10 = B.true_v() if ((code >> 2) & 1) else B.false_v()
        b11 = B.true_v() if ((code >> 3) & 1) else B.false_v()
        p0 = pair_f(B.bool_t(), B.bool_t(), b00, b01)
        p1 = pair_f(B.bool_t(), B.bool_t(), b10, b11)
        return pair_f(B.prod(B.bool_t(), B.bool_t()), B.prod(B.bool_t(), B.bool_t()), p0, p1)

    def mk_gate(self, op_e: Expr, in1: Expr, in2: Expr) -> Expr:
        return pair_f(self.op_b2_ty, B.prod(B.nat(), B.nat()), op_e, pair_f(B.nat(), B.nat(), in1, in2))

    def circuit_ty(self, n: Expr, s: Expr) -> Expr:
        return B.app(B.const(self.circuit_ty_d), n, s)

    def eval_circuit(self, n: Expr, s: Expr, c: Expr, x: Expr) -> Expr:
        return B.app(B.const(self.eval_table_d), n, B.fst(c), x, s, B.fst(B.snd(c)))

    def computes(self, n: Expr, s: Expr, c: Expr, f: Expr) -> Expr:
        return B.pi("x", self.assign_ty, lambda x: B.idf(B.bool_t(), self.eval_circuit(n, s, c, x), B.app(f, x)))

    def in_basis(self, n: Expr, s: Expr, basis_e: Expr, c: Expr) -> Expr:
        return B.pi("g", B.nat(), lambda g: B.arrow(self.pr.nat_lt(g, s), B.app(basis_e, B.fst(B.app(B.fst(c), g)))))

    def circuit_size_lb(self, n: Expr, basis_e: Expr, f: Expr, bound: Expr) -> Expr:
        return B.pi(
            "s", B.nat(),
            lambda s: B.pi(
                "c", self.circuit_ty(n, s),
                lambda c: B.arrow(self.in_basis(n, s, basis_e, c), B.arrow(self.computes(n, s, c, f), self.pr.nat_le(bound, s))),
            ),
        )

    def spec_3sat_sat(self, m: Expr, cnf: Expr) -> Expr:
        return B.sigma("x", self.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(self.eval_cnf3_d), m, cnf, x), B.true_v()))

    def spec_3sat_unsat(self, m: Expr, cnf: Expr) -> Expr:
        return B.pi("x", self.assign_ty, lambda x: B.idf(B.bool_t(), B.app(B.const(self.eval_cnf3_d), m, cnf, x), B.false_v()))

    def mk_lit(self, neg: bool, var_idx: int) -> Expr:
        return pair_f(B.bool_t(), B.nat(), B.true_v() if neg else B.false_v(), B.nat_lit(var_idx))

    def mk_clause3(self, l0: Tuple[bool, int], l1: Tuple[bool, int], l2: Tuple[bool, int]) -> Expr:
        e0 = self.mk_lit(l0[0], l0[1])
        e1 = self.mk_lit(l1[0], l1[1])
        e2 = self.mk_lit(l2[0], l2[1])
        return pair_f(B.prod(self.lit_ty, self.lit_ty), self.lit_ty, pair_f(self.lit_ty, self.lit_ty, e0, e1), e2)

    def build_concrete_gates_fn(self, gates_list: Sequence[Tuple[int, int, int]]) -> Expr:
        """Build `Nat -> Gate` function for a small concrete circuit."""
        default_g = self.mk_gate(self.op_const0, B.zero(), B.zero())

        def _rec(idx: int, g_var: Expr) -> Expr:
            if idx >= len(gates_list):
                return default_g
            op, i1, i2 = gates_list[idx]
            cur = self.mk_gate(self.mk_op_b2(op), B.nat_lit(i1), B.nat_lit(i2))
            if idx == len(gates_list) - 1:
                return cur
            return B.nat_rec(
                lam_const(B.nat(), self.gate_ty),
                cur,
                B.lam("rem", B.nat(), lambda rem: lam_const(self.gate_ty, _rec(idx + 1, rem))),
                g_var,
            )

        return B.lam("g", B.nat(), lambda g: _rec(0, g))

    def prove_concrete_acyclic(self, n: int, gates_list: Sequence[Tuple[int, int, int]], gates_fn: Expr) -> Expr:
        s = len(gates_list)
        pr = self.pr

        if s == 0:
            return B.lam(
                "g", B.nat(),
                lambda g: B.lam(
                    "hlt", pr.nat_lt(g, B.zero()),
                    lambda hlt: exfalso_f(
                        and_f(
                            pr.nat_lt(B.fst(B.snd(B.app(gates_fn, g))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), g))),
                            pr.nat_lt(B.snd(B.snd(B.app(gates_fn, g))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), g))),
                        ),
                        B.app(B.const(pr.nat_not_succ_le_zero_d), g, hlt),
                    ),
                ),
            )

        def _wrap_succ(k: int, e: Expr) -> Expr:
            cur = e
            for _ in range(k):
                cur = B.succ(cur)
            return cur

        def _split_succ(offset: int) -> Expr:
            rem_s = s - offset
            motive = B.lam(
                "gv", B.nat(),
                lambda gv: B.arrow(
                    pr.nat_lt(gv, B.nat_lit(rem_s)),
                    and_f(
                        pr.nat_lt(B.fst(B.snd(B.app(gates_fn, _wrap_succ(offset, gv)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, gv)))),
                        pr.nat_lt(B.snd(B.snd(B.app(gates_fn, _wrap_succ(offset, gv)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, gv)))),
                    ),
                ),
            )
            split_ty = B.pi("gv", B.nat(), lambda gv: B.arrow(
                pr.nat_lt(gv, B.nat_lit(rem_s)),
                and_f(
                    pr.nat_lt(B.fst(B.snd(B.app(gates_fn, _wrap_succ(offset, gv)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, gv)))),
                    pr.nat_lt(B.snd(B.snd(B.app(gates_fn, _wrap_succ(offset, gv)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, gv)))),
                ),
            ))
            if rem_s == 0:
                pf = B.lam(
                    "gv", B.nat(),
                    lambda gv: B.lam(
                        "hlt", pr.nat_lt(gv, B.zero()),
                        lambda hlt: exfalso_f(
                            and_f(
                                pr.nat_lt(B.fst(B.snd(B.app(gates_fn, _wrap_succ(offset, gv)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, gv)))),
                                pr.nat_lt(B.snd(B.snd(B.app(gates_fn, _wrap_succ(offset, gv)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, gv)))),
                            ),
                            B.app(B.const(pr.nat_not_succ_le_zero_d), gv, hlt),
                        ),
                    ),
                )
                return B.const(self.sb.add_import_def(split_ty, pf))
            _op, i1, i2 = gates_list[offset]
            lim = 2 + n + offset
            assert i1 < lim and i2 < lim
            next_fn = _split_succ(offset + 1)
            pf = B.lam(
                "gv", B.nat(),
                lambda gv: B.nat_rec(
                    motive,
                    B.lam(
                        "_h0", pr.nat_lt(B.zero(), B.nat_lit(rem_s)),
                        lambda _: pair_f(
                            pr.nat_lt(B.nat_lit(i1), B.nat_lit(lim)),
                            pr.nat_lt(B.nat_lit(i2), B.nat_lit(lim)),
                            pr.nat_lt_const(i1, lim),
                            pr.nat_lt_const(i2, lim),
                        ),
                    ),
                    B.lam(
                        "rem", B.nat(),
                        lambda rem: lam_const(
                            B.arrow(
                                pr.nat_lt(rem, B.nat_lit(rem_s)),
                                and_f(
                                    pr.nat_lt(B.fst(B.snd(B.app(gates_fn, _wrap_succ(offset, rem)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, rem)))),
                                    pr.nat_lt(B.snd(B.snd(B.app(gates_fn, _wrap_succ(offset, rem)))), pr.add(B.nat_lit(2), pr.add(B.nat_lit(n), _wrap_succ(offset, rem)))),
                                ),
                            ),
                            B.lam(
                                "hs", pr.nat_lt(B.succ(rem), B.nat_lit(rem_s)),
                                lambda hs: B.app(next_fn, rem, B.app(B.const(pr.nat_le_pred_both_d), B.succ(rem), B.nat_lit(rem_s - 1), hs)),
                            ),
                        ),
                    ),
                    gv,
                ),
            )
            return B.const(self.sb.add_import_def(split_ty, pf))

        return _split_succ(0)

    def mk_concrete_circuit(self, n: int, gates_list: Sequence[Tuple[int, int, int]], out_wire: int) -> Expr:
        s = len(gates_list)
        assert out_wire < 2 + n + s
        gates_fn = self.build_concrete_gates_fn(gates_list)
        acyc_pf = self.prove_concrete_acyclic(n, gates_list, gates_fn)
        out_ok = self.pr.nat_lt_const(out_wire, 2 + n + s)
        inner_ty = B.sigma(
            "out_w", B.nat(),
            lambda out_w: and_f(B.app(B.const(self.acyclic_d), B.nat_lit(n), B.nat_lit(s), gates_fn), self.pr.nat_lt(out_w, self.pr.add(B.nat_lit(2), self.pr.add(B.nat_lit(n), B.nat_lit(s))))),
        )
        inner_val = B.pair(
            inner_ty,
            B.nat_lit(out_wire),
            pair_f(B.app(B.const(self.acyclic_d), B.nat_lit(n), B.nat_lit(s), gates_fn), self.pr.nat_lt(B.nat_lit(out_wire), B.nat_lit(2 + n + s)), acyc_pf, out_ok),
        )
        return B.pair(self.circuit_ty(B.nat_lit(n), B.nat_lit(s)), gates_fn, inner_val)

    def pin_ws_exact(self, ws_h: ImportHandle, words: Sequence[int]) -> Tuple[Expr, Expr]:
        """Return `(ty, pf)` pinning `slice_len ws == len(words)` and every word `slice_get ws i == words[i]`.

        Mutating even 1 bit of any word in Zone A causes Ring-2 (`C99` & `Rust`) to reject the slab.
        """
        ws = B.const(ws_h)
        ty = B.idf(B.w64(), B.slice_len(ws), B.w64_lit(len(words)))
        pf = B.refl_f(B.w64(), B.w64_lit(len(words)))
        for idx, val in enumerate(words):
            w_ty = B.idf(B.w64(), B.slice_get(ws, B.w64_lit(idx)), B.w64_lit(val))
            w_pf = B.refl_f(B.w64(), B.w64_lit(val))
            pf = pair_f(ty, w_ty, pf, w_pf)
            ty = and_f(ty, w_ty)
        return (ty, pf)

    def bind_ws_pin(self, ws_h: ImportHandle, words: Sequence[int], body_pf: Expr) -> Expr:
        """Bind `pin_ws_exact(ws_h, words)` into a item body without changing its outer theorem type."""
        pin_ty, pin_pf = self.pin_ws_exact(ws_h, words)
        return B.app(B.lam("_wspin", pin_ty, lambda _: body_pf), pin_pf)

    def ws_nat_field(self, ws_h: ImportHandle, word_idx: int) -> Expr:
        """Decode a small `Nat` field (`0..63`) directly from `ws_h[word_idx]` (definitional on ground slices)."""
        return B.app(B.const(self.d_w64_to_nat_6), B.slice_get(B.const(ws_h), B.w64_lit(word_idx)))

    def mk_circuit_from_ws(
        self,
        ws_h: ImportHandle,
        n: int,
        gates_list: Sequence[Tuple[int, int, int]],
        out_wire: int,
    ) -> Expr:
        """Construct `Circuit(ws_n, ws_s)` whose gates & `out_wire` are decoded LIVE from `PVSNPCKT` `ws_h`."""
        s = len(gates_list)
        assert out_wire < 2 + n + s
        n_e = self.ws_nat_field(ws_h, 2)
        s_e = self.ws_nat_field(ws_h, 3)
        out_e = self.ws_nat_field(ws_h, 5)
        gates_fn = B.lam("g", B.nat(), lambda g: B.app(B.const(self.d_ws_ckt_gate), B.const(ws_h), g))
        acyc_pf = self.prove_concrete_acyclic(n, gates_list, gates_fn)
        out_ok = self.pr.nat_lt_const(out_wire, 2 + n + s)
        inner_ty = B.sigma(
            "out_w", B.nat(),
            lambda out_w: and_f(B.app(B.const(self.acyclic_d), n_e, s_e, gates_fn), self.pr.nat_lt(out_w, self.pr.add(B.nat_lit(2), self.pr.add(n_e, s_e)))),
        )
        inner_val = B.pair(
            inner_ty,
            out_e,
            pair_f(B.app(B.const(self.acyclic_d), n_e, s_e, gates_fn), self.pr.nat_lt(out_e, self.pr.add(B.nat_lit(2), self.pr.add(n_e, s_e))), acyc_pf, out_ok),
        )
        return B.pair(self.circuit_ty(n_e, s_e), gates_fn, inner_val)

    def prove_concrete_in_basis(
        self,
        n: int,
        basis_id: int,
        gates_list: Sequence[Tuple[int, int, int]],
        c_expr: Expr,
    ) -> Expr:
        """Prove `in_basis n s basis_e c_expr` for a concrete circuit over `B2`, `U2`, or `MON`."""
        s = len(gates_list)
        pr = self.pr
        if basis_id == BASIS_B2:
            return B.lam("g", B.nat(), lambda g: lam_const(pr.nat_lt(g, B.nat_lit(s)), B.tt()))
        basis_e = B.const(self.basis_u2_d) if basis_id == BASIS_U2 else B.const(self.basis_mon_d)
        gates_e = B.fst(c_expr)

        def _op_pf(op_code: int) -> Expr:
            op_e = self.mk_op_b2(op_code)
            if basis_id == BASIS_MON:
                assert op_code in (8, 14), f"Gate op {op_code} not in MON"
                if op_code == 8:
                    return inl_f(B.idf(self.op_b2_ty, op_e, self.op_and), B.idf(self.op_b2_ty, op_e, self.op_or), B.refl_f(self.op_b2_ty, self.op_and))
                return inr_f(B.idf(self.op_b2_ty, op_e, self.op_and), B.idf(self.op_b2_ty, op_e, self.op_or), B.refl_f(self.op_b2_ty, self.op_or))
            # BASIS_U2: op != XOR (6) /\ op != XNOR (9)
            assert op_code not in (6, 9), f"Gate op {op_code} not in U2"

            def _ne_op(target_code: int, target_e: Expr) -> Expr:
                # Find first bit (0..3) where op_code and target_code differ!
                diff_bit = next(bi for bi in range(4) if ((op_code >> bi) & 1) != ((target_code >> bi) & 1))
                proj = [
                    lambda o: B.fst(B.fst(o)),
                    lambda o: B.snd(B.fst(o)),
                    lambda o: B.fst(B.snd(o)),
                    lambda o: B.snd(B.snd(o)),
                ][diff_bit]
                b_op = (op_code >> diff_bit) & 1
                return B.lam(
                    "heq", B.idf(self.op_b2_ty, op_e, target_e),
                    lambda heq: (pr.true_ne_false if b_op == 1 else pr.false_ne_true)(
                        pr.cong(self.op_b2_ty, B.bool_t(), B.lam("o", self.op_b2_ty, proj), op_e, target_e, heq)
                    ),
                )

            return pair_f(
                not_f(B.idf(self.op_b2_ty, op_e, self.op_xor)),
                not_f(B.idf(self.op_b2_ty, op_e, self.op_xnor)),
                _ne_op(6, self.op_xor),
                _ne_op(9, self.op_xnor),
            )

        def _wrap_succ(k: int, e: Expr) -> Expr:
            cur = e
            for _ in range(k):
                cur = B.succ(cur)
            return cur

        def _split(offset: int) -> Expr:
            rem_s = s - offset
            motive = B.lam("gv", B.nat(), lambda gv: B.arrow(pr.nat_lt(gv, B.nat_lit(rem_s)), B.app(basis_e, B.fst(B.app(gates_e, _wrap_succ(offset, gv))))))
            split_ty = B.pi("gv", B.nat(), lambda gv: B.arrow(pr.nat_lt(gv, B.nat_lit(rem_s)), B.app(basis_e, B.fst(B.app(gates_e, _wrap_succ(offset, gv))))))
            if rem_s == 0:
                pf = B.lam("gv", B.nat(), lambda gv: B.lam("hlt", pr.nat_lt(gv, B.zero()), lambda hlt: exfalso_f(B.app(basis_e, B.fst(B.app(gates_e, _wrap_succ(offset, gv)))), B.app(B.const(pr.nat_not_succ_le_zero_d), gv, hlt))))
                return B.const(self.sb.add_import_def(split_ty, pf))
            nxt = _split(offset + 1)
            pf = B.lam(
                "gv", B.nat(),
                lambda gv: B.nat_rec(
                    motive,
                    lam_const(pr.nat_lt(B.zero(), B.nat_lit(rem_s)), _op_pf(gates_list[offset][0])),
                    B.lam(
                        "rem", B.nat(),
                        lambda rem: lam_const(
                            B.arrow(pr.nat_lt(rem, B.nat_lit(rem_s)), B.app(basis_e, B.fst(B.app(gates_e, _wrap_succ(offset, rem))))),
                            B.lam("hs", pr.nat_lt(B.succ(rem), B.nat_lit(rem_s)), lambda hs: B.app(nxt, rem, B.app(B.const(pr.nat_le_pred_both_d), B.succ(rem), B.nat_lit(rem_s - 1), hs))),
                        ),
                    ),
                    gv,
                ),
            )
            return B.const(self.sb.add_import_def(split_ty, pf))

        return _split(0)

    def prove_concrete_computes_by_cases(
        self,
        n: int,
        s: int,
        c_expr: Expr,
        target_fn: Expr,
    ) -> Expr:
        """Prove `∀ x, eval_circuit n s c_expr x = target_fn x` by `2^n`-leaf `Bool.rec` (n <= 4).

        Every leaf is pure `refl_f(Bool, bit)`!
        """
        assert 1 <= n <= 4

        def _mk_assign(bits: List[Expr]) -> Expr:
            def _rec(idx: int, iv: Expr) -> Expr:
                if idx >= len(bits):
                    return B.false_v()
                return B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    bits[idx],
                    B.lam("r", B.nat(), lambda r: lam_const(B.bool_t(), _rec(idx + 1, r))),
                    iv,
                )

            return B.lam("i", B.nat(), lambda i: _rec(0, i))

        def _build_rec(depth: int, chosen: List[Expr]) -> Expr:
            if depth == n:
                a_e = _mk_assign(chosen)
                d_leaf = self.sb.add_import_def(
                    B.idf(B.bool_t(), self.eval_circuit(B.nat_lit(n), B.nat_lit(s), c_expr, a_e), B.app(target_fn, a_e)),
                    B.refl_f(B.bool_t(), B.app(target_fn, a_e)),
                )
                return B.const(d_leaf)

            def _mot(bv: Expr) -> Expr:
                rem = [B.lam(f"z{k}", B.bool_t(), lambda _: B.false_v()) for k in range(n - depth - 1)]
                del rem
                return B.pis([(f"b{k}", B.bool_t()) for k in range(depth + 1, n)], lambda *rest: (
                    lambda a_e: B.idf(B.bool_t(), self.eval_circuit(B.nat_lit(n), B.nat_lit(s), c_expr, a_e), B.app(target_fn, a_e))
                )(_mk_assign(chosen + [bv] + list(rest))))

            return B.lam(
                f"v{depth}", B.bool_t(),
                lambda vd: B.bool_rec(
                    B.lam(f"m{depth}", B.bool_t(), _mot),
                    _build_rec(depth + 1, chosen + [B.false_v()]),
                    _build_rec(depth + 1, chosen + [B.true_v()]),
                    vd,
                ),
            )

        d_bits = self.sb.add_import_def(
            B.pis([(f"b{k}", B.bool_t()) for k in range(n)], lambda *bs: (
                lambda a_e: B.idf(B.bool_t(), self.eval_circuit(B.nat_lit(n), B.nat_lit(s), c_expr, a_e), B.app(target_fn, a_e))
            )(_mk_assign(list(bs)))),
            _build_rec(0, []),
        )
        return B.lam("x", self.assign_ty, lambda x: B.app(B.const(d_bits), *[B.app(x, B.nat_lit(k)) for k in range(n)]))

    def prove_concrete_computes_linear(
        self,
        n: int,
        gates_list: Sequence[Tuple[int, int, int]],
        out_wire: int,
        c_expr: Expr,
        target_fn: Expr,
    ) -> Expr:
        """Linear-time `O(s * 2^n)` DAG-memoized proof of `Computes n s c_expr target_fn`!

        Evaluates each `d_ws_ckt_gate` ONCE globally and memoizes every wire value per input
        as an `IMPORT_DEF` so fanout-2 DAGs (`s = 6, 7, ...`) avoid exponential `2^s` blowup.
        """
        assert 1 <= n <= 4
        s = len(gates_list)
        pr = self.pr
        gates_e = B.fst(c_expr)
        n_e = B.nat_lit(n)

        # 0. Two tiny O(1) symbolic `eval_table_d` step lemmas so `eval_table_d` is NEVER unfolded by WHNF!
        gates_ty = B.arrow(B.nat(), self.gate_ty)
        d_ev_stay = self.sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", gates_ty), ("x", self.assign_ty), ("k", B.nat()), ("w", B.nat())],
                lambda n, gates, x, k, w: B.arrow(
                    B.idf(B.bool_t(), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, k))), B.false_v()),
                    B.idf(B.bool_t(), B.app(B.const(self.eval_table_d), n, gates, x, B.succ(k), w), B.app(B.const(self.eval_table_d), n, gates, x, k, w)),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", gates_ty), ("x", self.assign_ty), ("k", B.nat()), ("w", B.nat())],
                lambda n, gates, x, k, w: B.lam(
                    "hne", B.idf(B.bool_t(), pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, k))), B.false_v()),
                    lambda hne: pr.cong(
                        B.bool_t(), B.bool_t(),
                        B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(B.const(self.eval_table_d), n, gates, x, k, w), B.app(B.const(self.eval_b2), B.fst(B.app(gates, k)), B.app(B.const(self.eval_table_d), n, gates, x, k, B.fst(B.snd(B.app(gates, k)))), B.app(B.const(self.eval_table_d), n, gates, x, k, B.snd(B.snd(B.app(gates, k))))), b)),
                        pr.eq_b(w, pr.add(B.nat_lit(2), pr.add(n, k))), B.false_v(), hne,
                    ),
                ),
            ),
        )
        d_ev_hit = self.sb.add_import_def(
            B.pis(
                [("n", B.nat()), ("gates", gates_ty), ("x", self.assign_ty), ("k", B.nat())],
                lambda n, gates, x, k: B.idf(
                    B.bool_t(),
                    B.app(B.const(self.eval_table_d), n, gates, x, B.succ(k), pr.add(B.nat_lit(2), pr.add(n, k))),
                    B.app(B.const(self.eval_b2), B.fst(B.app(gates, k)), B.app(B.const(self.eval_table_d), n, gates, x, k, B.fst(B.snd(B.app(gates, k)))), B.app(B.const(self.eval_table_d), n, gates, x, k, B.snd(B.snd(B.app(gates, k))))),
                ),
            ),
            B.lams(
                [("n", B.nat()), ("gates", gates_ty), ("x", self.assign_ty), ("k", B.nat())],
                lambda n, gates, x, k: (
                    lambda tw: pr.cong(
                        B.bool_t(), B.bool_t(),
                        B.lam("b", B.bool_t(), lambda b: bool_if(B.bool_t(), B.app(B.const(self.eval_table_d), n, gates, x, k, tw), B.app(B.const(self.eval_b2), B.fst(B.app(gates, k)), B.app(B.const(self.eval_table_d), n, gates, x, k, B.fst(B.snd(B.app(gates, k)))), B.app(B.const(self.eval_table_d), n, gates, x, k, B.snd(B.snd(B.app(gates, k))))), b)),
                        pr.eq_b(tw, tw), B.true_v(), B.app(B.const(pr.nat_eq_b_refl_d), tw),
                    )
                )(pr.add(B.nat_lit(2), pr.add(n, k))),
            ),
        )
        d_out_eq = self.sb.add_import_def(
            B.idf(B.nat(), B.fst(B.snd(c_expr)), B.nat_lit(out_wire)),
            B.refl_f(B.nat(), B.nat_lit(out_wire)),
        )

        # 1. Prove ONCE per gate `k = 0..s-1`: `fst c_expr k = (op_k, (u_k, v_k))`
        d_gate_eqs: List[Tuple[ImportHandle, Expr, int, int, int]] = []
        for k, (opc, u, v) in enumerate(gates_list):
            lit_g = pair_f(self.op_b2_ty, B.prod(B.nat(), B.nat()), self.mk_op_b2(opc), pair_f(B.nat(), B.nat(), B.nat_lit(u), B.nat_lit(v)))
            dg = self.sb.add_import_def(
                B.idf(self.gate_ty, B.app(gates_e, B.nat_lit(k)), lit_g),
                B.refl_f(self.gate_ty, lit_g),
            )
            d_gate_eqs.append((dg, lit_g, opc, u, v))

        def _mk_assign(bits: List[Expr]) -> Expr:
            def _rec(idx: int, iv: Expr) -> Expr:
                if idx >= len(bits):
                    return B.false_v()
                return B.nat_rec(
                    lam_const(B.nat(), B.bool_t()),
                    bits[idx],
                    B.lam("r", B.nat(), lambda r: lam_const(B.bool_t(), _rec(idx + 1, r))),
                    iv,
                )

            return B.lam("i", B.nat(), lambda i: _rec(0, i))

        # 2. Prove `eval_circuit n s c_expr x = target_fn x` linearly per concrete input `(x, h0..h_{n-1})`!
        def _bind_x_hs(bit_ints: List[int], ret_fn: Callable[[Expr, List[Expr]], Expr]) -> Expr:
            bf = lambda bi: B.true_v() if bi else B.false_v()
            def _go(idx: int, x: Expr, hs: List[Expr]) -> Expr:
                if idx == n:
                    return ret_fn(x, hs)
                return B.arrow(B.idf(B.bool_t(), B.app(x, B.nat_lit(idx)), bf(bit_ints[idx])), _go(idx + 1, x, hs))
            return B.pi("x", self.assign_ty, lambda x: _go(0, x, []))

        def _lam_x_hs(bit_ints: List[int], body_fn: Callable[[Expr, List[Expr]], Expr]) -> Expr:
            bf = lambda bi: B.true_v() if bi else B.false_v()
            def _go(idx: int, x: Expr, hs: List[Expr]) -> Expr:
                if idx == n:
                    return body_fn(x, hs)
                return B.lam(
                    f"h{idx}", B.idf(B.bool_t(), B.app(x, B.nat_lit(idx)), bf(bit_ints[idx])),
                    lambda hi: _go(idx + 1, x, hs + [hi]),
                )
            return B.lam("x", self.assign_ty, lambda x: _go(0, x, []))

        def _prove_leaf(bit_ints: List[int]) -> ImportHandle:
            bf = lambda bi: B.true_v() if bi else B.false_v()
            chosen = [bf(b) for b in bit_ints]
            ev = lambda x, k_i, w_i: B.app(B.const(self.eval_table_d), n_e, gates_e, x, B.nat_lit(k_i), B.nat_lit(w_i))

            vals: List[int] = [0, 1] + list(bit_ints)
            # `wire_pf[w]` = `(stage_k, pf_handle)` where `pf_handle : ev(x, stage_k, w) = bf(vals[w])`
            wire_pf: Dict[int, Tuple[int, ImportHandle]] = {}
            for w in range(2 + n):
                def _mk_base(w_cur: int) -> ImportHandle:
                    return self.sb.add_import_def(
                        _bind_x_hs(bit_ints, lambda x, _hs: B.idf(B.bool_t(), ev(x, 0, w_cur), bf(vals[w_cur]))),
                        _lam_x_hs(
                            bit_ints,
                            lambda x, hs: (
                                B.refl_f(B.bool_t(), bf(vals[w_cur])) if w_cur < 2 else hs[w_cur - 2]
                            ),
                        ),
                    )
                wire_pf[w] = (0, _mk_base(w))

            def _lift_to_stage(w_i: int, target_k: int) -> ImportHandle:
                cur_k, cur_h = wire_pf[w_i]
                assert cur_k <= target_k
                while cur_k < target_k:
                    def _step_stay(st_k: int, prev_h: ImportHandle) -> ImportHandle:
                        return self.sb.add_import_def(
                            _bind_x_hs(bit_ints, lambda x, _hs: B.idf(B.bool_t(), ev(x, st_k + 1, w_i), bf(vals[w_i]))),
                            _lam_x_hs(
                                bit_ints,
                                lambda x, hs: pr.trans(
                                    B.bool_t(), ev(x, st_k + 1, w_i), ev(x, st_k, w_i), bf(vals[w_i]),
                                    B.app(B.const(d_ev_stay), n_e, gates_e, x, B.nat_lit(st_k), B.nat_lit(w_i), B.refl_f(B.bool_t(), B.false_v())),
                                    B.app(B.const(prev_h), x, *hs),
                                ),
                            ),
                        )
                    cur_h = _step_stay(cur_k, cur_h)
                    cur_k += 1
                    wire_pf[w_i] = (cur_k, cur_h)
                return cur_h

            for k, (dg, lit_g, opc, u, v) in enumerate(d_gate_eqs):
                bu = vals[u]
                bv = vals[v]
                bo = (opc >> ((bu << 1) | bv)) & 1
                vals.append(bo)
                w_k = 2 + n + k
                pu_h = _lift_to_stage(u, k)
                pv_h = _lift_to_stage(v, k)
                op_e = self.mk_op_b2(opc)

                def _mk_gate_pf(k_i: int, dg_h: ImportHandle, lg: Expr, op_v: Expr, u_i: int, v_i: int, bu_i: int, bv_i: int, bo_i: int, wk_i: int, pu: ImportHandle, pv: ImportHandle) -> ImportHandle:
                    def _body(x: Expr, hs: List[Expr]) -> Expr:
                        s0_e = B.app(B.const(self.eval_b2), B.fst(B.app(gates_e, B.nat_lit(k_i))), B.app(B.const(self.eval_table_d), n_e, gates_e, x, B.nat_lit(k_i), B.fst(B.snd(B.app(gates_e, B.nat_lit(k_i))))), B.app(B.const(self.eval_table_d), n_e, gates_e, x, B.nat_lit(k_i), B.snd(B.snd(B.app(gates_e, B.nat_lit(k_i))))))
                        s1_e = B.app(B.const(self.eval_b2), op_v, ev(x, k_i, u_i), ev(x, k_i, v_i))
                        s2_e = B.app(B.const(self.eval_b2), op_v, bf(bu_i), ev(x, k_i, v_i))
                        pf0 = B.app(B.const(d_ev_hit), n_e, gates_e, x, B.nat_lit(k_i))
                        pf1 = pr.cong(
                            self.gate_ty, B.bool_t(),
                            B.lam("gt", self.gate_ty, lambda gt: B.app(B.const(self.eval_b2), B.fst(gt), B.app(B.const(self.eval_table_d), n_e, gates_e, x, B.nat_lit(k_i), B.fst(B.snd(gt))), B.app(B.const(self.eval_table_d), n_e, gates_e, x, B.nat_lit(k_i), B.snd(B.snd(gt))))),
                            B.app(gates_e, B.nat_lit(k_i)), lg, B.const(dg_h),
                        )
                        pf2 = pr.cong(
                            B.bool_t(), B.bool_t(),
                            B.lam("a", B.bool_t(), lambda a: B.app(B.const(self.eval_b2), op_v, a, ev(x, k_i, v_i))),
                            ev(x, k_i, u_i), bf(bu_i), B.app(B.const(pu), x, *hs),
                        )
                        pf3 = pr.cong(
                            B.bool_t(), B.bool_t(),
                            B.lam("b", B.bool_t(), lambda b: B.app(B.const(self.eval_b2), op_v, bf(bu_i), b)),
                            ev(x, k_i, v_i), bf(bv_i), B.app(B.const(pv), x, *hs),
                        )
                        return pr.trans(
                            B.bool_t(), ev(x, k_i + 1, wk_i), s0_e, bf(bo_i),
                            pf0,
                            pr.trans(
                                B.bool_t(), s0_e, s1_e, bf(bo_i),
                                pf1,
                                pr.trans(B.bool_t(), s1_e, s2_e, bf(bo_i), pf2, pf3),
                            ),
                        )
                    return self.sb.add_import_def(
                        _bind_x_hs(bit_ints, lambda x, _hs: B.idf(B.bool_t(), ev(x, k_i + 1, wk_i), bf(bo_i))),
                        _lam_x_hs(bit_ints, _body),
                    )

                wire_pf[w_k] = (k + 1, _mk_gate_pf(k, dg, lit_g, op_e, u, v, bu, bv, bo, w_k, pu_h, pv_h))

            pout_h = _lift_to_stage(out_wire, s)
            bo_final = bf(vals[out_wire])

            def _leaf_body(x: Expr, hs: List[Expr]) -> Expr:
                # 1. `eval_circuit n s c_expr x == ev(x, s, fst(snd c_expr)) = ev(x, s, out_wire) = bo_final` (ZERO eval_table unfolding!)
                p_ckt = pr.trans(
                    B.bool_t(),
                    self.eval_circuit(n_e, B.nat_lit(s), c_expr, x),
                    ev(x, s, out_wire),
                    bo_final,
                    pr.cong(B.nat(), B.bool_t(), B.lam("w", B.nat(), lambda w: B.app(B.const(self.eval_table_d), n_e, gates_e, x, B.nat_lit(s), w)), B.fst(B.snd(c_expr)), B.nat_lit(out_wire), B.const(d_out_eq)),
                    B.app(B.const(pout_h), x, *hs),
                )
                # 2. `target_fn x = target_fn (_mk_assign chosen) == bo_final` via `n` single-bit `cong`s!
                cur_bits = [B.app(x, B.nat_lit(j)) for j in range(n)]
                p_tgt: Expr = B.refl_f(B.bool_t(), B.app(target_fn, _mk_assign(cur_bits)))
                for j in range(n):
                    before_e = B.app(target_fn, _mk_assign(cur_bits))
                    next_bits = list(cur_bits)
                    next_bits[j] = chosen[j]
                    after_e = B.app(target_fn, _mk_assign(next_bits))
                    step_j = pr.cong(
                        B.bool_t(), B.bool_t(),
                        B.lam("bj", B.bool_t(), lambda bj: B.app(target_fn, _mk_assign(cur_bits[:j] + [bj] + cur_bits[j + 1 :]))),
                        cur_bits[j], chosen[j], hs[j],
                    )
                    p_tgt = pr.trans(B.bool_t(), B.app(target_fn, _mk_assign([B.app(x, B.nat_lit(m)) for m in range(n)])), before_e, after_e, p_tgt, step_j)
                    cur_bits = next_bits
                return pr.trans(
                    B.bool_t(),
                    self.eval_circuit(n_e, B.nat_lit(s), c_expr, x),
                    bo_final,
                    B.app(target_fn, x),
                    p_ckt,
                    pr.sym(B.bool_t(), B.app(target_fn, x), bo_final, p_tgt),
                )

            return self.sb.add_import_def(
                _bind_x_hs(bit_ints, lambda x, _hs: B.idf(B.bool_t(), self.eval_circuit(n_e, B.nat_lit(s), c_expr, x), B.app(target_fn, x))),
                _lam_x_hs(bit_ints, _leaf_body),
            )

        def _build_split(depth: int, bit_ints: List[int]) -> ImportHandle:
            if depth == n:
                return _prove_leaf(bit_ints)
            h_f = _build_split(depth + 1, bit_ints + [0])
            h_t = _build_split(depth + 1, bit_ints + [1])
            bf = lambda bi: B.true_v() if bi else B.false_v()
            def _ty_fn(x: Expr, _hs: List[Expr]) -> Expr:
                return B.idf(B.bool_t(), self.eval_circuit(n_e, B.nat_lit(s), c_expr, x), B.app(target_fn, x))
            def _split_ty() -> Expr:
                def _go(idx: int, x: Expr) -> Expr:
                    if idx == depth:
                        return _ty_fn(x, [])
                    return B.arrow(B.idf(B.bool_t(), B.app(x, B.nat_lit(idx)), bf(bit_ints[idx])), _go(idx + 1, x))
                return B.pi("x", self.assign_ty, lambda x: _go(0, x))
            def _split_pf() -> Expr:
                def _go(idx: int, x: Expr, hs: List[Expr]) -> Expr:
                    if idx == depth:
                        return pr.bool_cases_eq(
                            B.app(x, B.nat_lit(depth)),
                            _ty_fn(x, hs),
                            lambda hf: B.app(B.const(h_f), x, *(hs + [hf])),
                            lambda ht: B.app(B.const(h_t), x, *(hs + [ht])),
                        )
                    return B.lam(
                        f"h{idx}", B.idf(B.bool_t(), B.app(x, B.nat_lit(idx)), bf(bit_ints[idx])),
                        lambda hi: _go(idx + 1, x, hs + [hi]),
                    )
                return B.lam("x", self.assign_ty, lambda x: _go(0, x, []))
            return self.sb.add_import_def(_split_ty(), _split_pf())

        d_root = _build_split(0, [])
        return B.const(d_root)


# ---------------------------------------------------------------------------
# Rung 1 Slab Builders & Mandatory Anti-Vacuity Proofs (`ANTI-VAC-PVSNP-2, 3`)
# ---------------------------------------------------------------------------

def build_rung1_circuit_slabs(out_dir: Path = FRONTIER_OUT_DIR) -> Dict[str, Any]:
    """Emit & Ring-2 opposite-CCX certify Rung-1 `ANTI-VAC-PVSNP-2` & `ANTI-VAC-PVSNP-3` `.slab`s.

    Every `PVSNPCKT` / `PVSNP3ST` `WORD_SLICE_LIT` is decoded LIVE into its verified item's
    theorem and body (ZERO dead imports; flipping any bit breaks Ring-2 verification!).
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    results: Dict[str, Any] = {}

    # 1. ANTI-VAC-PVSNP-2a: Spec_CircuitLB(const_fn, >= 1) -> Empty (witness decoded LIVE from PVSNPCKT!)
    sb2a = B.SlabBuilder()
    pr2a = CompPrelude(sb2a, include_pigeonhole=False)
    cc2a = CircuitCore(sb2a, pr2a)

    wit2a_slice = pack_circuit_slice(
        n_vars=4, basis_id=BASIS_B2, out_wire=0, target_fn_id=TARGET_FN_CONST0, expected_tt=0, gates=(),
    )
    ws2a_h = sb2a.add_import_def(B.word_slice(), B.word_slice_lit(wit2a_slice))

    c_const0 = cc2a.mk_circuit_from_ws(ws2a_h, 4, (), 0)
    lb_const_ty = cc2a.circuit_size_lb(cc2a.ws_nat_field(ws2a_h, 2), B.const(cc2a.basis_b2_d), B.const(cc2a.const_false_d), B.nat_lit(1))
    pf_const_refute = cc2a.bind_ws_pin(
        ws2a_h,
        wit2a_slice,
        B.lam(
            "hlb", lb_const_ty,
            lambda hlb: pr2a.contradict_le_const(
                1, 0,
                B.app(
                    hlb, cc2a.ws_nat_field(ws2a_h, 3), c_const0,
                    B.lam("g", B.nat(), lambda g: lam_const(pr2a.nat_lt(g, cc2a.ws_nat_field(ws2a_h, 3)), B.tt())),
                    B.lam("x", cc2a.assign_ty, lambda _x: B.refl_f(B.bool_t(), B.false_v())),
                ),
            ),
        ),
    )
    sb2a.add_thm(not_f(lb_const_ty), pf_const_refute, name="anti_vac_pvsnp_2a_const_lb")
    built2a = sb2a.build()
    p2a = out_dir.joinpath("anti_vac_pvsnp_2a.slab")
    p2a.write_bytes(built2a.slab_bytes)
    par2a = verify_opposite_ccx_parity(p2a)
    assert par2a["ok"], f"ANTI-VAC-PVSNP-2a Ring-2 parity failed: {par2a}"
    raw2a = {
        "id": "ANTI-VAC-PVSNP-2a",
        "kind": "PVSNPCKT",
        "n_vars": 4,
        "basis_id": BASIS_B2,
        "out_wire": 0,
        "target_fn_id": TARGET_FN_CONST0,
        "expected_tt": 0,
        "gates": [],
        "slab": p2a.name,
    }
    out_dir.joinpath("anti_vac_pvsnp_2a.json").write_text(json.dumps(raw2a, indent=2) + "\n", encoding="utf-8")
    results["ANTI-VAC-PVSNP-2a"] = {
        "path": str(p2a),
        "raw_json": str(out_dir.joinpath("anti_vac_pvsnp_2a.json")),
        "merkle_root": built2a.content_merkle_root.hex(),
        "claim_cid": built2a.items[0].cid.hex(),
        "zone_a_len": built2a.zone_a_len,
        "node_count": built2a.items[0].node_count,
        "parity": par2a,
    }

    # 2. ANTI-VAC-PVSNP-2b: Spec_CircuitLB(parity_4, > 3*4 = 13) -> Empty (3-gate XOR chain decoded LIVE from PVSNPCKT!)
    sb2b = B.SlabBuilder()
    pr2b = CompPrelude(sb2b, include_pigeonhole=False)
    cc2b = CircuitCore(sb2b, pr2b)

    par4_gates = [(6, 2, 3), (6, 6, 4), (6, 7, 5)]  # XOR chain: x0^x1, (x0^x1)^x2, ((x0^x1)^x2)^x3
    par4_tt = sum((1 << x) for x in range(16) if (bin(x).count("1") & 1) == 1)
    wit2b_slice = pack_circuit_slice(
        n_vars=4, basis_id=BASIS_B2, out_wire=8, target_fn_id=TARGET_FN_PARITY, expected_tt=par4_tt, gates=par4_gates,
    )
    ws2b_h = sb2b.add_import_def(B.word_slice(), B.word_slice_lit(wit2b_slice))

    c_par4 = cc2b.mk_circuit_from_ws(ws2b_h, 4, par4_gates, 8)
    par4_fn = B.app(B.const(cc2b.parity_fn_d), cc2b.ws_nat_field(ws2b_h, 2))
    lb_par4_ty = cc2b.circuit_size_lb(cc2b.ws_nat_field(ws2b_h, 2), B.const(cc2b.basis_b2_d), par4_fn, B.nat_lit(13))
    pf_par4_comp = cc2b.prove_concrete_computes_by_cases(4, 3, c_par4, par4_fn)
    pf_par4_refute = cc2b.bind_ws_pin(
        ws2b_h,
        wit2b_slice,
        B.lam(
            "hlb", lb_par4_ty,
            lambda hlb: pr2b.contradict_le_const(
                13, 3,
                B.app(
                    hlb, cc2b.ws_nat_field(ws2b_h, 3), c_par4,
                    B.lam("g", B.nat(), lambda g: lam_const(pr2b.nat_lt(g, cc2b.ws_nat_field(ws2b_h, 3)), B.tt())),
                    pf_par4_comp,
                ),
            ),
        ),
    )
    sb2b.add_thm(not_f(lb_par4_ty), pf_par4_refute, name="anti_vac_pvsnp_2b_parity4_lb")
    built2b = sb2b.build()
    p2b = out_dir.joinpath("anti_vac_pvsnp_2b.slab")
    p2b.write_bytes(built2b.slab_bytes)
    par2b = verify_opposite_ccx_parity(p2b)
    assert par2b["ok"], f"ANTI-VAC-PVSNP-2b Ring-2 parity failed: {par2b}"
    raw2b = {
        "id": "ANTI-VAC-PVSNP-2b",
        "kind": "PVSNPCKT",
        "n_vars": 4,
        "basis_id": BASIS_B2,
        "out_wire": 8,
        "target_fn_id": TARGET_FN_PARITY,
        "expected_tt": par4_tt,
        "gates": [[op, i1, i2] for (op, i1, i2) in par4_gates],
        "slab": p2b.name,
    }
    out_dir.joinpath("anti_vac_pvsnp_2b.json").write_text(json.dumps(raw2b, indent=2) + "\n", encoding="utf-8")
    results["ANTI-VAC-PVSNP-2b"] = {
        "path": str(p2b),
        "raw_json": str(out_dir.joinpath("anti_vac_pvsnp_2b.json")),
        "merkle_root": built2b.content_merkle_root.hex(),
        "claim_cid": built2b.items[0].cid.hex(),
        "zone_a_len": built2b.zone_a_len,
        "node_count": built2b.items[0].node_count,
        "parity": par2b,
    }

    # 3. ANTI-VAC-PVSNP-3: Spec_3SAT_UNSAT(sat_cnf_4v4c) -> Empty (CNF & witness decoded LIVE from PVSNP3ST!)
    sb3 = B.SlabBuilder()
    pr3 = CompPrelude(sb3, include_pigeonhole=False)
    cc3 = CircuitCore(sb3, pr3)

    # Clauses: (x0 | ~x1 | x2) & (~x0 | x1 | x3) & (x1 | x2 | ~x3) & (~x0 | ~x2 | x3)
    # Satisfied by x = (1, 1, 0, 1) -> witness_bits = 0b1011 = 11
    clauses_raw = [
        ((0, 0), (1, 1), (0, 2)),
        ((1, 0), (0, 1), (0, 3)),
        ((0, 1), (0, 2), (1, 3)),
        ((1, 0), (1, 2), (0, 3)),
    ]
    witness_bits = 0b1011
    wit3_slice = pack_sat3_slice(4, clauses_raw, witness_bits)
    ws3_h = sb3.add_import_def(B.word_slice(), B.word_slice_lit(wit3_slice))

    sat_cnf_d = sb3.add_import_def(
        B.arrow(B.nat(), cc3.clause3_ty),
        B.lam("j", B.nat(), lambda j: B.app(B.const(cc3.d_ws_3st_clause), B.const(ws3_h), j)),
    )
    x_wit_d = sb3.add_import_def(
        cc3.assign_ty,
        B.app(B.const(cc3.d_ws_3st_witness), B.const(ws3_h)),
    )

    unsat_ty = cc3.spec_3sat_unsat(cc3.ws_nat_field(ws3_h, 3), B.const(sat_cnf_d))
    pf_unsat_refute = cc3.bind_ws_pin(
        ws3_h,
        wit3_slice,
        B.lam(
            "hunsat", unsat_ty,
            lambda hunsat: pr3.true_ne_false(B.app(hunsat, B.const(x_wit_d))),
        ),
    )
    sb3.add_thm(not_f(unsat_ty), pf_unsat_refute, name="anti_vac_pvsnp_3_3sat_unsat")
    built3 = sb3.build()
    p3 = out_dir.joinpath("anti_vac_pvsnp_3.slab")
    p3.write_bytes(built3.slab_bytes)
    par3 = verify_opposite_ccx_parity(p3)
    assert par3["ok"], f"ANTI-VAC-PVSNP-3 Ring-2 parity failed: {par3}"
    raw3 = {
        "id": "ANTI-VAC-PVSNP-3",
        "kind": "PVSNP3ST",
        "n_vars": 4,
        "n_clauses": 4,
        "witness_bits": witness_bits,
        "clauses": [[[l[0], l[1]] for l in cl] for cl in clauses_raw],
        "slab": p3.name,
    }
    out_dir.joinpath("anti_vac_pvsnp_3.json").write_text(json.dumps(raw3, indent=2) + "\n", encoding="utf-8")
    results["ANTI-VAC-PVSNP-3"] = {
        "path": str(p3),
        "raw_json": str(out_dir.joinpath("anti_vac_pvsnp_3.json")),
        "merkle_root": built3.content_merkle_root.hex(),
        "claim_cid": built3.items[0].cid.hex(),
        "zone_a_len": built3.zone_a_len,
        "node_count": built3.items[0].node_count,
        "parity": par3,
    }

    return results


if __name__ == "__main__":
    res = build_rung1_circuit_slabs()
    for k, v in res.items():
        print(f"{k}: PASS r_n={v['parity']['r_n'][:16]}... nodes={v['node_count']} wall_ns={v['parity']['wall_ns']}")
