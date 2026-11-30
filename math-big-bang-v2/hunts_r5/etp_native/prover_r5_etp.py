"""Pure-Integer Provers & Zero-Axiom Module-A `.slab` Compilers (`hunts_r5/etp_native`).

Provides ALL 4 verified proof engines (strictly ZERO floats, ZERO `/` true division,
ZERO classical axioms, `caps = 0`, `axiom_mask = 0x0000`, `0` dead slices):
  1. Sub-Track 1A (`prove_eq_implication` + `certify_eq_universal_slab`):
       Pure-integer bidirectional equational prover compiling deep (`>= 8`-step,
       non-singleton-forcing) equational implications into TRUE UNIVERSAL
       INFINITE-MAGMA dependent-type Module-A `.slab` theorems (`0` SilVM,
       `0` Word64, `0` axioms, `0` `siv3_pp` warnings).
  2. Sub-Track 1B (`probe_min_sep_order_cadical` + `certify_eq_sep_slab`):
       Exhaustive `n = 2` (16 magmas) + exhaustive `n = 3` (all 19,683 magmas via
       3,330 S_3 classes) + optimized sound-S_k `CaDiCaL 2.1.2` sharpness prover
       for `4 <= k < n` (`n <= 16`) explicitly distinguishing `PROVED_SHARP_AT_n`
       vs `UPPER_BOUND_AT_n`, paired with zero-axiom `SilVM-0` arbitrary `n <= 16`
       separating magma `.slab` verifier (`EQSEPR5`).
  3. Sub-Track 2 (`certify_bool7_pareto_slab`):
       Zero-axiom `SilVM-0` exact 128-bit `bool7` (`s <= 18` gates!) circuit +
       7-stage Fast Mobius ANF + 128-point signed integer FWHT + Wiener-Khinchin
       autocorrelation `.slab` (`BOOL7PR3`).
  4. Sub-Track 3 (`verify_bv_target_cadical` + `certify_bv_lrat_slab`):
       Exact Tseitin bit-blasting + `CaDiCaL 2.1.2` `--lrat=true --binary=false`
       UNSAT extraction + END-TO-END ZERO-TRUST `SilVM-0` Tseitin Bit-Blaster +
       LRAT RUP UNSAT `.slab` (`BVLRATR5`) over 14-bit ops (`s <= 14`, 7 SWAR
       input wires, 5-bit shifts `1..31`) for all 4 Round-5 targets:
       `0: popcount8 (W=32, in=8)`, `1: bitrev8 (W=8, in=8)`,
       `2: sbox4_present_bit1 (W=8, in=4)`, `3: aes_xtime8 (W=8, in=8)`.
"""

from __future__ import annotations

import ctypes
import os
import subprocess
import sys
import tempfile
import threading
import time
from collections import deque
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

THIS_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = THIS_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import verify_v3  # noqa: E402
from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.complexity import barriers_guard as BG  # noqa: E402
from build_const_r5_etp import (  # noqa: E402
    AstNode,
    BV_CONST_WIRE_VALS,
    BV_N_INPUT_WIRES,
    BV_OP_ADD,
    BV_OP_AND,
    BV_OP_CLMUL,
    BV_OP_MUL,
    BV_OP_NOT,
    BV_OP_OR,
    BV_OP_SHL,
    BV_OP_SHR,
    BV_OP_SUB,
    BV_OP_XOR,
    BV_TARGET_SPECS,
    MASK16,
    MASK32,
    MASK64,
    MAX_BOOL7_GATES,
    MAX_BV_INSTS,
    N_BV_TARGETS,
    ast_ops,
    ast_to_term,
    canon_eq,
    check_magma_eq16,
    enum_order3_iso_classes,
    eq_num_vars,
    eq_total_ops,
    eval_bv14_expr,
    eval_bv_target_exact,
    format_ast,
    format_eq,
    is_magma_nondegenerate16,
    pack_order3_m18,
    sm64_next,
    term_to_ast,
    unpack_bool_gate,
    unpack_bv_inst,
    unpack_order3_m18_to_tbl16,
)

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
SIV3_PP_BIN: Path = Path(r"E:\math-big-bang-v2\hunts_r3\bin\siv3_pp.exe")
CADICAL_EXE: Path = BG.CADICAL_EXE

MAGIC_EQSEP_R5: int = 0x4551534550523500   # "EQSEPR5\x00"
MAGIC_BOOL7_R3: int = 0x424F4F4C37505233   # "BOOL7PR3"
MAGIC_BVLRAT_R5: int = 0x42564C5241545235  # "BVLRATR5"

# Round-5: Exclude ALL 1-op trivial premises, constant-product premises & singleton-forcing premises!
TRIVIAL_EQ1A_PREMISES: Set[int] = {
    canon_eq(ast_to_term(("*", 0, 0)), ast_to_term(0)),             # (x * x) = x (idempotence)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(0)),             # (x * y) = x (left projection)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(1)),             # (x * y) = y (right projection)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(("*", 1, 0))),   # (x * y) = (y * x) (commutativity)
    canon_eq(ast_to_term(("*", 0, 0)), ast_to_term(("*", 1, 1))),   # (x * x) = (y * y) (constant square)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(("*", 0, 2))),   # (x * y) = (x * z) (right-const)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(("*", 2, 1))),   # (x * y) = (z * y) (left-const)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(("*", 2, 2))),   # (x * y) = (z * z) (constant op)
    canon_eq(ast_to_term(("*", 0, 0)), ast_to_term(1)),             # (x * x) = y (singleton-forcing)
    canon_eq(ast_to_term(("*", 0, 1)), ast_to_term(2)),             # (x * y) = z (singleton-forcing)
}
MIN_EQ1A_CHAMPION_STEPS: int = 8


# ---------------------------------------------------------------------------
# Win32 40 x 25 ms Atomic Replace & Opposite-L3-CCX Dual Verifier + siv3_pp
# ---------------------------------------------------------------------------

def sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        end_ns = time.monotonic_ns() + int(ms) * 1_000_000
        while time.monotonic_ns() < end_ns:
            pass


def safe_replace(src: Path, dst: Path) -> None:
    last_err: Optional[BaseException] = None
    for _ in range(40):
        try:
            os.replace(src, dst)
            return
        except OSError as exc:
            last_err = exc
            sleep_ms(25)
    raise OSError(f"os.replace failed after 40 retries ({src} -> {dst}): {last_err}")


def atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}.{time.monotonic_ns()}")
    tmp.write_bytes(data)
    safe_replace(tmp, path)


def safe_read_bytes(path: Path) -> bytes:
    """Read file bytes with 40 x 25 ms pure-integer Win32 retry on transient NTFS/Defender locks."""
    last_err: Optional[OSError] = None
    for attempt in range(40):
        try:
            return path.read_bytes()
        except FileNotFoundError:
            raise
        except (PermissionError, OSError) as exc:
            last_err = exc
            if attempt + 1 < 40:
                sleep_ms(25)
    assert last_err is not None
    raise last_err


def safe_read_text(path: Path, encoding: str = "utf-8") -> str:
    return safe_read_bytes(path).decode(encoding)


def atomic_write_text(path: Path, text: str) -> None:
    atomic_write_bytes(path, text.encode("utf-8"))


def discover_l3_ccx_masks() -> Tuple[int, int]:
    masks = verify_v3.discover_l3_ccx_masks()
    if len(masks) >= 2:
        return int(masks[0]), int(masks[1])
    return 0x00FF, 0xFF00


def _run_dual_ccx(
    slab_path: Path,
    nonce: str,
    timeout_s: int = 180,
) -> Tuple[int, str, str, int, str, str, int, int, int]:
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
    return (
        int(pa.returncode),
        out_a.strip(),
        err_a.strip(),
        int(pb.returncode),
        out_b.strip(),
        err_b.strip(),
        ccx0,
        ccx1,
        wall_ns,
    )


def run_siv3_pp_text(slab_path: Path, max_chars: int = 2048) -> str:
    if not SIV3_PP_BIN.is_file():
        return "(siv3_pp.exe missing)"
    res = subprocess.run(
        [str(SIV3_PP_BIN), str(slab_path), "--max-expr-chars", str(max_chars)],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    return res.stdout.strip() if res.returncode == 0 else f"(siv3_pp rc={res.returncode}: {res.stderr.strip()})"


def verify_opposite_ccx_with_tamper(slab_path: Path, zone_a_len: int, timeout_s: int = 180) -> Dict[str, Any]:
    if not C99_BIN.is_file() or not RUST_BIN.is_file():
        raise FileNotFoundError(f"Missing Ring-2 checkers: C99={C99_BIN}, Rust={RUST_BIN}")

    nonce = os.urandom(16).hex()
    rc_a, sa, ea, rc_b, sb, eb, ccx0, ccx1, wall_ns = _run_dual_ccx(slab_path, nonce, timeout_s)
    if not (rc_a == 0 and rc_b == 0 and sa == sb and sa.startswith("OK ")):
        raise RuntimeError(
            f"Dual-CCX parity failed on {slab_path.name}: "
            f"C99=({rc_a}, {sa!r}, {ea!r}) Rust=({rc_b}, {sb!r}, {eb!r})"
        )
    parts = sa.split()

    # 1-bit Zone-A tamper rejection test
    raw = bytearray(safe_read_bytes(slab_path))
    flip_pos = 16 if zone_a_len > 32 else max(0, len(raw) // 2)
    raw[flip_pos] ^= 1
    tamper_path = slab_path.parent.joinpath(f"{slab_path.name}.tamper.{os.getpid()}.{time.monotonic_ns()}.slab")
    try:
        tamper_path.write_bytes(bytes(raw))
        t_nonce = os.urandom(16).hex()
        trc_a, _tsa, _tea, trc_b, _tsb, _teb, _, _, _ = _run_dual_ccx(tamper_path, t_nonce, timeout_s)
        if trc_a == 0 or trc_b == 0:
            raise RuntimeError(f"1-bit Zone-A tamper NOT rejected on {slab_path.name}: C99={trc_a}, Rust={trc_b}")
    finally:
        if tamper_path.exists():
            try:
                tamper_path.unlink()
            except OSError:
                pass

    return {
        "r_n": parts[1],
        "units": int(parts[2]),
        "vm_steps": int(parts[3]),
        "nonce": nonce,
        "ccx_a": hex(ccx0),
        "ccx_b": hex(ccx1),
        "wall_ns": wall_ns,
        "parity_ok": True,
        "tamper_rejected": True,
    }


def _emit_mov64(a: S.SilVMAssembler, rd: int, val: int, tmp: int) -> None:
    """Load arbitrary 64-bit unsigned integer into `rd` using 38-bit `movi` + shift."""
    v = int(val) & MASK64
    hi = v >> 32
    lo = v & MASK32
    if hi == 0:
        a.movi(rd, lo)
        return
    a.movi(rd, hi)
    a.movi(tmp, 32)
    a.shl(rd, rd, tmp)
    if lo != 0:
        a.movi(tmp, lo)
        a.bit_or(rd, rd, tmp)


def _check_silvm_canary_rejected_c99(
    prog_w: Sequence[int],
    bad_inp: Sequence[int],
    mem_len: int,
    gas: int,
    tmp_dir: Path,
    tag: str,
) -> None:
    """Compile negative canary SilVM-0 slab and confirm C99 Ring-2 checker strictly REJECTS it (rc != 0)."""
    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(bad_inp)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(mem_len)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=f"canary_{tag}",
    )
    built = sb.build()
    cp = tmp_dir.joinpath(f"canary_{tag}_{os.getpid()}_{time.monotonic_ns()}.slab")
    try:
        cp.write_bytes(built.slab_bytes)
        nonce = os.urandom(16).hex()
        res = subprocess.run(
            [str(C99_BIN), "verify", str(cp), "--nonce", nonce],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if res.returncode == 0:
            raise RuntimeError(f"Negative canary {tag} was NOT rejected by C99 checker: {res.stdout.strip()!r}")
    finally:
        if cp.exists():
            try:
                cp.unlink()
            except OSError:
                pass


# ---------------------------------------------------------------------------
# 1A. Pure-Integer Equational Prover (Bidirectional Rewrite) +
#     TRUE UNIVERSAL INFINITE-MAGMA Dependent-Type Module-A `.slab`
# ---------------------------------------------------------------------------

def _ast_vars(nd: AstNode, out: Set[int]) -> None:
    if isinstance(nd, int):
        out.add(nd)
    else:
        _ast_vars(nd[1], out)
        _ast_vars(nd[2], out)


def _match_pat(pat: AstNode, term: AstNode, env: Dict[int, AstNode]) -> bool:
    if isinstance(pat, int):
        prev = env.get(pat)
        if prev is None:
            env[pat] = term
            return True
        return prev == term
    if isinstance(term, int):
        return False
    return _match_pat(pat[1], term[1], env) and _match_pat(pat[2], term[2], env)


def _apply_subst(nd: AstNode, env: Dict[int, AstNode]) -> AstNode:
    if isinstance(nd, int):
        return env.get(nd, nd)
    return ("*", _apply_subst(nd[1], env), _apply_subst(nd[2], env))


def _replace_at_path(nd: AstNode, path: Tuple[int, ...], repl: AstNode) -> AstNode:
    if not path:
        return repl
    assert not isinstance(nd, int)
    if path[0] == 0:
        return ("*", _replace_at_path(nd[1], path[1:], repl), nd[2])
    return ("*", nd[1], _replace_at_path(nd[2], path[1:], repl))


def _iter_subterms(nd: AstNode, prefix: Tuple[int, ...] = ()) -> List[Tuple[Tuple[int, ...], AstNode]]:
    out: List[Tuple[Tuple[int, ...], AstNode]] = [(prefix, nd)]
    if not isinstance(nd, int):
        out.extend(_iter_subterms(nd[1], prefix + (0,)))
        out.extend(_iter_subterms(nd[2], prefix + (1,)))
    return out


# Proof step: (path, is_fwd_rule_L_to_R, subst_tuple_3)
EqStep = Tuple[Tuple[int, ...], bool, Tuple[AstNode, AstNode, AstNode]]


def _one_step_rewrites(
    term: AstNode,
    rule_l: AstNode,
    rule_r: AstNode,
    max_ops: int,
    free_cands: Sequence[AstNode],
) -> List[Tuple[AstNode, EqStep]]:
    out: List[Tuple[AstNode, EqStep]] = []
    seen_nxt: Set[AstNode] = set()
    subs = _iter_subterms(term)

    for is_fwd, pat, rep in ((True, rule_l, rule_r), (False, rule_r, rule_l)):
        rep_vars: Set[int] = set()
        _ast_vars(rep, rep_vars)
        pat_vars: Set[int] = set()
        _ast_vars(pat, pat_vars)
        free_vs = sorted(rep_vars - pat_vars)

        for path, sub in subs:
            env: Dict[int, AstNode] = {}
            if not _match_pat(pat, sub, env):
                continue
            if not free_vs:
                new_sub = _apply_subst(rep, env)
                nxt = _replace_at_path(term, path, new_sub)
                if nxt != term and ast_ops(nxt) <= max_ops and nxt not in seen_nxt:
                    seen_nxt.add(nxt)
                    st3 = (env.get(0, 0), env.get(1, 1), env.get(2, 2))
                    out.append((nxt, (path, is_fwd, st3)))
            elif len(free_vs) == 1:
                fv = free_vs[0]
                for cand in free_cands:
                    env2 = dict(env)
                    env2[fv] = cand
                    new_sub = _apply_subst(rep, env2)
                    nxt = _replace_at_path(term, path, new_sub)
                    if nxt != term and ast_ops(nxt) <= max_ops and nxt not in seen_nxt:
                        seen_nxt.add(nxt)
                        st3 = (env2.get(0, 0), env2.get(1, 1), env2.get(2, 2))
                        out.append((nxt, (path, is_fwd, st3)))
            elif len(free_vs) == 2:
                fv0, fv1 = free_vs[0], free_vs[1]
                for c0 in free_cands[:3]:
                    for c1 in free_cands[:3]:
                        env2 = dict(env)
                        env2[fv0] = c0
                        env2[fv1] = c1
                        new_sub = _apply_subst(rep, env2)
                        nxt = _replace_at_path(term, path, new_sub)
                        if nxt != term and ast_ops(nxt) <= max_ops and nxt not in seen_nxt:
                            seen_nxt.add(nxt)
                            st3 = (env2.get(0, 0), env2.get(1, 1), env2.get(2, 2))
                            out.append((nxt, (path, is_fwd, st3)))
    return out


def prove_eq_implication(
    l1_u64: int,
    l2_u64: int,
    max_depth_each: int = 7,
    max_ops: int = 11,
    max_nodes: int = 650,
) -> Optional[List[Tuple[AstNode, AstNode, EqStep]]]:
    """Pure-integer bidirectional equational prover for `∀ M, (M |= L1) -> (M |= L2)`.

    Returns an exact verified proof chain `[(t_0, t_1, step_0), ..., (t_{k-1}, t_k, step_{k-1})]`
    where `t_0 == L2_lhs` and `t_k == L2_rhs`, or `None` if no proof found within budget.
    """
    r_l = term_to_ast(l1_u64 & MASK32)
    r_r = term_to_ast((l1_u64 >> 32) & MASK32)
    src = term_to_ast(l2_u64 & MASK32)
    dst = term_to_ast((l2_u64 >> 32) & MASK32)
    if src == dst:
        return []

    free_cands: List[AstNode] = [0, 1, 2]
    for _p, st in _iter_subterms(src) + _iter_subterms(dst):
        if st not in free_cands and ast_ops(st) <= 2:
            free_cands.append(st)
        if len(free_cands) >= 6:
            break

    fwd: Dict[AstNode, Optional[Tuple[AstNode, EqStep]]] = {src: None}
    bwd: Dict[AstNode, Optional[Tuple[AstNode, EqStep]]] = {dst: None}
    qf: deque[Tuple[AstNode, int]] = deque([(src, 0)])
    qb: deque[Tuple[AstNode, int]] = deque([(dst, 0)])

    meet: Optional[AstNode] = None

    while (qf or qb) and (len(fwd) + len(bwd)) < max_nodes:
        if qf:
            cur, dep = qf.popleft()
            if dep < max_depth_each:
                for nxt, step in _one_step_rewrites(cur, r_l, r_r, max_ops, free_cands):
                    if nxt not in fwd:
                        fwd[nxt] = (cur, step)
                        if nxt in bwd:
                            meet = nxt
                            break
                        if len(fwd) + len(bwd) < max_nodes:
                            qf.append((nxt, dep + 1))
                if meet is not None:
                    break
        if qb:
            cur, dep = qb.popleft()
            if dep < max_depth_each:
                for nxt, step in _one_step_rewrites(cur, r_l, r_r, max_ops, free_cands):
                    if nxt not in bwd:
                        bwd[nxt] = (cur, step)
                        if nxt in fwd:
                            meet = nxt
                            break
                        if len(fwd) + len(bwd) < max_nodes:
                            qb.append((nxt, dep + 1))
                if meet is not None:
                    break

    if meet is None:
        return None

    chain_f: List[Tuple[AstNode, AstNode, EqStep]] = []
    cur = meet
    while fwd[cur] is not None:
        prev, st = fwd[cur]  # type: ignore[misc]
        chain_f.append((prev, cur, st))
        cur = prev
    chain_f.reverse()

    chain_b: List[Tuple[AstNode, AstNode, EqStep]] = []
    cur = meet
    while bwd[cur] is not None:
        nxt, (path, is_fwd, st3) = bwd[cur]  # type: ignore[misc]
        chain_b.append((cur, nxt, (path, not is_fwd, st3)))
        cur = nxt

    full_chain = chain_f + chain_b
    chk = src
    for t_a, t_b, (path, is_fwd, st3) in full_chain:
        assert t_a == chk
        env = {0: st3[0], 1: st3[1], 2: st3[2]}
        sub_from = _apply_subst(r_l if is_fwd else r_r, env)
        sub_to = _apply_subst(r_r if is_fwd else r_l, env)
        assert _replace_at_path(t_a, path, sub_from) == t_a
        assert _replace_at_path(t_a, path, sub_to) == t_b
        chk = t_b
    assert chk == dst
    return full_chain


def _ast_to_mod_a_expr(nd: AstNode, op_e: B.Expr, vx: B.Expr, vy: B.Expr, vz: B.Expr) -> B.Expr:
    if isinstance(nd, int):
        return vx if nd == 0 else (vy if nd == 1 else vz)
    return B.app(op_e, _ast_to_mod_a_expr(nd[1], op_e, vx, vy, vz), _ast_to_mod_a_expr(nd[2], op_e, vx, vy, vz))


def certify_eq_universal_slab(
    slab_path: Path,
    l1_u64: int,
    l2_u64: int,
    proof_chain: Sequence[Tuple[AstNode, AstNode, EqStep]],
    thm_name: str,
) -> Dict[str, Any]:
    """Compile TRUE UNIVERSAL INFINITE-MAGMA Module-A `.slab` theorem (`0` SilVM, `0` Word64, `0` axioms!)."""
    t0 = time.perf_counter_ns()
    r_l = term_to_ast(l1_u64 & MASK32)
    r_r = term_to_ast((l1_u64 >> 32) & MASK32)
    g_l = term_to_ast(l2_u64 & MASK32)
    g_r = term_to_ast((l2_u64 >> 32) & MASK32)

    sb = B.SlabBuilder()
    d_sym = sb.add_import_def(
        B.pi("A", B.sort_f(0), lambda a: B.pis([("x", a), ("y", a)], lambda x, y: B.arrow(B.idf(a, x, y), B.idf(a, y, x)))),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lams(
                [("x", a), ("y", a)],
                lambda x, y: B.lam(
                    "e",
                    B.idf(a, x, y),
                    lambda e: B.j_f(
                        a,
                        x,
                        B.lam("yv", a, lambda yv: L.lam_const(B.idf(a, x, yv), B.idf(a, yv, x))),
                        B.refl_f(a, x),
                        y,
                        e,
                    ),
                ),
            ),
        ),
    )
    d_trans = sb.add_import_def(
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
                    "e1",
                    B.idf(a, x, y),
                    lambda e1: B.lam(
                        "e2",
                        B.idf(a, y, z),
                        lambda e2: B.j_f(
                            a,
                            y,
                            B.lam("zv", a, lambda zv: L.lam_const(B.idf(a, y, zv), B.idf(a, x, zv))),
                            e1,
                            z,
                            e2,
                        ),
                    ),
                ),
            ),
        ),
    )
    d_cong_l = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.pi(
                "op",
                B.arrow(a, B.arrow(a, a)),
                lambda op: B.pis(
                    [("u", a), ("v", a), ("w", a)],
                    lambda u, v, w: B.arrow(B.idf(a, u, v), B.idf(a, B.app(op, u, w), B.app(op, v, w))),
                ),
            ),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "op",
                B.arrow(a, B.arrow(a, a)),
                lambda op: B.lams(
                    [("u", a), ("v", a), ("w", a)],
                    lambda u, v, w: B.lam(
                        "e",
                        B.idf(a, u, v),
                        lambda e: B.j_f(
                            a,
                            u,
                            B.lam("vv", a, lambda vv: L.lam_const(B.idf(a, u, vv), B.idf(a, B.app(op, u, w), B.app(op, vv, w)))),
                            B.refl_f(a, B.app(op, u, w)),
                            v,
                            e,
                        ),
                    ),
                ),
            ),
        ),
    )
    d_cong_r = sb.add_import_def(
        B.pi(
            "A",
            B.sort_f(0),
            lambda a: B.pi(
                "op",
                B.arrow(a, B.arrow(a, a)),
                lambda op: B.pis(
                    [("w", a), ("u", a), ("v", a)],
                    lambda w, u, v: B.arrow(B.idf(a, u, v), B.idf(a, B.app(op, w, u), B.app(op, w, v))),
                ),
            ),
        ),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "op",
                B.arrow(a, B.arrow(a, a)),
                lambda op: B.lams(
                    [("w", a), ("u", a), ("v", a)],
                    lambda w, u, v: B.lam(
                        "e",
                        B.idf(a, u, v),
                        lambda e: B.j_f(
                            a,
                            u,
                            B.lam("vv", a, lambda vv: L.lam_const(B.idf(a, u, vv), B.idf(a, B.app(op, w, u), B.app(op, w, vv)))),
                            B.refl_f(a, B.app(op, w, u)),
                            v,
                            e,
                        ),
                    ),
                ),
            ),
        ),
    )

    def _build_step_proof(
        a_ty: B.Expr,
        op_e: B.Expr,
        h_e: B.Expr,
        vx: B.Expr,
        vy: B.Expr,
        vz: B.Expr,
        t_from: AstNode,
        t_to: AstNode,
        path: Tuple[int, ...],
        is_fwd: bool,
        st3: Tuple[AstNode, AstNode, AstNode],
    ) -> B.Expr:
        if not path:
            e0 = _ast_to_mod_a_expr(st3[0], op_e, vx, vy, vz)
            e1 = _ast_to_mod_a_expr(st3[1], op_e, vx, vy, vz)
            e2 = _ast_to_mod_a_expr(st3[2], op_e, vx, vy, vz)
            inst_p = B.app(h_e, e0, e1, e2)
            if is_fwd:
                return inst_p
            lhs_e = _ast_to_mod_a_expr(r_l, op_e, e0, e1, e2)
            rhs_e = _ast_to_mod_a_expr(r_r, op_e, e0, e1, e2)
            return B.app(B.const(d_sym), a_ty, lhs_e, rhs_e, inst_p)
        assert not isinstance(t_from, int) and not isinstance(t_to, int)
        if path[0] == 0:
            sub_p = _build_step_proof(a_ty, op_e, h_e, vx, vy, vz, t_from[1], t_to[1], path[1:], is_fwd, st3)
            u_e = _ast_to_mod_a_expr(t_from[1], op_e, vx, vy, vz)
            v_e = _ast_to_mod_a_expr(t_to[1], op_e, vx, vy, vz)
            w_e = _ast_to_mod_a_expr(t_from[2], op_e, vx, vy, vz)
            return B.app(B.const(d_cong_l), a_ty, op_e, u_e, v_e, w_e, sub_p)
        sub_p = _build_step_proof(a_ty, op_e, h_e, vx, vy, vz, t_from[2], t_to[2], path[1:], is_fwd, st3)
        w_e = _ast_to_mod_a_expr(t_from[1], op_e, vx, vy, vz)
        u_e = _ast_to_mod_a_expr(t_from[2], op_e, vx, vy, vz)
        v_e = _ast_to_mod_a_expr(t_to[2], op_e, vx, vy, vz)
        return B.app(B.const(d_cong_r), a_ty, op_e, w_e, u_e, v_e, sub_p)

    def _hyp_ty(a: B.Expr, op: B.Expr) -> B.Expr:
        return B.pis(
            [("u", a), ("v", a), ("w", a)],
            lambda u, v, w: B.idf(a, _ast_to_mod_a_expr(r_l, op, u, v, w), _ast_to_mod_a_expr(r_r, op, u, v, w)),
        )

    thm_ty = B.pi(
        "A",
        B.sort_f(0),
        lambda a: B.pi(
            "op",
            B.arrow(a, B.arrow(a, a)),
            lambda op: B.arrow(
                _hyp_ty(a, op),
                B.pis(
                    [("x", a), ("y", a), ("z", a)],
                    lambda x, y, z: B.idf(a, _ast_to_mod_a_expr(g_l, op, x, y, z), _ast_to_mod_a_expr(g_r, op, x, y, z)),
                ),
            ),
        ),
    )

    def _body_fn(a: B.Expr, op: B.Expr, h: B.Expr, x: B.Expr, y: B.Expr, z: B.Expr) -> B.Expr:
        if not proof_chain:
            return B.refl_f(a, _ast_to_mod_a_expr(g_l, op, x, y, z))
        t_start = proof_chain[0][0]
        acc_t = proof_chain[0][1]
        p_path, p_fwd, p_st3 = proof_chain[0][2]
        acc_p = _build_step_proof(a, op, h, x, y, z, t_start, acc_t, p_path, p_fwd, p_st3)
        start_e = _ast_to_mod_a_expr(t_start, op, x, y, z)
        for t_a, t_b, (sp, sf, ss) in proof_chain[1:]:
            step_p = _build_step_proof(a, op, h, x, y, z, t_a, t_b, sp, sf, ss)
            mid_e = _ast_to_mod_a_expr(t_a, op, x, y, z)
            end_e = _ast_to_mod_a_expr(t_b, op, x, y, z)
            acc_p = B.app(B.const(d_trans), a, start_e, mid_e, end_e, acc_p, step_p)
            acc_t = t_b
        return acc_p

    thm_body = B.lam(
        "A",
        B.sort_f(0),
        lambda a: B.lam(
            "op",
            B.arrow(a, B.arrow(a, a)),
            lambda op: B.lam(
                "H",
                _hyp_ty(a, op),
                lambda h: B.lams([("x", a), ("y", a), ("z", a)], lambda x, y, z: _body_fn(a, op, h, x, y, z)),
            ),
        ),
    )

    sb.add_thm(thm_ty, thm_body, name=thm_name)
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx_with_tamper(slab_path, built.zone_a_len)
    pp_txt = run_siv3_pp_text(slab_path)
    return {
        "kind": "EQ_UNIVERSAL_MOD_A_SLAB",
        "thm_name": thm_name,
        "l1": format_eq(l1_u64),
        "l2": format_eq(l2_u64),
        "proof_steps": len(proof_chain),
        "slab_name": slab_path.name,
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": verify_v3.blake3_hash(built.slab_bytes).hex(),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "vm_steps": ccx["vm_steps"],
        "r_n": ccx["r_n"],
        "ccx_a": ccx["ccx_a"],
        "ccx_b": ccx["ccx_b"],
        "parity_ok": ccx["parity_ok"],
        "tamper_rejected": ccx["tamper_rejected"],
        "siv3_pp_text": pp_txt,
        "wall_ns": time.perf_counter_ns() - t0,
    }


# ---------------------------------------------------------------------------
# 1B. Exhaustive Order-2 (16) & Order-3 (ALL 19,683 Magmas via 3,330 S_3
#     Classes) Bit-Sliced Engine + Sound-S_k CaDiCaL 4..n-1 Prover (`n <= 16`)
#     + `EQSEPR5` SilVM-0 Verifier (`4 <= n <= 16`)
# ---------------------------------------------------------------------------

class Order23ExhaustiveOracle:
    """Bit-sliced pure-integer exhaustive model checker over ALL 16 order-2 magmas
    AND ALL 19,683 order-3 magmas (via all 3,330 S_3-canonical isomorphism classes)."""

    def __init__(self) -> None:
        self._lock: threading.Lock = threading.Lock()
        self._ready: bool = False
        self.iso3: List[Tuple[int, ...]] = []
        self.all3_mask: int = 0
        self.oh3: List[List[List[int]]] = []
        self._sat2_cache: Dict[int, int] = {}
        self._sat3_cache: Dict[int, int] = {}
        self._probe_cache: Dict[Tuple[int, int, int], Dict[str, Any]] = {}

    def _ensure_ready(self) -> None:
        if self._ready:
            return
        with self._lock:
            if self._ready:
                return
            iso = enum_order3_iso_classes()
            m = len(iso)
            oh: List[List[List[int]]] = [[[0, 0, 0] for _ in range(3)] for _ in range(3)]
            for idx, t in enumerate(iso):
                bit = 1 << idx
                for a in range(3):
                    ra = a * 3
                    for b in range(3):
                        oh[a][b][t[ra + b]] |= bit
            self.iso3 = iso
            self.all3_mask = (1 << m) - 1
            self.oh3 = oh
            self._ready = True

    def sat_mask_order2(self, eq_u64: int) -> int:
        eq = int(eq_u64) & MASK64
        with self._lock:
            got = self._sat2_cache.get(eq)
        if got is not None:
            return got
        lhs = term_to_ast(eq & MASK32)
        rhs = term_to_ast((eq >> 32) & MASK32)

        def _ev2(nd: AstNode, m4: int, x: int, y: int, z: int) -> int:
            if isinstance(nd, int):
                return x if nd == 0 else (y if nd == 1 else z)
            a = _ev2(nd[1], m4, x, y, z)
            b = _ev2(nd[2], m4, x, y, z)
            return (m4 >> ((a << 1) | b)) & 1

        mask = 0
        for m4 in range(16):
            ok = True
            for xyz in range(8):
                x = xyz & 1
                y = (xyz >> 1) & 1
                z = (xyz >> 2) & 1
                if _ev2(lhs, m4, x, y, z) != _ev2(rhs, m4, x, y, z):
                    ok = False
                    break
            if ok:
                mask |= 1 << m4
        with self._lock:
            self._sat2_cache[eq] = mask
        return mask

    def sat_mask_order3(self, eq_u64: int) -> int:
        eq = int(eq_u64) & MASK64
        with self._lock:
            got = self._sat3_cache.get(eq)
        if got is not None:
            return got
        self._ensure_ready()
        lhs = term_to_ast(eq & MASK32)
        rhs = term_to_ast((eq >> 32) & MASK32)
        nv = eq_num_vars(eq)
        ny = 3 if nv >= 2 else 1
        nz = 3 if nv >= 3 else 1
        oh = self.oh3

        def _ev3(
            nd: AstNode,
            vx: Tuple[int, int, int],
            vy: Tuple[int, int, int],
            vz: Tuple[int, int, int],
        ) -> Tuple[int, int, int]:
            if isinstance(nd, int):
                return vx if nd == 0 else (vy if nd == 1 else vz)
            a0, a1, a2 = _ev3(nd[1], vx, vy, vz)
            b0, b1, b2 = _ev3(nd[2], vx, vy, vz)
            r0 = 0
            r1 = 0
            r2 = 0
            for ai, av in ((0, a0), (1, a1), (2, a2)):
                if not av:
                    continue
                oha = oh[ai]
                for bi, bv in ((0, b0), (1, b1), (2, b2)):
                    p = av & bv
                    if not p:
                        continue
                    o = oha[bi]
                    r0 |= p & o[0]
                    r1 |= p & o[1]
                    r2 |= p & o[2]
            return (r0, r1, r2)

        alive = self.all3_mask
        for x in range(3):
            vx = (alive if x == 0 else 0, alive if x == 1 else 0, alive if x == 2 else 0)
            for y in range(ny):
                vy = (alive if y == 0 else 0, alive if y == 1 else 0, alive if y == 2 else 0)
                for z in range(nz):
                    vz = (alive if z == 0 else 0, alive if z == 1 else 0, alive if z == 2 else 0)
                    l0, l1, l2 = _ev3(lhs, vx, vy, vz)
                    r0, r1, r2 = _ev3(rhs, vx, vy, vz)
                    alive &= (l0 & r0) | (l1 & r1) | (l2 & r2)
                    if alive == 0:
                        with self._lock:
                            self._sat3_cache[eq] = 0
                        return 0
        with self._lock:
            self._sat3_cache[eq] = alive
        return alive

    def find_order3_separator_tbl16(self, l1_u64: int, l2_u64: int) -> Optional[List[int]]:
        """Return concrete 3x3 separating magma `tbl16` iff ANY of all 19,683 order-3 magmas separates L1 =/=> L2."""
        m1 = self.sat_mask_order3(l1_u64)
        if m1 == 0:
            return None
        m2 = self.sat_mask_order3(l2_u64)
        diff = m1 & (~m2)
        if diff == 0:
            return None
        lsb = diff & -diff
        idx = lsb.bit_length() - 1
        t9 = self.iso3[idx]
        tbl16 = unpack_order3_m18_to_tbl16(pack_order3_m18(t9))
        s1, _ = check_magma_eq16(l1_u64, tbl16, 3)
        s2, _ = check_magma_eq16(l2_u64, tbl16, 3)
        assert s1 and (not s2), f"Internal n=3 bitset witness verification failed at idx={idx}"
        return tbl16


_ORDER23_ORACLE: Order23ExhaustiveOracle = Order23ExhaustiveOracle()


def is_singleton_forcing_premise(
    l1_u64: int,
    tbl16: Optional[Sequence[int]] = None,
    n_wit: int = 0,
) -> bool:
    """Return True iff L1 is syntactically singleton-forcing (`x = T` with `x` not in `T`)
    or has no verified non-degenerate finite model of order >= 2."""
    eq = int(l1_u64) & MASK64
    al = term_to_ast(eq & MASK32)
    ar = term_to_ast((eq >> 32) & MASK32)
    vl: Set[int] = set()
    vr: Set[int] = set()
    _ast_vars(al, vl)
    _ast_vars(ar, vr)
    if isinstance(al, int) and al not in vr:
        return True
    if isinstance(ar, int) and ar not in vl:
        return True
    if tbl16 is not None and n_wit >= 2:
        sat, _ = check_magma_eq16(eq, tbl16, n_wit)
        if sat and is_magma_nondegenerate16(tbl16, n_wit):
            return False
        return True
    m2 = _ORDER23_ORACLE.sat_mask_order2(eq)
    if (m2 & (~((1 << 0) | (1 << 10) | (1 << 12) | (1 << 15)))) != 0:
        return False
    m3 = _ORDER23_ORACLE.sat_mask_order3(eq)
    return m3 == 0


def is_trivial_eq1a_premise(
    l1_u64: int,
    tbl16: Optional[Sequence[int]] = None,
    n_wit: int = 0,
) -> bool:
    eq = int(l1_u64) & MASK64
    if eq in TRIVIAL_EQ1A_PREMISES or eq_total_ops(eq) < 2:
        return True
    return is_singleton_forcing_premise(eq, tbl16=tbl16, n_wit=n_wit)


def _contiguous_unsat_order(tested: Dict[str, str], n_rep: int) -> int:
    best = 1
    for k in range(2, n_rep):
        if tested.get(f"n={k}") == "UNSAT_NO_COUNTERMODEL":
            best = k
        else:
            break
    return best


def probe_min_sep_order_cadical(
    l1_u64: int,
    l2_u64: int,
    max_n_exclusive: int,
    timeout_s: int = 4,
    run_cadical: bool = True,
    conflict_limit: int = 35000,
    max_clauses: int = 450000,
) -> Dict[str, Any]:
    """Exhaustively check ALL 16 order-2 magmas AND ALL 19,683 order-3 magmas, then
    run CaDiCaL 2.1.2 on EVERY order `4 <= k < max_n_exclusive` (`max_n_exclusive <= 16`).

    STRICT SHARPNESS HONESTY INVARIANT:
      * `sharp_at_reported` is True (`sharpness_status == f"PROVED_SHARP_AT_{n_rep}"`)
        IF AND ONLY IF EVERY order `2 <= k < n_rep` is proved `UNSAT_NO_COUNTERMODEL`!
      * If a smaller order `k < n_rep` is SAT, extracts & verifies concrete `tbl16` model:
        `true_min_sep_order = k`, `sharp_at_reported = False`,
        `sharpness_status = f"PROMOTED_SHARP_AT_{k}"` (for `k >= 4`) or `f"SMALLER_SEP_AT_{k}"`.
      * If any order `4 <= k < n_rep` hits conflict limit / timeout / CNF cap (`UNKNOWN`):
        `true_min_sep_order = 0`, `sharp_at_reported = False`,
        `sharpness_status = f"UPPER_BOUND_AT_{n_rep}"` with exact `proved_no_sep_le` recorded!
    """
    l1 = int(l1_u64) & MASK64
    l2 = int(l2_u64) & MASK64
    n_rep = int(max_n_exclusive)
    ckey = (l1, l2, n_rep)
    if run_cadical:
        with _ORDER23_ORACLE._lock:
            cached_probe = _ORDER23_ORACLE._probe_cache.get(ckey)
        if cached_probe is not None:
            return dict(cached_probe)

    tested: Dict[str, str] = {}

    # 1. Exhaustive order-2 (ALL 16 magmas)
    if n_rep > 2:
        m2_1 = _ORDER23_ORACLE.sat_mask_order2(l1)
        m2_2 = _ORDER23_ORACLE.sat_mask_order2(l2)
        if (m2_1 & (~m2_2)) != 0:
            tested["n=2"] = "SAT_SEPARABLE"
            res2: Dict[str, Any] = {
                "ok": True,
                "tested": tested,
                "true_min_sep_order": 2,
                "proved_no_sep_le": 1,
                "sharp_at_reported": False,
                "sharpness_status": "SMALLER_SEP_AT_2",
                "exhaustive_n2_n3": True,
            }
            with _ORDER23_ORACLE._lock:
                _ORDER23_ORACLE._probe_cache[ckey] = res2
            return dict(res2)
        tested["n=2"] = "UNSAT_NO_COUNTERMODEL"

    # 2. Exhaustive order-3 (ALL 19,683 magmas via all 3,330 S_3 iso-classes!)
    if n_rep > 3:
        sep3_tbl = _ORDER23_ORACLE.find_order3_separator_tbl16(l1, l2)
        if sep3_tbl is not None:
            tested["n=3"] = "SAT_SEPARABLE"
            res3: Dict[str, Any] = {
                "ok": True,
                "tested": tested,
                "true_min_sep_order": 3,
                "proved_no_sep_le": 2,
                "sharp_at_reported": False,
                "sharpness_status": "SMALLER_SEP_AT_3",
                "exhaustive_n2_n3": True,
            }
            with _ORDER23_ORACLE._lock:
                _ORDER23_ORACLE._probe_cache[ckey] = res3
            return dict(res3)
        tested["n=3"] = "UNSAT_NO_COUNTERMODEL"

    # 3. If n_rep == 4: exhaustive n=2 UNSAT + exhaustive n=3 UNSAT proves PROVED_SHARP_AT_4!
    if n_rep == 4:
        res4: Dict[str, Any] = {
            "ok": True,
            "tested": tested,
            "true_min_sep_order": 4,
            "proved_no_sep_le": 3,
            "sharp_at_reported": True,
            "sharpness_status": "PROVED_SHARP_AT_4",
            "exhaustive_n2_n3": True,
        }
        with _ORDER23_ORACLE._lock:
            _ORDER23_ORACLE._probe_cache[ckey] = res4
        return dict(res4)

    if not run_cadical:
        tested[f"n=4..{n_rep - 1}"] = "DEFERRED_TO_FINAL_PROBE"
        return {
            "ok": True,
            "tested": tested,
            "true_min_sep_order": 0,
            "proved_no_sep_le": _contiguous_unsat_order(tested, n_rep),
            "sharp_at_reported": False,
            "sharpness_status": f"UPPER_BOUND_AT_{n_rep}",
            "exhaustive_n2_n3": True,
            "needs_cadical": True,
        }

    if not CADICAL_EXE.is_file():
        return {
            "ok": False,
            "error": "cadical_missing",
            "tested": tested,
            "true_min_sep_order": 0,
            "proved_no_sep_le": _contiguous_unsat_order(tested, n_rep),
            "sharp_at_reported": False,
            "sharpness_status": f"UPPER_BOUND_AT_{n_rep}",
            "exhaustive_n2_n3": True,
        }

    r_l = term_to_ast(l1 & MASK32)
    r_r = term_to_ast((l1 >> 32) & MASK32)
    g_l = term_to_ast(l2 & MASK32)
    g_r = term_to_ast((l2 >> 32) & MASK32)
    nv1 = eq_num_vars(l1)
    nv2 = eq_num_vars(l2)

    # Canonical S_k failing-triple patterns for L2 (100% lossless via S_k relabeling!):
    if nv2 == 1:
        fail_patterns: Tuple[Tuple[int, int, int], ...] = ((0, 0, 0),)
    elif nv2 == 2:
        fail_patterns = ((0, 0, 0), (0, 1, 0))
    else:
        fail_patterns = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))

    # 4. Run CaDiCaL on EVERY order k with 4 <= k < n_rep!
    for n in range(4, n_rep):
        clauses: List[List[int]] = []
        nxt_v = 1
        cap_exceeded = False

        def _alloc() -> int:
            nonlocal nxt_v
            v = nxt_v
            nxt_v += 1
            return v

        v_false = _alloc()
        v_true = _alloc()
        clauses.append([-v_false])
        clauses.append([v_true])
        const_vecs: List[List[int]] = [
            [v_true if c == val else v_false for c in range(n)] for val in range(n)
        ]

        # One-hot Cayley table cell[a][b][v]
        cell = [[[_alloc() for _v in range(n)] for _b in range(n)] for _a in range(n)]
        for a in range(n):
            for b in range(n):
                clauses.append(list(cell[a][b]))
                for v in range(n):
                    for w in range(v + 1, n):
                        clauses.append([-cell[a][b][v], -cell[a][b][w]])

        # 100% SOUND S_{n - nv2} orbit-prefix symmetry breaking on elements {nv2..n-1}!
        # Because canonicalizing L2's failing triple only fixes elements {0..nv2-1},
        # the subgroup S_{n - nv2} acting on {nv2..n-1} remains completely free:
        #   0*0 in {0..nv2}, 0*1 in {0..nv2+1}, 1*0 in {0..nv2+2}, 1*1 in {0..nv2+3}.
        for v in range(nv2 + 1, n):
            clauses.append([-cell[0][0][v]])
        for v in range(nv2 + 2, n):
            clauses.append([-cell[0][1][v]])
        for v in range(nv2 + 3, n):
            clauses.append([-cell[1][0][v]])
        for v in range(nv2 + 4, n):
            clauses.append([-cell[1][1][v]])

        memo: Dict[Tuple[AstNode, int, int, int], List[int]] = {}

        def _enc_term(nd: AstNode, x: int, y: int, z: int) -> List[int]:
            nonlocal cap_exceeded
            if isinstance(nd, int):
                val = x if nd == 0 else (y if nd == 1 else z)
                return const_vecs[val]
            # Fast-path: direct lookup for (var * var) -> ZERO extra Tseitin vars/clauses!
            if isinstance(nd[1], int) and isinstance(nd[2], int):
                va = x if nd[1] == 0 else (y if nd[1] == 1 else z)
                vb = x if nd[2] == 0 else (y if nd[2] == 1 else z)
                return cell[va][vb]
            key = (nd, x, y, z)
            got = memo.get(key)
            if got is not None:
                return got
            lv = _enc_term(nd[1], x, y, z)
            rv = _enc_term(nd[2], x, y, z)
            if cap_exceeded:
                return const_vecs[0]
            ov = [_alloc() for _ in range(n)]
            clauses.append(list(ov))
            for i in range(n):
                for j in range(i + 1, n):
                    clauses.append([-ov[i], -ov[j]])
            for a in range(n):
                la = lv[a]
                if la == v_false:
                    continue
                for b in range(n):
                    rb = rv[b]
                    if rb == v_false:
                        continue
                    for c in range(n):
                        cl: List[int] = []
                        if la != v_true:
                            cl.append(-la)
                        if rb != v_true:
                            cl.append(-rb)
                        cl.append(-cell[a][b][c])
                        cl.append(ov[c])
                        clauses.append(cl)
                if max_clauses > 0 and len(clauses) > max_clauses:
                    cap_exceeded = True
                    return ov
            memo[key] = ov
            return ov

        # Enforce L1 for ALL (x, y, z) in {0..n-1}^nv1
        ny1 = n if nv1 >= 2 else 1
        nz1 = n if nv1 >= 3 else 1
        for x in range(n):
            for y in range(ny1):
                for z in range(nz1):
                    el = _enc_term(r_l, x, y, z)
                    er = _enc_term(r_r, x, y, z)
                    if cap_exceeded:
                        break
                    for c in range(n):
                        if el[c] != er[c]:
                            clauses.append([-el[c], er[c]])
                            clauses.append([-er[c], el[c]])
                if cap_exceeded:
                    break
            if cap_exceeded:
                break

        if cap_exceeded:
            tested[f"n={n}"] = "CNF_CAP_SKIPPED"
            break

        # Enforce NOT(L2) on the canonical Bell-pattern failing triples!
        disagree_lits: List[int] = []
        for (fx, fy, fz) in fail_patterns:
            el = _enc_term(g_l, fx, fy, fz)
            er = _enc_term(g_r, fx, fy, fz)
            if cap_exceeded:
                break
            for c in range(n):
                if el[c] == er[c]:
                    continue
                d = _alloc()
                clauses.append([-d, el[c]])
                clauses.append([-d, -er[c]])
                disagree_lits.append(d)

        if cap_exceeded:
            tested[f"n={n}"] = "CNF_CAP_SKIPPED"
            break
        clauses.append(disagree_lits)

        with tempfile.TemporaryDirectory() as td:
            cnf_p = Path(td).joinpath("sep.cnf")
            lines = [f"p cnf {nxt_v - 1} {len(clauses)}"]
            for cl in clauses:
                lines.append(" ".join(str(lit) for lit in cl) + " 0")
            cnf_p.write_text("\n".join(lines) + "\n", encoding="utf-8")
            cmd = [str(CADICAL_EXE), "-q"]
            if conflict_limit > 0:
                cmd.extend(["-c", str(conflict_limit)])
            cmd.append(str(cnf_p))
            try:
                res = subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                tested[f"n={n}"] = "TIMEOUT"
                break
            if res.returncode == 10:
                tested[f"n={n}"] = "SAT_SEPARABLE"
                sat_vals: Dict[int, int] = {}
                for ln in res.stdout.splitlines():
                    if ln.startswith("v "):
                        for tok in ln[2:].split():
                            iv = int(tok)
                            if iv != 0:
                                sat_vals[abs(iv)] = 1 if iv > 0 else 0
                sat_tbl: Optional[List[int]] = [0] * 16
                tbl_ok = True
                for a in range(n):
                    row = 0
                    for b in range(n):
                        picked = -1
                        for v in range(n):
                            if sat_vals.get(cell[a][b][v], 0) == 1:
                                picked = v
                                break
                        if picked < 0:
                            tbl_ok = False
                            break
                        row |= (picked & 0xF) << (b << 2)
                    if not tbl_ok:
                        break
                    sat_tbl[a] = row & MASK64
                sat_ft: Optional[List[int]] = None
                if tbl_ok and sat_tbl is not None:
                    s1_chk, _ = check_magma_eq16(l1, sat_tbl, n)
                    s2_chk, ft_chk = check_magma_eq16(l2, sat_tbl, n)
                    if s1_chk and (not s2_chk):
                        sat_ft = [int(ft_chk[0]), int(ft_chk[1]), int(ft_chk[2])]
                    else:
                        sat_tbl = None
                else:
                    sat_tbl = None
                res_sat: Dict[str, Any] = {
                    "ok": True,
                    "tested": tested,
                    "true_min_sep_order": n,
                    "proved_no_sep_le": n - 1,
                    "sharp_at_reported": False,
                    "sharpness_status": f"PROMOTED_SHARP_AT_{n}",
                    "exhaustive_n2_n3": True,
                }
                if sat_tbl is not None and sat_ft is not None:
                    res_sat["sat_model_tbl"] = sat_tbl
                    res_sat["sat_fail_triple"] = sat_ft
                with _ORDER23_ORACLE._lock:
                    _ORDER23_ORACLE._probe_cache[ckey] = res_sat
                return dict(res_sat)
            if res.returncode == 20:
                tested[f"n={n}"] = "UNSAT_NO_COUNTERMODEL"
            else:
                tested[f"n={n}"] = f"RC_{res.returncode}"
                break

    all_unsat = (n_rep >= 4) and all(tested.get(f"n={k}") == "UNSAT_NO_COUNTERMODEL" for k in range(2, n_rep))
    proved_le = _contiguous_unsat_order(tested, n_rep)
    out_res: Dict[str, Any] = {
        "ok": True,
        "tested": tested,
        "true_min_sep_order": n_rep if all_unsat else 0,
        "proved_no_sep_le": proved_le,
        "sharp_at_reported": bool(all_unsat),
        "sharpness_status": f"PROVED_SHARP_AT_{n_rep}" if all_unsat else f"UPPER_BOUND_AT_{n_rep}",
        "exhaustive_n2_n3": True,
    }
    if all_unsat:
        with _ORDER23_ORACLE._lock:
            _ORDER23_ORACLE._probe_cache[ckey] = out_res
    return dict(out_res)


def assemble_eqsep_r5_checker() -> Tuple[int, ...]:
    """Assemble O(1)-code `SilVM-0` arbitrary `4 <= n <= 16` separating magma verifier (`EQSEPR5`).

    Input slice `inp` (23 u64 words):
      inp[0]      = MAGIC_EQSEP_R5
      inp[1]      = n (4 <= n <= 16)
      inp[2]      = L1_u64 (lhs1 | (rhs1 << 32))
      inp[3]      = L2_u64 (lhs2 | (rhs2 << 32))
      inp[4..6]   = fx, fy, fz (each < n)
      inp[7..22]  = tbl16[0..15] (each 16 x 4-bit row!)
    Mem slice `mem` (32 u64 words):
      mem[0..15]  = tbl16[0..15]
      mem[16]     = n
      mem[17]     = lhs (current law)
      mem[18]     = rhs (current law)
      mem[19]     = x, mem[20] = y, mem[21] = z
      mem[22]     = term_arg, mem[23] = ret_phase (0=lhs1, 1=rhs1, 2=lhs2, 3=rhs2)
      mem[24]     = ny1 (n if var 1 appears in L1 tokens else 1; computed zero-trust!)
      mem[25]     = nz1 (n if var 2 appears in L1 tokens else 1; computed zero-trust!)
    """
    a = S.SilVMAssembler()
    r0, r1, r2, r3, r4, r5, r6, r7 = 0, 1, 2, 3, 4, 5, 6, 7
    r8, r9, r10, r11, r12, r13, r14, r15 = 8, 9, 10, 11, 12, 13, 14, 15

    M_N = 16
    M_LHS = 17
    M_RHS = 18
    M_X = 19
    M_Y = 20
    M_Z = 21
    M_TERM = 22
    M_PHASE = 23
    M_NY1 = 24
    M_NZ1 = 25

    a.movi(r14, 0)
    a.movi(r15, 1)

    # Check len_in == 23 & magic == MAGIC_EQSEP_R5
    a.len_in(r1)
    a.movi(r2, 23)
    a.eq(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    a.load_in(r1, r14)
    _emit_mov64(a, r2, MAGIC_EQSEP_R5, r3)
    a.eq(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    # n = inp[1] in 4..16
    a.load_in(r1, r15)
    a.movi(r2, 4); a.lt(r3, r1, r2); a.br_if(r3, "reject")
    a.movi(r2, 17); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_N); a.store_mem(r2, r1)

    # Load tbl16[0..15] into mem[0..15] & verify ALL entries < n for 0 <= a, b < n
    a.movi(r4, 0)  # a = 0
    a.label("load_tbl_loop")
    a.movi(r2, 16); a.lt(r3, r4, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "load_tbl_done")
    a.movi(r5, 7); a.add_carry(r5, r6, r5, r4, r14)
    a.load_in(r5, r5)
    a.store_mem(r4, r5)

    a.lt(r3, r4, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "load_tbl_next")
    a.movi(r6, 0)  # b = 0
    a.label("chk_row_loop")
    a.lt(r3, r6, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "load_tbl_next")
    a.movi(r7, 2); a.shl(r7, r6, r7)
    a.shr(r8, r5, r7)
    a.movi(r9, 15); a.bit_and(r8, r8, r9)
    a.lt(r3, r8, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.add_carry(r6, r7, r6, r15, r14)
    a.br_if(r15, "chk_row_loop")

    a.label("load_tbl_next")
    a.add_carry(r4, r7, r4, r15, r14)
    a.br_if(r15, "load_tbl_loop")
    a.label("load_tbl_done")

    # Store lhs1, rhs1 into mem[M_LHS], mem[M_RHS]
    a.movi(r2, 2); a.load_in(r3, r2)
    a.movi(r4, MASK32); a.bit_and(r5, r3, r4)
    a.movi(r6, 32); a.shr(r6, r3, r6)
    a.movi(r2, M_LHS); a.store_mem(r2, r5)
    a.movi(r2, M_RHS); a.store_mem(r2, r6)

    # Zero-trust scan of lhs1 & rhs1 tokens to determine ny1, nz1 (NEVER trust header vm bits!)
    a.movi(r9, 0)   # has_y = 0
    a.movi(r10, 0)  # has_z = 0
    a.movi(r11, 0)  # side = 0 (lhs1), 1 (rhs1)
    a.label("scan_side")
    a.movi(r2, 2); a.lt(r3, r11, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "scan_done")
    a.movi(r2, M_LHS); a.add_carry(r2, r3, r2, r11, r14); a.load_mem(r3, r2)  # term
    a.movi(r2, 22); a.shr(r4, r3, r2); a.movi(r2, 15); a.bit_and(r4, r4, r2)  # length
    # Validate 1 <= length <= 11
    a.eq(r2, r4, r14); a.br_if(r2, "reject")
    a.movi(r2, 12); a.lt(r2, r4, r2); a.bit_xor(r2, r2, r15); a.br_if(r2, "reject")
    a.movi(r6, 0)
    a.label("scan_tok")
    a.lt(r2, r6, r4); a.bit_xor(r2, r2, r15); a.br_if(r2, "scan_side_nx")
    a.shl(r7, r6, r15); a.shr(r8, r3, r7); a.movi(r7, 3); a.bit_and(r8, r8, r7)
    a.eq(r7, r8, r15); a.bit_or(r9, r9, r7)
    a.movi(r2, 2); a.eq(r7, r8, r2); a.bit_or(r10, r10, r7)
    a.add_carry(r6, r7, r6, r15, r14); a.br_if(r15, "scan_tok")
    a.label("scan_side_nx")
    a.add_carry(r11, r7, r11, r15, r14); a.br_if(r15, "scan_side")

    a.label("scan_done")
    a.movi(r2, M_N); a.load_mem(r1, r2)
    a.cmov(r9, r9, r1, r15)    # ny1 = n if has_y else 1
    a.cmov(r10, r10, r1, r15)  # nz1 = n if has_z else 1
    a.movi(r2, M_NY1); a.store_mem(r2, r9)
    a.movi(r2, M_NZ1); a.store_mem(r2, r10)

    # Exhaustive loop over x in 0..n-1, y in 0..ny1-1, z in 0..nz1-1 checking L1
    a.movi(r2, M_X); a.store_mem(r2, r14)
    a.movi(r2, M_Y); a.store_mem(r2, r14)
    a.movi(r2, M_Z); a.store_mem(r2, r14)

    a.label("l1_loop")
    a.movi(r2, M_LHS); a.load_mem(r3, r2)
    a.movi(r2, M_TERM); a.store_mem(r2, r3)
    a.movi(r2, M_PHASE); a.store_mem(r2, r14)
    a.br_if(r15, "eval_term")

    a.label("ret_phase0")
    a.add_carry(r13, r2, r0, r14, r14)
    a.movi(r2, M_RHS); a.load_mem(r3, r2)
    a.movi(r2, M_TERM); a.store_mem(r2, r3)
    a.movi(r2, M_PHASE); a.store_mem(r2, r15)
    a.br_if(r15, "eval_term")

    a.label("ret_phase1")
    a.eq(r3, r13, r0); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    # Increment (x, y, z) over [0..n) x [0..ny1) x [0..nz1)
    a.movi(r2, M_NZ1); a.load_mem(r1, r2)
    a.movi(r2, M_Z); a.load_mem(r4, r2)
    a.add_carry(r4, r5, r4, r15, r14)
    a.lt(r3, r4, r1); a.cmov(r6, r3, r4, r14); a.store_mem(r2, r6)
    a.br_if(r3, "l1_loop")

    a.movi(r2, M_NY1); a.load_mem(r1, r2)
    a.movi(r2, M_Y); a.load_mem(r4, r2)
    a.add_carry(r4, r5, r4, r15, r14)
    a.lt(r3, r4, r1); a.cmov(r6, r3, r4, r14); a.store_mem(r2, r6)
    a.br_if(r3, "l1_loop")

    a.movi(r2, M_N); a.load_mem(r1, r2)
    a.movi(r2, M_X); a.load_mem(r4, r2)
    a.add_carry(r4, r5, r4, r15, r14)
    a.lt(r3, r4, r1); a.cmov(r6, r3, r4, r14); a.store_mem(r2, r6)
    a.br_if(r3, "l1_loop")

    # L1 holds on ALL n^3 triples! Now check L2 fails at (fx, fy, fz) = inp[4, 5, 6]
    a.movi(r2, M_N); a.load_mem(r1, r2)
    a.movi(r2, 4); a.load_in(r4, r2); a.lt(r3, r4, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_X); a.store_mem(r2, r4)
    a.movi(r2, 5); a.load_in(r4, r2); a.lt(r3, r4, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_Y); a.store_mem(r2, r4)
    a.movi(r2, 6); a.load_in(r4, r2); a.lt(r3, r4, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_Z); a.store_mem(r2, r4)

    a.movi(r2, 3); a.load_in(r3, r2)
    a.movi(r4, MASK32); a.bit_and(r5, r3, r4)
    a.movi(r6, 32); a.shr(r6, r3, r6)
    a.movi(r2, M_LHS); a.store_mem(r2, r5)
    a.movi(r2, M_RHS); a.store_mem(r2, r6)

    a.movi(r2, M_TERM); a.store_mem(r2, r5)
    a.movi(r2, M_PHASE); a.movi(r4, 2); a.store_mem(r2, r4)
    a.br_if(r15, "eval_term")

    a.label("ret_phase2")
    a.add_carry(r13, r2, r0, r14, r14)
    a.movi(r2, M_RHS); a.load_mem(r3, r2)
    a.movi(r2, M_TERM); a.store_mem(r2, r3)
    a.movi(r2, M_PHASE); a.movi(r4, 3); a.store_mem(r2, r4)
    a.br_if(r15, "eval_term")

    a.label("ret_phase3")
    a.eq(r3, r13, r0)
    a.br_if(r3, "reject")  # MUST disagree!
    a.movi(r0, 1)
    a.halt()

    # Shared 4-bit-nibble RPN term evaluator with strict stack-depth validation:
    # mem[M_TERM]=term, mem[M_X..M_Z]=(x,y,z) -> r0 in 0..n-1
    a.label("eval_term")
    a.movi(r2, M_TERM); a.load_mem(r3, r2)
    a.movi(r2, 22); a.shr(r4, r3, r2)
    a.movi(r2, 15); a.bit_and(r4, r4, r2)  # length
    a.eq(r2, r4, r14); a.br_if(r2, "reject")
    a.movi(r2, 12); a.lt(r2, r4, r2); a.bit_xor(r2, r2, r15); a.br_if(r2, "reject")
    a.movi(r1, 0)   # stk_depth = 0
    a.movi(r5, 0)   # stk = 0 (4 bits per element; max depth <= 11 -> <= 44 bits!)
    a.movi(r6, 0)   # i = 0
    a.label("ev_loop")
    a.lt(r7, r6, r4); a.bit_xor(r7, r7, r15); a.br_if(r7, "ev_done")
    a.shl(r7, r6, r15)  # 2*i
    a.shr(r8, r3, r7)
    a.movi(r7, 3); a.bit_and(r8, r8, r7)
    a.eq(r7, r8, r7); a.br_if(r7, "ev_op")
    # Variable tok in {0, 1, 2} -> mem[M_X + tok]
    a.movi(r7, M_X); a.add_carry(r7, r9, r7, r8, r14); a.load_mem(r8, r7)
    a.movi(r7, 4); a.shl(r5, r5, r7); a.bit_or(r5, r5, r8)
    a.add_carry(r1, r7, r1, r15, r14)  # stk_depth += 1
    a.br_if(r15, "ev_next")

    a.label("ev_op")
    a.movi(r7, 2); a.lt(r7, r1, r7); a.br_if(r7, "reject")  # stack underflow!
    a.sub_borrow(r1, r7, r1, r15, r14)                      # stk_depth -= 1
    a.movi(r7, 15)
    a.bit_and(r8, r5, r7)    # b = stk & 15
    a.movi(r9, 4)
    a.shr(r10, r5, r9)
    a.bit_and(r9, r10, r7)   # a = (stk >> 4) & 15
    a.load_mem(r11, r9)      # row = tbl16[a]
    a.movi(r12, 2); a.shl(r12, r8, r12)  # b * 4
    a.shr(r11, r11, r12)
    a.bit_and(r11, r11, r7)  # c = (row >> (b*4)) & 15
    # stk = ((stk >> 8) << 4) | c
    a.movi(r12, 8); a.shr(r5, r5, r12)
    a.movi(r12, 4); a.shl(r5, r5, r12)
    a.bit_or(r5, r5, r11)

    a.label("ev_next")
    a.add_carry(r6, r7, r6, r15, r14)
    a.br_if(r15, "ev_loop")

    a.label("ev_done")
    a.eq(r7, r1, r15); a.bit_xor(r7, r7, r15); a.br_if(r7, "reject")  # final stack depth MUST == 1!
    a.movi(r7, 15); a.bit_and(r0, r5, r7)
    a.movi(r2, M_PHASE); a.load_mem(r3, r2)
    a.eq(r4, r3, r14); a.br_if(r4, "ret_phase0")
    a.eq(r4, r3, r15); a.br_if(r4, "ret_phase1")
    a.movi(r5, 2); a.eq(r4, r3, r5); a.br_if(r4, "ret_phase2")
    a.br_if(r15, "ret_phase3")

    a.label("reject")
    a.movi(r0, 0)
    a.halt()
    return a.assemble()


_EQSEP_R5_PROG_CACHE: Optional[Tuple[int, ...]] = None


def certify_eq_sep_slab(
    slab_path: Path,
    n_sep: int,
    l1_u64: int,
    l2_u64: int,
    fail_triple: Tuple[int, int, int],
    tbl16: Sequence[int],
    thm_name: str,
) -> Dict[str, Any]:
    """Compile zero-axiom `SilVM-0` arbitrary `4 <= n <= 16` separating magma `.slab` (`EQSEPR5`)."""
    global _EQSEP_R5_PROG_CACHE
    t0 = time.perf_counter_ns()
    if _EQSEP_R5_PROG_CACHE is None:
        _EQSEP_R5_PROG_CACHE = assemble_eqsep_r5_checker()
    prog_w = _EQSEP_R5_PROG_CACHE
    n_val = int(n_sep)
    if not (4 <= n_val <= 16):
        raise ValueError(f"EQSEPR5 requires 4 <= n <= 16, got {n_val}")
    tbl_list = [int(tbl16[i]) & MASK64 if i < len(tbl16) else 0 for i in range(16)]
    inp_w = [
        MAGIC_EQSEP_R5,
        n_val,
        int(l1_u64) & MASK64,
        int(l2_u64) & MASK64,
        int(fail_triple[0]),
        int(fail_triple[1]),
        int(fail_triple[2]),
    ] + tbl_list

    nv1 = eq_num_vars(l1_u64)
    triples_n = n_val if nv1 == 1 else (n_val * n_val if nv1 == 2 else n_val * n_val * n_val)
    gas = 65536 + triples_n * 750
    if gas > S.MAX_SLAB_VM_STEPS:
        gas = S.MAX_SLAB_VM_STEPS
    slab_path.parent.mkdir(parents=True, exist_ok=True)
    # Negative canary: replace L2 with L1 (must reject!)
    bad_inp = list(inp_w)
    bad_inp[3] = bad_inp[2]
    _check_silvm_canary_rejected_c99(prog_w, bad_inp, 32, gas, slab_path.parent, "eqsepr5")

    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(32)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx_with_tamper(slab_path, built.zone_a_len)
    return {
        "kind": "EQ_SHARP_SEP_R5_MOD_A_SLAB",
        "thm_name": thm_name,
        "n_sep": n_val,
        "slab_name": slab_path.name,
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": verify_v3.blake3_hash(built.slab_bytes).hex(),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "vm_steps": ccx["vm_steps"],
        "r_n": ccx["r_n"],
        "ccx_a": ccx["ccx_a"],
        "ccx_b": ccx["ccx_b"],
        "parity_ok": ccx["parity_ok"],
        "tamper_rejected": ccx["tamper_rejected"],
        "siv3_pp_text": run_siv3_pp_text(slab_path),
        "wall_ns": time.perf_counter_ns() - t0,
    }


# ---------------------------------------------------------------------------
# 2. Sub-Track 2: `SilVM-0` Exact 7-Var Circuit (`s <= 18`!) + 7-Stage ANF +
#    128-Point Signed Integer FWHT + Wiener-Khinchin AC (`BOOL7PR3`)
# ---------------------------------------------------------------------------

def assemble_bool7_pareto_checker() -> Tuple[int, ...]:
    """Assemble O(1)-code `SilVM-0` exact 7-variable (`s <= 18` gates!) Boolean circuit,
    7-stage Mobius ANF, 128-point signed integer FWHT, and Wiener-Khinchin AC verifier (`BOOL7PR3`).

    Input slice `inp` (`11 + s_live` u64 words):
      inp[0]  = MAGIC_BOOL7_R3
      inp[1]  = s_live (1..18)
      inp[2]  = mc_live
      inp[3]  = deg (0..7)
      inp[4]  = W_max
      inp[5]  = AC_max
      inp[6]  = wt (0..128)
      inp[7]  = expected_tt_lo
      inp[8]  = expected_tt_hi
      inp[9]  = expected_anf_lo
      inp[10] = expected_anf_hi
      inp[11 .. 11 + s_live - 1] = packed uint16 gates
    Mem slice `mem` (224 u64 words):
      mem[0..127]   = FWHT signed 64-bit array (two's complement, 128 points)
      mem[128..152] = wire_lo[0..24] (7 inputs + up to 18 gates)
      mem[160..184] = wire_hi[0..24] (7 inputs + up to 18 gates)
      mem[192..202] = control / saved words
    """
    a = S.SilVMAssembler()
    r0, r1, r2, r3, r4, r5, r6, r7 = 0, 1, 2, 3, 4, 5, 6, 7
    r8, r9, r10, r11, r12, r13, r14, r15 = 8, 9, 10, 11, 12, 13, 14, 15

    WIRE_LO_BASE = 128
    WIRE_HI_BASE = 160
    M_TT_LO = 192
    M_TT_HI = 193
    M_ANF_LO = 194
    M_ANF_HI = 195
    M_PHASE = 196
    M_SLIVE = 197
    M_MC = 198
    M_G = 199
    M_U = 200
    M_V = 201
    M_OP = 202

    a.movi(r14, 0)
    a.movi(r15, 1)
    _emit_mov64(a, r13, MASK64, r3)

    # Check magic
    a.load_in(r1, r14)
    _emit_mov64(a, r2, MAGIC_BOOL7_R3, r3)
    a.eq(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    # Load s_live in 1..18 & check len_in == 11 + s_live
    a.load_in(r1, r15)
    a.eq(r3, r1, r14); a.br_if(r3, "reject")
    a.movi(r2, MAX_BOOL7_GATES + 1); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, 11); a.add_carry(r2, r3, r2, r1, r14)
    a.len_in(r3); a.eq(r3, r2, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_SLIVE); a.store_mem(r2, r1)

    tt_lo_consts = (
        0xAAAAAAAAAAAAAAAA,
        0xCCCCCCCCCCCCCCCC,
        0xF0F0F0F0F0F0F0F0,
        0xFF00FF00FF00FF00,
        0xFFFF0000FFFF0000,
        0xFFFFFFFF00000000,
        0x0000000000000000,
    )
    tt_hi_consts = (
        0xAAAAAAAAAAAAAAAA,
        0xCCCCCCCCCCCCCCCC,
        0xF0F0F0F0F0F0F0F0,
        0xFF00FF00FF00FF00,
        0xFFFF0000FFFF0000,
        0xFFFFFFFF00000000,
        0xFFFFFFFFFFFFFFFF,
    )
    for idx in range(7):
        _emit_mov64(a, r2, tt_lo_consts[idx], r3)
        a.movi(r4, WIRE_LO_BASE + idx); a.store_mem(r4, r2)
        _emit_mov64(a, r2, tt_hi_consts[idx], r3)
        a.movi(r4, WIRE_HI_BASE + idx); a.store_mem(r4, r2)

    a.movi(r2, M_MC); a.store_mem(r2, r14)
    a.movi(r2, M_G); a.store_mem(r2, r14)

    a.label("b7_g_loop")
    a.movi(r2, M_G); a.load_mem(r4, r2)
    a.movi(r2, M_SLIVE); a.load_mem(r1, r2)
    a.lt(r3, r4, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_g_done")

    a.movi(r5, 11); a.add_carry(r5, r6, r5, r4, r14)
    a.load_in(r5, r5)  # pk
    a.movi(r6, 13); a.shr(r6, r5, r6)  # op in 0..4
    a.movi(r7, 5); a.lt(r3, r6, r7); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r7, 5); a.shr(r7, r5, r7); a.movi(r8, 31); a.bit_and(r7, r7, r8)  # u
    a.bit_and(r8, r5, r8)  # v
    a.movi(r9, 7); a.add_carry(r9, r10, r9, r4, r14)  # nw = 7 + g
    a.lt(r3, r7, r9); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.lt(r3, r8, r9); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_OP); a.store_mem(r2, r6)
    a.movi(r2, M_U); a.store_mem(r2, r7)
    a.movi(r2, M_V); a.store_mem(r2, r8)

    # Low 64 bits
    a.movi(r10, WIRE_LO_BASE)
    a.add_carry(r7, r11, r7, r10, r14); a.load_mem(r7, r7)
    a.add_carry(r8, r11, r8, r10, r14); a.load_mem(r8, r8)
    a.bit_and(r10, r7, r8)
    a.bit_xor(r11, r7, r8)
    a.eq(r3, r6, r15); a.cmov(r10, r3, r11, r10)
    a.bit_or(r11, r7, r8)
    a.movi(r2, 2); a.eq(r3, r6, r2); a.cmov(r10, r3, r11, r10)
    a.bit_and(r11, r7, r8); a.bit_xor(r11, r11, r13)
    a.movi(r2, 3); a.eq(r3, r6, r2); a.cmov(r10, r3, r11, r10)
    a.bit_xor(r11, r7, r8); a.bit_xor(r11, r11, r13)
    a.movi(r2, 4); a.eq(r3, r6, r2); a.cmov(r10, r3, r11, r10)
    a.movi(r2, WIRE_LO_BASE + 7); a.add_carry(r2, r3, r2, r4, r14); a.store_mem(r2, r10)

    # High 64 bits
    a.movi(r2, M_U); a.load_mem(r7, r2)
    a.movi(r2, M_V); a.load_mem(r8, r2)
    a.movi(r10, WIRE_HI_BASE)
    a.add_carry(r7, r11, r7, r10, r14); a.load_mem(r7, r7)
    a.add_carry(r8, r11, r8, r10, r14); a.load_mem(r8, r8)
    a.bit_and(r10, r7, r8)
    a.bit_xor(r11, r7, r8)
    a.eq(r3, r6, r15); a.cmov(r10, r3, r11, r10)
    a.bit_or(r11, r7, r8)
    a.movi(r2, 2); a.eq(r3, r6, r2); a.cmov(r10, r3, r11, r10)
    a.bit_and(r11, r7, r8); a.bit_xor(r11, r11, r13)
    a.movi(r2, 3); a.eq(r3, r6, r2); a.cmov(r10, r3, r11, r10)
    a.bit_xor(r11, r7, r8); a.bit_xor(r11, r11, r13)
    a.movi(r2, 4); a.eq(r3, r6, r2); a.cmov(r10, r3, r11, r10)
    a.movi(r2, WIRE_HI_BASE + 7); a.add_carry(r2, r3, r2, r4, r14); a.store_mem(r2, r10)

    # mc += (op == 0 || op == 2 || op == 3)
    a.eq(r3, r6, r14)
    a.movi(r2, 2); a.eq(r7, r6, r2); a.bit_or(r3, r3, r7)
    a.movi(r2, 3); a.eq(r7, r6, r2); a.bit_or(r3, r3, r7)
    a.movi(r2, M_MC); a.load_mem(r12, r2)
    a.add_carry(r12, r7, r12, r3, r14)
    a.store_mem(r2, r12)

    a.add_carry(r4, r3, r4, r15, r14)
    a.movi(r2, M_G); a.store_mem(r2, r4)
    a.br_if(r15, "b7_g_loop")

    a.label("b7_g_done")
    a.movi(r2, M_MC); a.load_mem(r12, r2)
    a.movi(r2, 2); a.load_in(r3, r2); a.eq(r3, r12, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    a.movi(r2, M_SLIVE); a.load_mem(r1, r2)
    a.movi(r2, WIRE_LO_BASE + 6); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r10, r2)
    a.movi(r2, 7); a.load_in(r3, r2); a.eq(r3, r10, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_TT_LO); a.store_mem(r2, r10)

    a.movi(r2, WIRE_HI_BASE + 6); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r11, r2)
    a.movi(r2, 8); a.load_in(r3, r2); a.eq(r3, r11, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_TT_HI); a.store_mem(r2, r11)

    mob_stages = (
        (1, 0xAAAAAAAAAAAAAAAA),
        (2, 0xCCCCCCCCCCCCCCCC),
        (4, 0xF0F0F0F0F0F0F0F0),
        (8, 0xFF00FF00FF00FF00),
        (16, 0xFFFF0000FFFF0000),
        (32, 0xFFFFFFFF00000000),
    )
    a.add_carry(r5, r2, r10, r14, r14)
    for sh, mk in mob_stages:
        a.movi(r6, sh); a.shl(r7, r5, r6)
        _emit_mov64(a, r8, mk, r9)
        a.bit_and(r7, r7, r8)
        a.bit_xor(r5, r5, r7)
    a.movi(r2, 9); a.load_in(r3, r2); a.eq(r3, r5, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_ANF_LO); a.store_mem(r2, r5)

    a.add_carry(r5, r2, r11, r14, r14)
    for sh, mk in mob_stages:
        a.movi(r6, sh); a.shl(r7, r5, r6)
        _emit_mov64(a, r8, mk, r9)
        a.bit_and(r7, r7, r8)
        a.bit_xor(r5, r5, r7)
    a.movi(r2, M_ANF_LO); a.load_mem(r6, r2)
    a.bit_xor(r5, r5, r6)
    a.movi(r2, 10); a.load_in(r3, r2); a.eq(r3, r5, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_ANF_HI); a.store_mem(r2, r5)

    a.movi(r6, 0)
    a.movi(r7, 0)
    a.movi(r8, 0)
    a.label("b7_m_loop")
    a.movi(r2, 64); a.lt(r3, r6, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_m_done")

    a.movi(r2, M_TT_LO); a.load_mem(r10, r2)
    a.shr(r9, r10, r6); a.bit_and(r9, r9, r15)
    a.add_carry(r8, r2, r8, r9, r14)
    a.cmov(r11, r9, r13, r15)
    a.store_mem(r6, r11)

    a.movi(r2, M_TT_HI); a.load_mem(r10, r2)
    a.shr(r9, r10, r6); a.bit_and(r9, r9, r15)
    a.add_carry(r8, r2, r8, r9, r14)
    a.cmov(r11, r9, r13, r15)
    a.movi(r2, 64); a.add_carry(r2, r3, r6, r2, r14); a.store_mem(r2, r11)

    a.movi(r11, 0)
    for bit_k in range(6):
        a.movi(r2, bit_k); a.shr(r3, r6, r2); a.bit_and(r3, r3, r15)
        a.add_carry(r11, r2, r11, r3, r14)

    a.movi(r2, M_ANF_LO); a.load_mem(r10, r2)
    a.shr(r9, r10, r6); a.bit_and(r9, r9, r15)
    a.eq(r3, r9, r14); a.br_if(r3, "b7_chk_hi_deg")
    a.lt(r3, r7, r11); a.cmov(r7, r3, r11, r7)

    a.label("b7_chk_hi_deg")
    a.movi(r2, M_ANF_HI); a.load_mem(r10, r2)
    a.shr(r9, r10, r6); a.bit_and(r9, r9, r15)
    a.eq(r3, r9, r14); a.br_if(r3, "b7_m_next")
    a.add_carry(r12, r2, r11, r15, r14)
    a.lt(r3, r7, r12); a.cmov(r7, r3, r12, r7)

    a.label("b7_m_next")
    a.add_carry(r6, r2, r6, r15, r14)
    a.br_if(r15, "b7_m_loop")

    a.label("b7_m_done")
    a.movi(r2, 3); a.load_in(r3, r2); a.eq(r3, r7, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, 6); a.load_in(r3, r2); a.eq(r3, r8, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    a.movi(r2, M_PHASE); a.store_mem(r2, r14)
    a.label("b7_fwht_entry")
    a.movi(r4, 1)
    a.label("b7_fw_step")
    a.movi(r2, 128); a.lt(r3, r4, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_fw_done")
    a.movi(r5, 0)
    a.label("b7_fw_base")
    a.movi(r2, 128); a.lt(r3, r5, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_fw_base_done")
    a.movi(r6, 0)
    a.label("b7_fw_j")
    a.lt(r3, r6, r4); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_fw_j_done")
    a.add_carry(r7, r2, r5, r6, r14)
    a.add_carry(r8, r2, r7, r4, r14)
    a.load_mem(r9, r7)
    a.load_mem(r10, r8)
    a.add_carry(r11, r2, r9, r10, r14)
    a.sub_borrow(r12, r2, r9, r10, r14)
    a.store_mem(r7, r11)
    a.store_mem(r8, r12)
    a.add_carry(r6, r2, r6, r15, r14)
    a.br_if(r15, "b7_fw_j")
    a.label("b7_fw_j_done")
    a.shl(r2, r4, r15)
    a.add_carry(r5, r3, r5, r2, r14)
    a.br_if(r15, "b7_fw_base")
    a.label("b7_fw_base_done")
    a.shl(r4, r4, r15)
    a.br_if(r15, "b7_fw_step")

    a.label("b7_fw_done")
    a.movi(r2, M_PHASE); a.load_mem(r3, r2)
    a.br_if(r3, "b7_chk_ac")

    a.movi(r4, 0)
    a.movi(r5, 0)
    a.movi(r6, 63)
    a.label("b7_wmax_loop")
    a.movi(r2, 128); a.lt(r3, r4, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_wmax_done")
    a.load_mem(r7, r4)
    a.shr(r8, r7, r6)
    a.sub_borrow(r9, r2, r14, r7, r14)
    a.cmov(r10, r8, r9, r7)
    a.lt(r3, r5, r10)
    a.cmov(r5, r3, r10, r5)
    a.mul_wide(r11, r12, r10, r10)
    a.store_mem(r4, r11)
    a.add_carry(r4, r2, r4, r15, r14)
    a.br_if(r15, "b7_wmax_loop")

    a.label("b7_wmax_done")
    a.movi(r2, 4); a.load_in(r3, r2); a.eq(r3, r5, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_PHASE); a.store_mem(r2, r15)
    a.br_if(r15, "b7_fwht_entry")

    a.label("b7_chk_ac")
    a.movi(r4, 1)
    a.movi(r5, 0)
    a.movi(r6, 63)
    a.label("b7_ac_loop")
    a.movi(r2, 128); a.lt(r3, r4, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "b7_ac_done")
    a.load_mem(r7, r4)
    a.shr(r8, r7, r6)
    a.sub_borrow(r9, r2, r14, r7, r14)
    a.cmov(r10, r8, r9, r7)
    a.movi(r2, 7); a.shr(r10, r10, r2)
    a.lt(r3, r5, r10)
    a.cmov(r5, r3, r10, r5)
    a.add_carry(r4, r2, r4, r15, r14)
    a.br_if(r15, "b7_ac_loop")

    a.label("b7_ac_done")
    a.movi(r2, 5); a.load_in(r3, r2); a.eq(r3, r5, r3); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r0, 1)
    a.halt()

    a.label("reject")
    a.movi(r0, 0)
    a.halt()
    return a.assemble()


_BOOL7_PROG_CACHE: Optional[Tuple[int, ...]] = None


def certify_bool7_pareto_slab(
    slab_path: Path,
    info: Dict[str, Any],
    thm_name: str,
) -> Dict[str, Any]:
    global _BOOL7_PROG_CACHE
    t0 = time.perf_counter_ns()
    if _BOOL7_PROG_CACHE is None:
        _BOOL7_PROG_CACHE = assemble_bool7_pareto_checker()
    prog_w = _BOOL7_PROG_CACHE
    gates = [int(g) & MASK16 for g in info["gates"]]
    inp_w = [
        MAGIC_BOOL7_R3,
        int(info["s_live"]),
        int(info["mc_live"]),
        int(info["deg"]),
        int(info["w_max"]),
        int(info["ac_max"]),
        int(info["wt"]),
        int(info["tt_lo"]) & MASK64,
        int(info["tt_hi"]) & MASK64,
        int(info["anf_lo"]) & MASK64,
        int(info["anf_hi"]) & MASK64,
    ] + gates

    gas = 108000
    slab_path.parent.mkdir(parents=True, exist_ok=True)
    bad_inp = list(inp_w)
    bad_inp[4] = bad_inp[4] ^ 2
    _check_silvm_canary_rejected_c99(prog_w, bad_inp, 224, gas, slab_path.parent, "bool7")

    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(224)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx_with_tamper(slab_path, built.zone_a_len)
    return {
        "kind": "BOOL7_PARETO_MOD_A_SLAB",
        "thm_name": thm_name,
        "n_vars": 7,
        "s_live": int(info["s_live"]),
        "mc_live": int(info["mc_live"]),
        "deg": int(info["deg"]),
        "nl": int(info["nl"]),
        "ac_max": int(info["ac_max"]),
        "bal": int(info["bal"]),
        "slab_name": slab_path.name,
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": verify_v3.blake3_hash(built.slab_bytes).hex(),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "vm_steps": ccx["vm_steps"],
        "r_n": ccx["r_n"],
        "ccx_a": ccx["ccx_a"],
        "ccx_b": ccx["ccx_b"],
        "parity_ok": ccx["parity_ok"],
        "tamper_rejected": ccx["tamper_rejected"],
        "siv3_pp_text": run_siv3_pp_text(slab_path),
        "wall_ns": time.perf_counter_ns() - t0,
    }


# ---------------------------------------------------------------------------
# 3. Sub-Track 3: Deterministic Tseitin Bit-Blaster + CaDiCaL LRAT +
#    ZERO-TRUST `SilVM-0` End-to-End Tseitin-CNF + LRAT RUP Checker (`BVLRATR5`)
# ---------------------------------------------------------------------------

def bitblast_bv_target_miter_exact(
    insts: Sequence[int],
    tgt_id: int,
) -> Tuple[int, List[List[int]]]:
    """Deterministic Tseitin CNF for `E_cand(x) != SPEC[tgt_id](x)` at exact Round-5 `(W, in_width)`.

    EXACT bit-for-bit variable & clause ordering mirrored inside `assemble_bvlrat_r5_checker()` (`SilVM-0`)!
    Variable layout (1-variable `x` across all 4 Round-5 targets):
      1 .. W   : x[0..W-1]
      W + 1    : c0 (fixed FALSE via cid 1: [-c0])
      W + 2    : c1 (fixed TRUE  via cid 2: [+c1])
      W + 3 .. : allocated deterministically in exact instruction, spec & miter order!
    If `in_width < W`: emits unit clauses `[-(1 + i)]` for `i = in_width .. W - 1`!
    Input wires 0..6: `{x, 0, 1, 0x55, 0x33, 0x0F, 0x01010101}`.
    """
    sp = BV_TARGET_SPECS[int(tgt_id)]
    width = int(sp["width"])
    in_width = int(sp["in_width"])

    clauses: List[List[int]] = []
    c0 = width + 1
    c1 = width + 2
    nxt_v = width + 3
    clauses.append([-c0])  # cid 1
    clauses.append([c1])   # cid 2

    if in_width < width:
        for i in range(in_width, width):
            clauses.append([-(1 + i)])

    def _alloc() -> int:
        nonlocal nxt_v
        v = nxt_v
        nxt_v += 1
        return v

    def _not_gate(a: int) -> int:
        o = _alloc()
        clauses.append([o, a])
        clauses.append([-o, -a])
        return o

    def _and_gate(a: int, b: int) -> int:
        o = _alloc()
        clauses.append([-o, a])
        clauses.append([-o, b])
        clauses.append([o, -a, -b])
        return o

    def _or_gate(a: int, b: int) -> int:
        o = _alloc()
        clauses.append([o, -a])
        clauses.append([o, -b])
        clauses.append([-o, a, b])
        return o

    def _xor_gate(a: int, b: int) -> int:
        o = _alloc()
        clauses.append([-o, -a, -b])
        clauses.append([-o, a, b])
        clauses.append([o, -a, b])
        clauses.append([o, a, -b])
        return o

    def _add_vec(va: Sequence[int], vb: Sequence[int], cin: int) -> List[int]:
        out: List[int] = []
        c = cin
        for i in range(width):
            t = _xor_gate(va[i], vb[i])
            s = _xor_gate(t, c)
            out.append(s)
            if i + 1 < width:
                g = _and_gate(va[i], vb[i])
                p = _and_gate(t, c)
                c = _or_gate(g, p)
        return out

    def _sub_vec(va: Sequence[int], vb: Sequence[int]) -> List[int]:
        nb = [_not_gate(vb[i]) for i in range(width)]
        return _add_vec(va, nb, c1)

    vx = [1 + i for i in range(width)]
    wires: List[List[int]] = [vx]
    for cv in BV_CONST_WIRE_VALS:
        wires.append([c1 if ((cv >> i) & 1) else c0 for i in range(width)])
    assert len(wires) == BV_N_INPUT_WIRES

    for c14 in insts:
        op, u, v = unpack_bv_inst(c14)
        wa = wires[u]
        if op == BV_OP_ADD:
            res = _add_vec(wa, wires[v], c0)
        elif op == BV_OP_SUB:
            res = _sub_vec(wa, wires[v])
        elif op == BV_OP_MUL:
            wb = wires[v]
            acc = [c0] * width
            for i in range(width):
                row = [c0] * i + [_and_gate(wa[j], wb[i]) for j in range(width - i)]
                acc = _add_vec(acc, row, c0)
            res = acc
        elif op == BV_OP_XOR:
            res = [_xor_gate(wa[i], wires[v][i]) for i in range(width)]
        elif op == BV_OP_AND:
            res = [_and_gate(wa[i], wires[v][i]) for i in range(width)]
        elif op == BV_OP_OR:
            res = [_or_gate(wa[i], wires[v][i]) for i in range(width)]
        elif op == BV_OP_NOT:
            res = [_not_gate(wa[i]) for i in range(width)]
        elif op == BV_OP_SHL:
            sh = (v & 31) + 1
            res = ([c0] * sh + wa[: width - sh]) if sh < width else ([c0] * width)
        elif op == BV_OP_SHR:
            sh = (v & 31) + 1
            res = (wa[sh:] + [c0] * sh) if sh < width else ([c0] * width)
        else:  # BV_OP_CLMUL
            wb = wires[v]
            acc = [c0] * width
            for i in range(width):
                for j in range(width - i):
                    pp = _and_gate(wa[j], wb[i])
                    acc[i + j] = _xor_gate(acc[i + j], pp)
            res = acc
        wires.append(res)

    out1 = wires[-1]

    # Direct mathematical bit-level specification SPEC[tgt_id] (ZERO bit-hacks in spec!)
    out2: List[int] = [c0] * width
    if tgt_id == 0:  # popcount8 (W=32, in=8): exact 4-bit ripple-adder sum of x[0..7]
        for i in range(8):
            c = vx[i]
            for b in range(4):
                s = _xor_gate(out2[b], c)
                if b < 3:
                    c = _and_gate(out2[b], c)
                out2[b] = s
    elif tgt_id == 1:  # bitrev8 (W=8, in=8): out2[i] = x[7 - i]
        for i in range(8):
            out2[i] = vx[7 - i]
    elif tgt_id == 2:  # sbox4_present_bit1 (W=8, in=4): x1^x3^(x1&x3)^(x2&x3)^(x0&((x1&x2)^(x1&x3)^(x2&x3)))
        a12 = _and_gate(vx[1], vx[2])
        a13 = _and_gate(vx[1], vx[3])
        a23 = _and_gate(vx[2], vx[3])
        t1 = _xor_gate(a12, a13)
        t2 = _xor_gate(t1, a23)
        t3 = _and_gate(vx[0], t2)
        t4 = _xor_gate(vx[1], vx[3])
        t5 = _xor_gate(t4, a13)
        t6 = _xor_gate(t5, a23)
        out2[0] = _xor_gate(t6, t3)
    elif tgt_id == 3:  # aes_xtime8 (W=8, in=8): ((x<<1)&0xFF) ^ (0x1B if x[7] else 0)
        out2[0] = vx[7]
        out2[1] = _xor_gate(vx[0], vx[7])
        out2[2] = vx[1]
        out2[3] = _xor_gate(vx[2], vx[7])
        out2[4] = _xor_gate(vx[3], vx[7])
        out2[5] = vx[4]
        out2[6] = vx[5]
        out2[7] = vx[6]
    else:
        raise ValueError(f"Unknown Round-5 BV target id {tgt_id}")

    diffs = [_xor_gate(out1[i], out2[i]) for i in range(width)]
    clauses.append(diffs)
    return nxt_v - 1, clauses


def _lit_to_u64(lit: int) -> int:
    return (lit << 1) if lit > 0 else (((-lit) << 1) | 1)


def _parse_lrat_ascii(raw_text: str) -> List[Tuple[int, List[int], List[int]]]:
    """Parse ASCII LRAT proof into list of `(new_cid, new_lits_u64, hint_cids)` (skipping `d` deletions)."""
    steps: List[Tuple[int, List[int], List[int]]] = []
    for ln in raw_text.splitlines():
        toks = ln.split()
        if not toks:
            continue
        if len(toks) >= 2 and toks[1] == "d":
            continue
        cid = int(toks[0])
        pos = 1
        lits: List[int] = []
        while pos < len(toks) and toks[pos] != "0":
            lits.append(_lit_to_u64(int(toks[pos])))
            pos += 1
        pos += 1
        hints: List[int] = []
        while pos < len(toks) and toks[pos] != "0":
            hv = int(toks[pos])
            if hv < 0:
                return []
            hints.append(hv)
            pos += 1
        steps.append((cid, lits, hints))
    return steps


def verify_bv_target_cadical(
    insts: Sequence[int],
    tgt_id: int,
    *,
    need_lrat: bool = True,
    conflict_limit: int = 0,
    timeout_s: int = 12,
) -> Dict[str, Any]:
    """Formally verify `E_cand(x) == SPEC[tgt_id](x)` across ALL inputs via bit-blasted CaDiCaL 2.1.2 (+ LRAT)!"""
    sp = BV_TARGET_SPECS[int(tgt_id)]
    width = int(sp["width"])
    in_width = int(sp["in_width"])
    in_mask = int(sp["in_mask"])
    out_mask = int(sp["out_mask"])

    # Fast exhaustive pre-screen (all 2^in_width <= 256 inputs!)
    for vx in range(1 << in_width):
        got = eval_bv14_expr(insts, vx, width=width, in_mask=in_mask)
        exp = eval_bv_target_exact(tgt_id, vx) & out_mask
        if got != exp:
            return {"status": "REFUTED_EXHAUSTIVE", "counterexample": [vx], "proved_width": 0}

    if not CADICAL_EXE.is_file():
        return {"status": "CADICAL_MISSING", "proved_width": 0}

    n_vars, clauses = bitblast_bv_target_miter_exact(insts, tgt_id)
    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td).joinpath(f"bv_r5_tgt{tgt_id}.cnf")
        lrat_p = Path(td).joinpath(f"bv_r5_tgt{tgt_id}.lrat")
        lines = [f"p cnf {n_vars} {len(clauses)}"]
        for cl in clauses:
            lines.append(" ".join(str(x) for x in cl) + " 0")
        cnf_p.write_text("\n".join(lines) + "\n", encoding="utf-8")
        cmd: List[str] = [str(CADICAL_EXE), "-q"]
        if conflict_limit > 0:
            cmd.extend(["-c", str(conflict_limit)])
        if need_lrat:
            cmd.extend(["--lrat=true", "--binary=false", "--checkproof=3", str(cnf_p), str(lrat_p)])
        else:
            cmd.append(str(cnf_p))
        try:
            res = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return {"status": "TIMEOUT", "proved_width": 0}
        if res.returncode == 10:
            vals: Dict[int, int] = {}
            for ln in res.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln[2:].split():
                        iv = int(tok)
                        if iv != 0:
                            vals[abs(iv)] = 1 if iv > 0 else 0
            cx = sum((vals.get(1 + i, 0) << i) for i in range(in_width))
            return {"status": f"REFUTED_SAT_W{width}", "counterexample": [cx], "proved_width": 0}
        if res.returncode == 20:
            steps: List[Tuple[int, List[int], List[int]]] = []
            if need_lrat:
                if not lrat_p.is_file():
                    return {"status": "MISSING_LRAT", "proved_width": 0}
                steps = _parse_lrat_ascii(safe_read_text(lrat_p, encoding="utf-8"))
                if not steps:
                    return {"status": "EMPTY_OR_RAT_LRAT", "proved_width": 0}
            return {
                "status": "PROVED_UNSAT",
                "proved_width": width,
                "in_width": in_width,
                "tgt_id": int(tgt_id),
                "n_vars": n_vars,
                "n_orig_clauses": len(clauses),
                "lrat_steps": steps,
            }
        return {"status": f"ERR_{res.returncode}", "proved_width": 0}


def assemble_bvlrat_r5_checker() -> Tuple[int, ...]:
    """Assemble END-TO-END ZERO-TRUST `SilVM-0` Round-5 Tseitin Bit-Blaster + LRAT RUP Verifier (`BVLRATR5`).

    NO TRUST IN CADICAL: verifies `(tgt_id, W, in_width)` against hardcoded Round-5 target contracts,
    generates the EXACT Tseitin CNF for `E_cand(x) != SPEC[tgt_id](x)` directly inside `SilVM-0` `mem`,
    then checks EVERY LRAT RUP step from `inp` until deriving the empty clause `bot`!

    Input slice `inp`:
      inp[0]   = MAGIC_BVLRAT_R5
      inp[1]   = tgt_id (0..3)
      inp[2]   = width W (32 or 8; checked against exact target contract!)
      inp[3]   = in_width (8 or 4; checked against exact target contract!)
      inp[4]   = s_live (1..14)
      inp[5..8]= w0, w1, w2, w3 (4 x 14-bit insts per word in w0..w2, 2 in w3)
      inp[9]   = n_vars (checked == generated nxt_v - 1)
      inp[10]  = max_cid
      inp[11]  = lrat_stream_len (words starting at inp[12])
      inp[12..]= sequence of LRAT steps: [new_cid, n_lits, lit..., n_hints, hint_cid...]
    """
    a = S.SilVMAssembler()
    r0, r1, r2, r3, r4, r5, r6, r7 = 0, 1, 2, 3, 4, 5, 6, 7
    r8, r9, r10, r11, r12, r13, r14, r15 = 8, 9, 10, 11, 12, 13, 14, 15

    # Memory control slots 0..63
    M_W = 0
    M_C0 = 1
    M_C1 = 2
    M_NXTV = 3
    M_CID = 4
    M_POOL_PTR = 5
    M_DIR_BASE = 6
    M_VAL_BASE = 7
    M_TRL_BASE = 8
    M_TGT_ID = 9
    M_SLIVE = 10
    M_EW0 = 11
    M_EW1 = 12
    M_EW2 = 13
    M_EW3 = 14
    M_INST_I = 15
    M_OP = 16
    M_UA = 17
    M_UB = 18
    M_LOOP_I = 19
    M_LOOP_J = 20
    M_ADD_A = 21
    M_ADD_B = 22
    M_ADD_DST = 23
    M_ADD_CIN = 24
    M_ADD_RET = 25
    M_MAX_CID = 26
    M_LRAT_END = 27
    M_STEP_PTR = 28
    M_NLITS = 29
    M_NCID = 30
    M_NHINTS = 31
    M_H_IDX = 32
    M_TRL_LEN = 33
    M_CONFLICT = 34
    M_IN_W = 35
    M_TMP0 = 36
    M_TMP1 = 37
    M_TMP2 = 38
    M_TMP3 = 39

    WIRES_BASE = 64        # 21 wires (7 inputs + 14 insts) * 64 bits = 1344 words (64..1407)
    OUT1_BASE = 1408       # 64 words (1408..1471)
    OUT2_BASE = 1472       # 64 words (1472..1535)
    SCR_A = 1536           # 64 words (1536..1599)
    SCR_B = 1600           # 64 words (1600..1663)
    SCR_C = 1664           # 64 words (1664..1727)
    VAL_BASE_FIXED = 1760  # lit_val, trail, dir, pool

    a.movi(r14, 0)
    a.movi(r15, 1)

    # 1. Verify magic & exact Round-5 (tgt_id, W, in_width, s_live) contract!
    a.load_in(r1, r14)
    _emit_mov64(a, r2, MAGIC_BVLRAT_R5, r3)
    a.eq(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    a.load_in(r1, r15)  # tgt_id in 0..3
    a.movi(r2, N_BV_TARGETS); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, M_TGT_ID); a.store_mem(r2, r1)

    a.movi(r2, 2); a.load_in(r3, r2)  # W
    a.movi(r2, 3); a.load_in(r4, r2)  # in_width
    # Expected (W, in_width):
    #   0: (32, 8)  popcount8
    #   1: (8,  8)  bitrev8
    #   2: (8,  4)  sbox4_present_bit1
    #   3: (8,  8)  aes_xtime8
    a.movi(r5, 8); a.movi(r6, 8)
    a.eq(r7, r1, r14); a.movi(r2, 32); a.cmov(r5, r7, r2, r5)  # tgt 0 -> W=32
    a.movi(r2, 2); a.eq(r7, r1, r2); a.movi(r2, 4); a.cmov(r6, r7, r2, r6)  # tgt 2 -> in_width=4
    a.eq(r7, r3, r5); a.bit_xor(r7, r7, r15); a.br_if(r7, "reject")
    a.eq(r7, r4, r6); a.bit_xor(r7, r7, r15); a.br_if(r7, "reject")
    a.movi(r2, M_W); a.store_mem(r2, r3)
    a.movi(r2, M_IN_W); a.store_mem(r2, r4)

    a.movi(r2, 4); a.load_in(r5, r2)  # s_live in 1..14
    a.eq(r6, r5, r14); a.br_if(r6, "reject")
    a.movi(r2, MAX_BV_INSTS + 1); a.lt(r6, r5, r2); a.bit_xor(r6, r6, r15); a.br_if(r6, "reject")
    a.movi(r2, M_SLIVE); a.store_mem(r2, r5)

    a.movi(r2, 5); a.load_in(r5, r2); a.movi(r2, M_EW0); a.store_mem(r2, r5)
    a.movi(r2, 6); a.load_in(r5, r2); a.movi(r2, M_EW1); a.store_mem(r2, r5)
    a.movi(r2, 7); a.load_in(r5, r2); a.movi(r2, M_EW2); a.store_mem(r2, r5)
    a.movi(r2, 8); a.load_in(r5, r2); a.movi(r2, M_EW3); a.store_mem(r2, r5)

    # c0 = W + 1, c1 = W + 2, nxt_v = W + 3 (1-variable x[0..W-1])
    a.add_carry(r5, r6, r3, r15, r14); a.movi(r2, M_C0); a.store_mem(r2, r5)
    a.add_carry(r5, r6, r5, r15, r14); a.movi(r2, M_C1); a.store_mem(r2, r5)
    a.add_carry(r5, r6, r5, r15, r14); a.movi(r2, M_NXTV); a.store_mem(r2, r5)

    # Compute memory region bases from inp[9]=n_vars, inp[10]=max_cid
    a.movi(r2, 9); a.load_in(r3, r2)
    a.movi(r2, 10); a.load_in(r4, r2)
    a.movi(r2, M_MAX_CID); a.store_mem(r2, r4)
    a.movi(r2, VAL_BASE_FIXED); a.movi(r5, M_VAL_BASE); a.store_mem(r5, r2)
    a.shl(r5, r3, r15); a.movi(r6, 4); a.add_carry(r5, r7, r5, r6, r14)
    a.add_carry(r5, r7, r2, r5, r14)
    a.movi(r6, M_TRL_BASE); a.store_mem(r6, r5)
    a.shl(r6, r3, r15); a.movi(r7, 4); a.add_carry(r6, r8, r6, r7, r14)
    a.add_carry(r6, r8, r5, r6, r14)
    a.movi(r7, M_DIR_BASE); a.store_mem(r7, r6)
    a.add_carry(r7, r8, r6, r4, r14); a.movi(r8, 4); a.add_carry(r7, r9, r7, r8, r14)
    a.movi(r8, M_POOL_PTR); a.store_mem(r8, r7)
    a.movi(r8, M_CID); a.store_mem(r8, r14)

    def _emit_clause_regs(lits_regs: Sequence[int]) -> None:
        a.movi(r12, M_CID); a.load_mem(r13, r12)
        a.add_carry(r13, r11, r13, r15, r14); a.store_mem(r12, r13)
        a.movi(r12, M_POOL_PTR); a.load_mem(r11, r12)
        a.movi(r10, 32); a.shl(r10, r11, r10)
        a.movi(r9, len(lits_regs)); a.bit_or(r10, r10, r9)
        a.movi(r9, M_DIR_BASE); a.load_mem(r9, r9)
        a.add_carry(r9, r12, r9, r13, r14); a.store_mem(r9, r10)
        for lr in lits_regs:
            a.store_mem(r11, lr)
            a.add_carry(r11, r12, r11, r15, r14)
        a.movi(r12, M_POOL_PTR); a.store_mem(r12, r11)

    def _alloc_var(rd: int) -> None:
        a.movi(r12, M_NXTV); a.load_mem(rd, r12)
        a.add_carry(r13, r11, rd, r15, r14); a.store_mem(r12, r13)

    def _not_gate(ra: int, rd: int) -> None:
        _alloc_var(rd)
        a.shl(r6, rd, r15); a.shl(r7, ra, r15)
        _emit_clause_regs((r6, r7))
        a.bit_xor(r6, r6, r15); a.bit_xor(r7, r7, r15)
        _emit_clause_regs((r6, r7))

    def _and_gate(ra: int, rb: int, rd: int) -> None:
        _alloc_var(rd)
        a.shl(r6, rd, r15); a.shl(r7, ra, r15); a.shl(r8, rb, r15)
        a.bit_xor(r6, r6, r15)
        _emit_clause_regs((r6, r7))
        _emit_clause_regs((r6, r8))
        a.bit_xor(r6, r6, r15); a.bit_xor(r7, r7, r15); a.bit_xor(r8, r8, r15)
        _emit_clause_regs((r6, r7, r8))

    def _or_gate(ra: int, rb: int, rd: int) -> None:
        _alloc_var(rd)
        a.shl(r6, rd, r15); a.shl(r7, ra, r15); a.shl(r8, rb, r15)
        a.bit_xor(r7, r7, r15); a.bit_xor(r8, r8, r15)
        _emit_clause_regs((r6, r7))
        _emit_clause_regs((r6, r8))
        a.bit_xor(r6, r6, r15); a.bit_xor(r7, r7, r15); a.bit_xor(r8, r8, r15)
        _emit_clause_regs((r6, r7, r8))

    def _xor_gate(ra: int, rb: int, rd: int) -> None:
        _alloc_var(rd)
        a.shl(r6, rd, r15); a.shl(r7, ra, r15); a.shl(r8, rb, r15)
        a.bit_xor(r6, r6, r15); a.bit_xor(r7, r7, r15); a.bit_xor(r8, r8, r15)
        _emit_clause_regs((r6, r7, r8))
        a.bit_xor(r7, r7, r15); a.bit_xor(r8, r8, r15)
        _emit_clause_regs((r6, r7, r8))
        a.bit_xor(r6, r6, r15); a.bit_xor(r7, r7, r15)
        _emit_clause_regs((r6, r7, r8))
        a.bit_xor(r7, r7, r15); a.bit_xor(r8, r8, r15)
        _emit_clause_regs((r6, r7, r8))

    # Emit cid 1: [-c0], cid 2: [+c1]
    a.movi(r2, M_C0); a.load_mem(r3, r2); a.shl(r3, r3, r15); a.bit_xor(r3, r3, r15)
    _emit_clause_regs((r3,))
    a.movi(r2, M_C1); a.load_mem(r3, r2); a.shl(r3, r3, r15)
    _emit_clause_regs((r3,))

    # If in_width < W: constrain x[in_width..W-1] = 0!
    a.movi(r2, M_IN_W); a.load_mem(r1, r2)
    a.movi(r2, M_LOOP_I); a.store_mem(r2, r1)
    a.label("inw_lp")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "inw_done")
    a.add_carry(r4, r5, r1, r15, r14); a.shl(r4, r4, r15); a.bit_xor(r4, r4, r15)
    _emit_clause_regs((r4,))
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2); a.add_carry(r1, r5, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "inw_lp")
    a.label("inw_done")

    # Initialize 7 input wires in WIRES_BASE: 0=x, 1..6 = BV_CONST_WIRE_VALS
    a.movi(r2, M_W); a.load_mem(r1, r2)
    a.movi(r2, M_C0); a.load_mem(r7, r2)
    a.movi(r2, M_C1); a.load_mem(r8, r2)
    a.movi(r2, 0)
    a.label("init_w_loop")
    a.lt(r3, r2, r1); a.bit_xor(r3, r3, r15); a.br_if(r3, "init_w_done")
    # wire 0: x[i] = 1 + i
    a.add_carry(r4, r5, r2, r15, r14)
    a.movi(r6, WIRES_BASE); a.add_carry(r6, r5, r6, r2, r14); a.store_mem(r6, r4)
    # wires 1..6: constants (0, 1, 0x55, 0x33, 0x0F, 0x01010101)
    for k_idx, cv in enumerate(BV_CONST_WIRE_VALS):
        a.movi(r9, cv)
        a.shr(r9, r9, r2)
        a.bit_and(r9, r9, r15)
        a.cmov(r4, r9, r8, r7)
        a.movi(r6, WIRES_BASE + (k_idx + 1) * 64)
        a.add_carry(r6, r5, r6, r2, r14)
        a.store_mem(r6, r4)
    a.add_carry(r2, r5, r2, r15, r14)
    a.br_if(r15, "init_w_loop")
    a.label("init_w_done")

    # Bit-blast candidate instructions 0 .. s_live - 1 into wires 7 .. 7 + s_live - 1
    a.movi(r2, M_INST_I); a.store_mem(r2, r14)
    a.label("inst_loop")
    a.movi(r2, M_INST_I); a.load_mem(r1, r2)
    a.movi(r2, M_SLIVE); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "expr_done")

    # Decode 14-bit inst r1 across w0 (0..3), w1 (4..7), w2 (8..11), w3 (12..13)
    a.movi(r2, 2); a.shr(r3, r1, r2)  # word_idx in 0..3
    a.movi(r2, M_EW0); a.add_carry(r2, r5, r2, r3, r14); a.load_mem(r4, r2)
    a.movi(r2, 3); a.bit_and(r5, r1, r2)  # slot in 0..3
    a.movi(r2, 14); a.mul_wide(r5, r6, r5, r2)
    a.shr(r4, r4, r5); a.movi(r2, 0x3FFF); a.bit_and(r4, r4, r2)
    a.movi(r2, 10); a.shr(r5, r4, r2); a.movi(r2, M_OP); a.store_mem(r2, r5)
    a.movi(r2, 5); a.shr(r6, r4, r2); a.movi(r3, 31); a.bit_and(r6, r6, r3); a.movi(r2, M_UA); a.store_mem(r2, r6)
    a.bit_and(r7, r4, r3); a.movi(r2, M_UB); a.store_mem(r2, r7)

    # Validate op < 10 and wire bounds u < 7 + inst_i (and v < 7 + inst_i for binary ops)!
    a.movi(r2, 10); a.lt(r3, r5, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r2, BV_N_INPUT_WIRES); a.add_carry(r2, r3, r1, r2, r14)  # 7 + inst_i
    a.lt(r3, r6, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")
    a.movi(r3, 6); a.eq(r8, r5, r3)
    a.movi(r3, 7); a.eq(r9, r5, r3); a.bit_or(r8, r8, r9)
    a.movi(r3, 8); a.eq(r9, r5, r3); a.bit_or(r8, r8, r9)
    a.br_if(r8, "op_dispatch")
    a.lt(r3, r7, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "reject")

    a.label("op_dispatch")
    a.eq(r3, r5, r14); a.br_if(r3, "op_add")
    a.eq(r3, r5, r15); a.br_if(r3, "op_sub")
    a.movi(r2, 2); a.eq(r3, r5, r2); a.br_if(r3, "op_mul")
    a.movi(r2, 3); a.eq(r3, r5, r2); a.br_if(r3, "op_xor")
    a.movi(r2, 4); a.eq(r3, r5, r2); a.br_if(r3, "op_and")
    a.movi(r2, 5); a.eq(r3, r5, r2); a.br_if(r3, "op_or")
    a.movi(r2, 6); a.eq(r3, r5, r2); a.br_if(r3, "op_not")
    a.movi(r2, 7); a.eq(r3, r5, r2); a.br_if(r3, "op_shl")
    a.movi(r2, 8); a.eq(r3, r5, r2); a.br_if(r3, "op_shr")
    a.br_if(r15, "op_clmul")

    def _wire_base_reg(mem_slot: int, rd: int) -> None:
        a.movi(r12, mem_slot); a.load_mem(rd, r12)
        a.movi(r12, 6); a.shl(rd, rd, r12)
        a.movi(r12, WIRES_BASE); a.add_carry(rd, r13, rd, r12, r14)

    def _dst_wire_base(rd: int) -> None:
        a.movi(r12, M_INST_I); a.load_mem(rd, r12)
        a.movi(r12, BV_N_INPUT_WIRES); a.add_carry(rd, r13, rd, r12, r14)
        a.movi(r12, 6); a.shl(rd, rd, r12)
        a.movi(r12, WIRES_BASE); a.add_carry(rd, r13, rd, r12, r14)

    # --- op_add ---
    a.label("op_add")
    _wire_base_reg(M_UA, r1); a.movi(r2, M_ADD_A); a.store_mem(r2, r1)
    _wire_base_reg(M_UB, r1); a.movi(r2, M_ADD_B); a.store_mem(r2, r1)
    _dst_wire_base(r1); a.movi(r2, M_ADD_DST); a.store_mem(r2, r1)
    a.movi(r2, M_C0); a.load_mem(r1, r2); a.movi(r2, M_ADD_CIN); a.store_mem(r2, r1)
    a.movi(r2, M_ADD_RET); a.store_mem(r2, r14)
    a.br_if(r15, "do_add_vec")

    # --- op_sub ---
    a.label("op_sub")
    a.movi(r2, M_LOOP_I); a.store_mem(r2, r14)
    a.label("sub_nb_loop")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "sub_nb_done")
    _wire_base_reg(M_UB, r2); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r4, r2)
    _not_gate(r4, r5)
    a.movi(r2, SCR_A); a.add_carry(r2, r3, r2, r1, r14); a.store_mem(r2, r5)
    a.add_carry(r1, r3, r1, r15, r14); a.movi(r2, M_LOOP_I); a.store_mem(r2, r1)
    a.br_if(r15, "sub_nb_loop")
    a.label("sub_nb_done")
    a.movi(r2, M_C1); a.load_mem(r5, r2); a.movi(r2, M_ADD_CIN); a.store_mem(r2, r5)
    _wire_base_reg(M_UA, r1); a.movi(r2, M_ADD_A); a.store_mem(r2, r1)
    a.movi(r1, SCR_A); a.movi(r2, M_ADD_B); a.store_mem(r2, r1)
    _dst_wire_base(r1); a.movi(r2, M_ADD_DST); a.store_mem(r2, r1)
    a.movi(r2, M_ADD_RET); a.store_mem(r2, r14)
    a.br_if(r15, "do_add_vec")

    # --- op_mul ---
    a.label("op_mul")
    a.movi(r2, M_C0); a.load_mem(r4, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r1, 0)
    a.label("mul_z_loop")
    a.lt(r5, r1, r3); a.bit_xor(r5, r5, r15); a.br_if(r5, "mul_z_done")
    a.movi(r2, SCR_A); a.add_carry(r2, r5, r2, r1, r14); a.store_mem(r2, r4)
    a.add_carry(r1, r5, r1, r15, r14); a.br_if(r15, "mul_z_loop")
    a.label("mul_z_done")

    a.movi(r2, M_LOOP_I); a.store_mem(r2, r14)
    a.label("mul_i_loop")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "mul_i_done")
    a.movi(r2, M_C0); a.load_mem(r5, r2)
    a.movi(r4, 0)
    a.label("mul_p0")
    a.lt(r6, r4, r1); a.bit_xor(r6, r6, r15); a.br_if(r6, "mul_p0_done")
    a.movi(r2, SCR_B); a.add_carry(r2, r6, r2, r4, r14); a.store_mem(r2, r5)
    a.add_carry(r4, r6, r4, r15, r14); a.br_if(r15, "mul_p0")
    a.label("mul_p0_done")
    a.movi(r2, M_LOOP_J); a.store_mem(r2, r14)
    a.label("mul_j_loop")
    a.movi(r2, M_LOOP_J); a.load_mem(r1, r2)
    a.movi(r2, M_LOOP_I); a.load_mem(r2, r2)
    a.movi(r3, M_W); a.load_mem(r3, r3)
    a.sub_borrow(r3, r4, r3, r2, r14)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "mul_j_done")
    _wire_base_reg(M_UA, r4); a.add_carry(r4, r5, r4, r1, r14); a.load_mem(r4, r4)
    _wire_base_reg(M_UB, r5); a.add_carry(r5, r6, r5, r2, r14); a.load_mem(r5, r5)
    _and_gate(r4, r5, r0)
    a.movi(r2, M_LOOP_I); a.load_mem(r2, r2)
    a.movi(r1, M_LOOP_J); a.load_mem(r1, r1)
    a.add_carry(r4, r5, r2, r1, r14)
    a.movi(r5, SCR_B); a.add_carry(r5, r6, r5, r4, r14); a.store_mem(r5, r0)
    a.add_carry(r1, r5, r1, r15, r14); a.movi(r2, M_LOOP_J); a.store_mem(r2, r1)
    a.br_if(r15, "mul_j_loop")
    a.label("mul_j_done")

    a.movi(r1, SCR_A); a.movi(r2, M_ADD_A); a.store_mem(r2, r1)
    a.movi(r1, SCR_B); a.movi(r2, M_ADD_B); a.store_mem(r2, r1)
    a.movi(r1, SCR_C); a.movi(r2, M_ADD_DST); a.store_mem(r2, r1)
    a.movi(r2, M_C0); a.load_mem(r1, r2); a.movi(r2, M_ADD_CIN); a.store_mem(r2, r1)
    a.movi(r2, M_ADD_RET); a.store_mem(r2, r15)
    a.br_if(r15, "do_add_vec")

    a.label("mul_after_add")
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r1, 0)
    a.label("mul_cp")
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "mul_cp_done")
    a.movi(r2, SCR_C); a.add_carry(r2, r4, r2, r1, r14); a.load_mem(r5, r2)
    a.movi(r2, SCR_A); a.add_carry(r2, r4, r2, r1, r14); a.store_mem(r2, r5)
    a.add_carry(r1, r4, r1, r15, r14); a.br_if(r15, "mul_cp")
    a.label("mul_cp_done")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2); a.add_carry(r1, r4, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "mul_i_loop")

    a.label("mul_i_done")
    _dst_wire_base(r6)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r1, 0)
    a.label("mul_out")
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "inst_next")
    a.movi(r2, SCR_A); a.add_carry(r2, r4, r2, r1, r14); a.load_mem(r5, r2)
    a.add_carry(r2, r4, r6, r1, r14); a.store_mem(r2, r5)
    a.add_carry(r1, r4, r1, r15, r14); a.br_if(r15, "mul_out")

    # --- Shared ripple-carry adder subroutine ---
    a.label("do_add_vec")
    a.movi(r2, M_H_IDX); a.store_mem(r2, r14)
    a.label("add_k_loop")
    a.movi(r2, M_H_IDX); a.load_mem(r1, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "add_k_done")
    a.movi(r2, M_ADD_A); a.load_mem(r4, r2); a.add_carry(r4, r5, r4, r1, r14); a.load_mem(r4, r4)
    a.movi(r2, M_ADD_B); a.load_mem(r5, r2); a.add_carry(r5, r2, r5, r1, r14); a.load_mem(r5, r5)
    _xor_gate(r4, r5, r2)
    a.movi(r3, M_ADD_CIN); a.load_mem(r0, r3)
    _xor_gate(r2, r0, r3)
    a.movi(r12, M_H_IDX); a.load_mem(r1, r12)
    a.movi(r12, M_ADD_DST); a.load_mem(r12, r12); a.add_carry(r12, r13, r12, r1, r14); a.store_mem(r12, r3)
    a.add_carry(r3, r12, r1, r15, r14)
    a.movi(r12, M_W); a.load_mem(r13, r12)
    a.lt(r12, r3, r13); a.bit_xor(r12, r12, r15); a.br_if(r12, "add_k_next")
    a.movi(r12, M_TMP0); a.store_mem(r12, r2)
    _and_gate(r4, r5, r3)
    a.movi(r12, M_TMP0); a.load_mem(r2, r12)
    a.movi(r12, M_ADD_CIN); a.load_mem(r0, r12)
    _and_gate(r2, r0, r4)
    _or_gate(r3, r4, r0)
    a.movi(r12, M_ADD_CIN); a.store_mem(r12, r0)
    a.label("add_k_next")
    a.movi(r2, M_H_IDX); a.load_mem(r1, r2); a.add_carry(r1, r3, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "add_k_loop")
    a.label("add_k_done")
    a.movi(r2, M_ADD_RET); a.load_mem(r3, r2)
    a.eq(r4, r3, r14); a.br_if(r4, "inst_next")
    a.br_if(r15, "mul_after_add")

    # --- Bitwise ops: XOR, AND, OR, NOT ---
    for lbl, gate_fn, is_unary in (
        ("op_xor", _xor_gate, False),
        ("op_and", _and_gate, False),
        ("op_or", _or_gate, False),
        ("op_not", None, True),
    ):
        a.label(lbl)
        a.movi(r2, M_LOOP_I); a.store_mem(r2, r14)
        a.label(f"{lbl}_lp")
        a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
        a.movi(r2, M_W); a.load_mem(r3, r2)
        a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "inst_next")
        _wire_base_reg(M_UA, r4); a.add_carry(r4, r5, r4, r1, r14); a.load_mem(r4, r4)
        if is_unary:
            _not_gate(r4, r0)
        else:
            _wire_base_reg(M_UB, r5); a.add_carry(r5, r2, r5, r1, r14); a.load_mem(r5, r5)
            gate_fn(r4, r5, r0)  # type: ignore[misc]
        a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
        _dst_wire_base(r2); a.add_carry(r2, r3, r2, r1, r14); a.store_mem(r2, r0)
        a.add_carry(r1, r3, r1, r15, r14); a.movi(r2, M_LOOP_I); a.store_mem(r2, r1)
        a.br_if(r15, f"{lbl}_lp")

    # --- op_shl (sh = (v & 31) + 1 in 1..32!) ---
    a.label("op_shl")
    a.movi(r2, M_UB); a.load_mem(r4, r2); a.movi(r2, 31); a.bit_and(r4, r4, r2); a.add_carry(r4, r2, r4, r15, r14)
    a.movi(r2, M_C0); a.load_mem(r5, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    _wire_base_reg(M_UA, r6)
    _dst_wire_base(r7)
    a.movi(r1, 0)
    a.label("shl_lp")
    a.lt(r2, r1, r3); a.bit_xor(r2, r2, r15); a.br_if(r2, "inst_next")
    a.lt(r2, r1, r4)
    a.br_if(r2, "shl_zero")
    a.sub_borrow(r8, r2, r1, r4, r14)
    a.add_carry(r8, r2, r6, r8, r14); a.load_mem(r9, r8)
    a.br_if(r15, "shl_st")
    a.label("shl_zero")
    a.add_carry(r9, r2, r5, r14, r14)
    a.label("shl_st")
    a.add_carry(r8, r2, r7, r1, r14); a.store_mem(r8, r9)
    a.add_carry(r1, r2, r1, r15, r14); a.br_if(r15, "shl_lp")

    # --- op_shr (sh = (v & 31) + 1 in 1..32!) ---
    a.label("op_shr")
    a.movi(r2, M_UB); a.load_mem(r4, r2); a.movi(r2, 31); a.bit_and(r4, r4, r2); a.add_carry(r4, r2, r4, r15, r14)
    a.movi(r2, M_C0); a.load_mem(r5, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    _wire_base_reg(M_UA, r6)
    _dst_wire_base(r7)
    a.movi(r1, 0)
    a.label("shr_lp")
    a.lt(r2, r1, r3); a.bit_xor(r2, r2, r15); a.br_if(r2, "inst_next")
    a.add_carry(r8, r2, r1, r4, r14)
    a.lt(r2, r8, r3)
    a.br_if(r2, "shr_rd")
    a.add_carry(r9, r2, r5, r14, r14)
    a.br_if(r15, "shr_st")
    a.label("shr_rd")
    a.add_carry(r8, r2, r6, r8, r14); a.load_mem(r9, r8)
    a.label("shr_st")
    a.add_carry(r8, r2, r7, r1, r14); a.store_mem(r8, r9)
    a.add_carry(r1, r2, r1, r15, r14); a.br_if(r15, "shr_lp")

    # --- op_clmul ---
    a.label("op_clmul")
    a.movi(r2, M_C0); a.load_mem(r4, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r1, 0)
    a.label("clm_z")
    a.lt(r5, r1, r3); a.bit_xor(r5, r5, r15); a.br_if(r5, "clm_z_done")
    a.movi(r2, SCR_A); a.add_carry(r2, r5, r2, r1, r14); a.store_mem(r2, r4)
    a.add_carry(r1, r5, r1, r15, r14); a.br_if(r15, "clm_z")
    a.label("clm_z_done")
    a.movi(r2, M_LOOP_I); a.store_mem(r2, r14)
    a.label("clm_i")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "clm_done")
    a.movi(r2, M_LOOP_J); a.store_mem(r2, r14)
    a.label("clm_j")
    a.movi(r2, M_LOOP_J); a.load_mem(r1, r2)
    a.movi(r2, M_LOOP_I); a.load_mem(r2, r2)
    a.movi(r3, M_W); a.load_mem(r3, r3)
    a.sub_borrow(r3, r4, r3, r2, r14)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "clm_j_done")
    _wire_base_reg(M_UA, r4); a.add_carry(r4, r5, r4, r1, r14); a.load_mem(r4, r4)
    _wire_base_reg(M_UB, r5); a.add_carry(r5, r6, r5, r2, r14); a.load_mem(r5, r5)
    _and_gate(r4, r5, r3)
    a.movi(r2, M_LOOP_I); a.load_mem(r2, r2)
    a.movi(r1, M_LOOP_J); a.load_mem(r1, r1)
    a.add_carry(r4, r5, r2, r1, r14)
    a.movi(r5, SCR_A); a.add_carry(r5, r6, r5, r4, r14); a.load_mem(r4, r5)
    _xor_gate(r4, r3, r0)
    a.movi(r2, M_LOOP_I); a.load_mem(r2, r2)
    a.movi(r1, M_LOOP_J); a.load_mem(r1, r1)
    a.add_carry(r4, r5, r2, r1, r14)
    a.movi(r5, SCR_A); a.add_carry(r5, r6, r5, r4, r14); a.store_mem(r5, r0)
    a.add_carry(r1, r5, r1, r15, r14); a.movi(r2, M_LOOP_J); a.store_mem(r2, r1)
    a.br_if(r15, "clm_j")
    a.label("clm_j_done")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2); a.add_carry(r1, r4, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "clm_i")
    a.label("clm_done")
    _dst_wire_base(r6)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r1, 0)
    a.label("clm_out")
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "inst_next")
    a.movi(r2, SCR_A); a.add_carry(r2, r4, r2, r1, r14); a.load_mem(r5, r2)
    a.add_carry(r2, r4, r6, r1, r14); a.store_mem(r2, r5)
    a.add_carry(r1, r4, r1, r15, r14); a.br_if(r15, "clm_out")

    a.label("inst_next")
    a.movi(r2, M_INST_I); a.load_mem(r1, r2); a.add_carry(r1, r3, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "inst_loop")

    # End of candidate circuit: copy final wire (7 + s_live - 1 = s_live + 6) to OUT1_BASE
    a.label("expr_done")
    a.movi(r2, M_SLIVE); a.load_mem(r1, r2)
    a.movi(r2, BV_N_INPUT_WIRES - 1); a.add_carry(r1, r3, r1, r2, r14)
    a.movi(r2, 6); a.shl(r1, r1, r2)
    a.movi(r2, WIRES_BASE); a.add_carry(r6, r3, r1, r2, r14)
    a.movi(r7, OUT1_BASE)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r2, M_C0); a.load_mem(r9, r2)
    a.movi(r1, 0)
    a.label("cp_out1")
    a.lt(r2, r1, r3); a.bit_xor(r2, r2, r15); a.br_if(r2, "build_spec")
    a.add_carry(r2, r5, r6, r1, r14); a.load_mem(r8, r2)
    a.add_carry(r2, r5, r7, r1, r14); a.store_mem(r2, r8)
    a.movi(r2, OUT2_BASE); a.add_carry(r2, r5, r2, r1, r14); a.store_mem(r2, r9)
    a.add_carry(r1, r5, r1, r15, r14); a.br_if(r15, "cp_out1")

    # 1.5 Direct mathematical bit-level specification SPEC[tgt_id] -> OUT2_BASE!
    a.label("build_spec")
    a.movi(r2, M_TGT_ID); a.load_mem(r1, r2)
    a.eq(r3, r1, r14); a.br_if(r3, "spec_t0")
    a.eq(r3, r1, r15); a.br_if(r3, "spec_t1")
    a.movi(r2, 2); a.eq(r3, r1, r2); a.br_if(r3, "spec_t2")
    a.br_if(r15, "spec_t3")

    # tgt 0: popcount8 (W=32, in=8) -> 4-bit ripple-adder sum of x[0..7] into OUT2_BASE[0..3]
    a.label("spec_t0")
    a.movi(r2, M_LOOP_I); a.store_mem(r2, r14)
    a.label("st0_i_lp")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, 8); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "build_miter")
    a.movi(r2, WIRES_BASE); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r4, r2)
    a.movi(r2, M_TMP0); a.store_mem(r2, r4)  # c = vx[i]
    a.movi(r2, M_LOOP_J); a.store_mem(r2, r14)
    a.label("st0_b_lp")
    a.movi(r2, M_LOOP_J); a.load_mem(r1, r2)
    a.movi(r2, 4); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "st0_i_nx")
    a.movi(r2, OUT2_BASE); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r4, r2)
    a.movi(r2, M_TMP0); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r0)
    a.movi(r2, M_TMP1); a.store_mem(r2, r0)  # save s
    a.movi(r2, M_LOOP_J); a.load_mem(r1, r2)
    a.movi(r2, 3); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "st0_b_st")
    _and_gate(r4, r5, r0)
    a.movi(r2, M_TMP0); a.store_mem(r2, r0)  # new c
    a.label("st0_b_st")
    a.movi(r2, M_LOOP_J); a.load_mem(r1, r2)
    a.movi(r2, M_TMP1); a.load_mem(r0, r2)
    a.movi(r2, OUT2_BASE); a.add_carry(r2, r3, r2, r1, r14); a.store_mem(r2, r0)
    a.add_carry(r1, r3, r1, r15, r14); a.movi(r2, M_LOOP_J); a.store_mem(r2, r1)
    a.br_if(r15, "st0_b_lp")
    a.label("st0_i_nx")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2); a.add_carry(r1, r3, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "st0_i_lp")

    # tgt 1: bitrev8 (W=8, in=8) -> OUT2_BASE[i] = vx[7 - i]
    a.label("spec_t1")
    a.movi(r1, 0)
    a.label("st1_lp")
    a.movi(r2, 8); a.lt(r3, r1, r2); a.bit_xor(r3, r3, r15); a.br_if(r3, "build_miter")
    a.movi(r2, 7); a.sub_borrow(r4, r5, r2, r1, r14)
    a.movi(r2, WIRES_BASE); a.add_carry(r2, r5, r2, r4, r14); a.load_mem(r6, r2)
    a.movi(r2, OUT2_BASE); a.add_carry(r2, r5, r2, r1, r14); a.store_mem(r2, r6)
    a.add_carry(r1, r5, r1, r15, r14); a.br_if(r15, "st1_lp")

    # tgt 2: sbox4_present_bit1 (W=8, in=4) -> x1^x3^(x1&x3)^(x2&x3)^(x0&((x1&x2)^(x1&x3)^(x2&x3)))
    a.label("spec_t2")
    a.movi(r2, WIRES_BASE + 1); a.load_mem(r4, r2)
    a.movi(r2, WIRES_BASE + 2); a.load_mem(r5, r2)
    _and_gate(r4, r5, r0); a.movi(r2, M_TMP0); a.store_mem(r2, r0)  # a12
    a.movi(r2, WIRES_BASE + 1); a.load_mem(r4, r2)
    a.movi(r2, WIRES_BASE + 3); a.load_mem(r5, r2)
    _and_gate(r4, r5, r0); a.movi(r2, M_TMP1); a.store_mem(r2, r0)  # a13
    a.movi(r2, WIRES_BASE + 2); a.load_mem(r4, r2)
    a.movi(r2, WIRES_BASE + 3); a.load_mem(r5, r2)
    _and_gate(r4, r5, r0); a.movi(r2, M_TMP2); a.store_mem(r2, r0)  # a23
    a.movi(r2, M_TMP0); a.load_mem(r4, r2)
    a.movi(r2, M_TMP1); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r3)                                           # t1 = a12 ^ a13
    a.movi(r2, M_TMP2); a.load_mem(r5, r2)
    _xor_gate(r3, r5, r4)                                           # t2 = t1 ^ a23
    a.movi(r2, WIRES_BASE + 0); a.load_mem(r5, r2)
    _and_gate(r5, r4, r0); a.movi(r2, M_TMP3); a.store_mem(r2, r0)  # t3 = x0 & t2
    a.movi(r2, WIRES_BASE + 1); a.load_mem(r4, r2)
    a.movi(r2, WIRES_BASE + 3); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r3)                                           # t4 = x1 ^ x3
    a.movi(r2, M_TMP1); a.load_mem(r5, r2)
    _xor_gate(r3, r5, r4)                                           # t5 = t4 ^ a13
    a.movi(r2, M_TMP2); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r3)                                           # t6 = t5 ^ a23
    a.movi(r2, M_TMP3); a.load_mem(r5, r2)
    _xor_gate(r3, r5, r0)                                           # out2[0] = t6 ^ t3
    a.movi(r2, OUT2_BASE + 0); a.store_mem(r2, r0)
    a.br_if(r15, "build_miter")

    # tgt 3: aes_xtime8 (W=8, in=8) -> out2 = [x7, x0^x7, x1, x2^x7, x3^x7, x4, x5, x6]
    a.label("spec_t3")
    a.movi(r2, WIRES_BASE + 7); a.load_mem(r5, r2)
    a.movi(r2, M_TMP0); a.store_mem(r2, r5)
    a.movi(r2, OUT2_BASE + 0); a.store_mem(r2, r5)
    a.movi(r2, WIRES_BASE + 0); a.load_mem(r4, r2)
    _xor_gate(r4, r5, r0)
    a.movi(r2, OUT2_BASE + 1); a.store_mem(r2, r0)
    a.movi(r2, WIRES_BASE + 1); a.load_mem(r4, r2)
    a.movi(r2, OUT2_BASE + 2); a.store_mem(r2, r4)
    a.movi(r2, WIRES_BASE + 2); a.load_mem(r4, r2)
    a.movi(r2, M_TMP0); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r0)
    a.movi(r2, OUT2_BASE + 3); a.store_mem(r2, r0)
    a.movi(r2, WIRES_BASE + 3); a.load_mem(r4, r2)
    a.movi(r2, M_TMP0); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r0)
    a.movi(r2, OUT2_BASE + 4); a.store_mem(r2, r0)
    a.movi(r2, WIRES_BASE + 4); a.load_mem(r4, r2)
    a.movi(r2, OUT2_BASE + 5); a.store_mem(r2, r4)
    a.movi(r2, WIRES_BASE + 5); a.load_mem(r4, r2)
    a.movi(r2, OUT2_BASE + 6); a.store_mem(r2, r4)
    a.movi(r2, WIRES_BASE + 6); a.load_mem(r4, r2)
    a.movi(r2, OUT2_BASE + 7); a.store_mem(r2, r4)

    # 2. Emit Miter: diffs[i] = XOR(out1[i], out2[i]), final OR clause [diffs[0..W-1]]
    a.label("build_miter")
    a.movi(r2, M_LOOP_I); a.store_mem(r2, r14)
    a.label("mit_lp")
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "mit_or")
    a.movi(r2, OUT1_BASE); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r4, r2)
    a.movi(r2, OUT2_BASE); a.add_carry(r2, r3, r2, r1, r14); a.load_mem(r5, r2)
    _xor_gate(r4, r5, r0)
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r2, SCR_A); a.add_carry(r2, r3, r2, r1, r14); a.store_mem(r2, r0)
    a.add_carry(r1, r3, r1, r15, r14); a.movi(r2, M_LOOP_I); a.store_mem(r2, r1)
    a.br_if(r15, "mit_lp")

    a.label("mit_or")
    a.movi(r2, M_W); a.load_mem(r3, r2)
    a.movi(r12, M_CID); a.load_mem(r13, r12)
    a.add_carry(r13, r11, r13, r15, r14); a.store_mem(r12, r13)
    a.movi(r12, M_POOL_PTR); a.load_mem(r11, r12)
    a.movi(r10, 32); a.shl(r10, r11, r10); a.bit_or(r10, r10, r3)
    a.movi(r9, M_DIR_BASE); a.load_mem(r9, r9); a.add_carry(r9, r12, r9, r13, r14); a.store_mem(r9, r10)
    a.movi(r1, 0)
    a.label("mit_or_lp")
    a.lt(r2, r1, r3); a.bit_xor(r2, r2, r15); a.br_if(r2, "mit_or_done")
    a.movi(r2, SCR_A); a.add_carry(r2, r4, r2, r1, r14); a.load_mem(r5, r2)
    a.shl(r5, r5, r15)
    a.store_mem(r11, r5)
    a.add_carry(r11, r4, r11, r15, r14)
    a.add_carry(r1, r4, r1, r15, r14); a.br_if(r15, "mit_or_lp")
    a.label("mit_or_done")
    a.movi(r12, M_POOL_PTR); a.store_mem(r12, r11)

    # Verify generated n_vars == inp[9]
    a.movi(r2, M_NXTV); a.load_mem(r3, r2); a.sub_borrow(r3, r4, r3, r15, r14)
    a.movi(r2, 9); a.load_in(r4, r2)
    a.eq(r5, r3, r4); a.bit_xor(r5, r5, r15); a.br_if(r5, "reject")

    # 3. Replay LRAT RUP Proof Steps from inp[12..] until empty clause derived!
    a.movi(r2, 11); a.load_in(r3, r2)   # lrat_stream_len
    a.movi(r4, 12); a.add_carry(r5, r6, r4, r3, r14)
    a.len_in(r6); a.eq(r7, r5, r6); a.bit_xor(r7, r7, r15); a.br_if(r7, "reject")
    a.movi(r2, M_LRAT_END); a.store_mem(r2, r5)
    a.movi(r2, M_STEP_PTR); a.store_mem(r2, r4)

    a.label("lrat_step")
    a.movi(r2, M_STEP_PTR); a.load_mem(r1, r2)
    a.movi(r2, M_LRAT_END); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "reject")

    a.load_in(r4, r1)  # new_cid
    a.movi(r2, M_MAX_CID); a.load_mem(r5, r2)
    a.lt(r6, r5, r4); a.br_if(r6, "reject")
    a.movi(r2, M_NCID); a.store_mem(r2, r4)
    a.add_carry(r1, r5, r1, r15, r14)
    a.load_in(r4, r1)  # n_lits
    a.movi(r2, M_NLITS); a.store_mem(r2, r4)
    a.add_carry(r1, r5, r1, r15, r14)

    a.movi(r2, M_TRL_LEN); a.store_mem(r2, r14)
    a.movi(r2, M_CONFLICT); a.store_mem(r2, r14)
    a.movi(r2, M_VAL_BASE); a.load_mem(r8, r2)
    a.movi(r2, M_TRL_BASE); a.load_mem(r9, r2)
    a.movi(r5, 0)
    a.label("assm_lp")
    a.lt(r6, r5, r4); a.bit_xor(r6, r6, r15); a.br_if(r6, "assm_done")
    a.add_carry(r6, r7, r1, r5, r14); a.load_in(r6, r6)
    a.bit_xor(r7, r6, r15)
    a.add_carry(r10, r11, r8, r6, r14); a.load_mem(r10, r10)
    a.br_if(r10, "assm_conf")
    a.add_carry(r10, r11, r8, r7, r14); a.load_mem(r11, r10)
    a.br_if(r11, "assm_nx")
    a.store_mem(r10, r15)
    a.movi(r2, M_TRL_LEN); a.load_mem(r11, r2)
    a.add_carry(r12, r13, r9, r11, r14); a.store_mem(r12, r7)
    a.add_carry(r11, r13, r11, r15, r14); a.store_mem(r2, r11)
    a.br_if(r15, "assm_nx")
    a.label("assm_conf")
    a.movi(r2, M_CONFLICT); a.store_mem(r2, r15)
    a.label("assm_nx")
    a.add_carry(r5, r7, r5, r15, r14); a.br_if(r15, "assm_lp")

    a.label("assm_done")
    a.movi(r2, M_LOOP_I); a.store_mem(r2, r1)
    a.add_carry(r1, r5, r1, r4, r14)
    a.load_in(r4, r1)  # n_hints
    a.movi(r2, M_NHINTS); a.store_mem(r2, r4)
    a.add_carry(r1, r5, r1, r15, r14)
    a.movi(r2, M_LOOP_J); a.store_mem(r2, r1)
    a.add_carry(r5, r6, r1, r4, r14)
    a.movi(r2, M_STEP_PTR); a.store_mem(r2, r5)

    a.movi(r2, M_H_IDX); a.store_mem(r2, r14)
    a.label("hint_lp")
    a.movi(r2, M_CONFLICT); a.load_mem(r3, r2); a.br_if(r3, "hint_done")
    a.movi(r2, M_H_IDX); a.load_mem(r1, r2)
    a.movi(r2, M_NHINTS); a.load_mem(r3, r2)
    a.lt(r4, r1, r3); a.bit_xor(r4, r4, r15); a.br_if(r4, "reject")
    a.movi(r2, M_LOOP_J); a.load_mem(r4, r2)
    a.add_carry(r4, r5, r4, r1, r14); a.load_in(r4, r4)
    a.movi(r2, M_MAX_CID); a.load_mem(r5, r2); a.lt(r6, r5, r4); a.br_if(r6, "reject")
    a.movi(r2, M_DIR_BASE); a.load_mem(r5, r2)
    a.add_carry(r5, r6, r5, r4, r14); a.load_mem(r5, r5)
    a.eq(r6, r5, r14); a.br_if(r6, "reject")
    a.movi(r6, 32); a.shr(r7, r5, r6)
    a.movi(r6, MASK32); a.bit_and(r5, r5, r6)

    a.movi(r2, M_VAL_BASE); a.load_mem(r8, r2)
    a.movi(r6, 0)
    a.movi(r9, 0)
    a.movi(r10, 0)
    a.label("cl_scan")
    a.lt(r11, r6, r5); a.bit_xor(r11, r11, r15); a.br_if(r11, "cl_scan_done")
    a.add_carry(r11, r12, r7, r6, r14); a.load_mem(r11, r11)
    a.add_carry(r12, r13, r8, r11, r14); a.load_mem(r12, r12)
    a.br_if(r12, "hint_next")
    a.bit_xor(r12, r11, r15)
    a.add_carry(r12, r13, r8, r12, r14); a.load_mem(r12, r12)
    a.br_if(r12, "cl_nx")
    a.eq(r12, r9, r15)
    a.eq(r13, r11, r10)
    a.bit_and(r12, r12, r13)
    a.br_if(r12, "cl_nx")
    a.add_carry(r9, r12, r9, r15, r14)
    a.add_carry(r10, r12, r11, r14, r14)
    a.label("cl_nx")
    a.add_carry(r6, r12, r6, r15, r14); a.br_if(r15, "cl_scan")

    a.label("cl_scan_done")
    a.eq(r11, r9, r14); a.br_if(r11, "set_conf")
    a.eq(r11, r9, r15); a.bit_xor(r11, r11, r15); a.br_if(r11, "reject")
    a.add_carry(r11, r12, r8, r10, r14); a.store_mem(r11, r15)
    a.movi(r2, M_TRL_LEN); a.load_mem(r11, r2)
    a.movi(r3, M_TRL_BASE); a.load_mem(r12, r3)
    a.add_carry(r12, r13, r12, r11, r14); a.store_mem(r12, r10)
    a.add_carry(r11, r13, r11, r15, r14); a.store_mem(r2, r11)
    a.label("hint_next")
    a.movi(r2, M_H_IDX); a.load_mem(r1, r2); a.add_carry(r1, r3, r1, r15, r14); a.store_mem(r2, r1)
    a.br_if(r15, "hint_lp")

    a.label("set_conf")
    a.movi(r2, M_CONFLICT); a.store_mem(r2, r15)

    a.label("hint_done")
    a.movi(r2, M_VAL_BASE); a.load_mem(r8, r2)
    a.movi(r2, M_TRL_BASE); a.load_mem(r9, r2)
    a.movi(r2, M_TRL_LEN); a.load_mem(r4, r2)
    a.movi(r5, 0)
    a.label("undo_lp")
    a.lt(r6, r5, r4); a.bit_xor(r6, r6, r15); a.br_if(r6, "undo_done")
    a.add_carry(r6, r7, r9, r5, r14); a.load_mem(r6, r6)
    a.add_carry(r6, r7, r8, r6, r14); a.store_mem(r6, r14)
    a.add_carry(r5, r7, r5, r15, r14); a.br_if(r15, "undo_lp")

    a.label("undo_done")
    a.movi(r2, M_NLITS); a.load_mem(r4, r2)
    a.eq(r5, r4, r14); a.br_if(r5, "accept")

    a.movi(r2, M_POOL_PTR); a.load_mem(r11, r2)
    a.movi(r10, 32); a.shl(r10, r11, r10); a.bit_or(r10, r10, r4)
    a.movi(r2, M_NCID); a.load_mem(r6, r2)
    a.movi(r2, M_DIR_BASE); a.load_mem(r9, r2)
    a.add_carry(r9, r7, r9, r6, r14); a.store_mem(r9, r10)
    a.movi(r2, M_LOOP_I); a.load_mem(r1, r2)
    a.movi(r5, 0)
    a.label("st_cl_lp")
    a.lt(r6, r5, r4); a.bit_xor(r6, r6, r15); a.br_if(r6, "st_cl_done")
    a.add_carry(r6, r7, r1, r5, r14); a.load_in(r6, r6)
    a.store_mem(r11, r6)
    a.add_carry(r11, r7, r11, r15, r14)
    a.add_carry(r5, r7, r5, r15, r14); a.br_if(r15, "st_cl_lp")
    a.label("st_cl_done")
    a.movi(r2, M_POOL_PTR); a.store_mem(r2, r11)
    a.br_if(r15, "lrat_step")

    a.label("accept")
    a.movi(r0, 1)
    a.halt()

    a.label("reject")
    a.movi(r0, 0)
    a.halt()
    return a.assemble()


_BVLRAT_R5_PROG_CACHE: Optional[Tuple[int, ...]] = None


def certify_bv_lrat_slab(
    slab_path: Path,
    info: Dict[str, Any],
    sat_res: Dict[str, Any],
    thm_name: str,
) -> Dict[str, Any]:
    """Compile END-TO-END ZERO-TRUST `SilVM-0` Tseitin-CNF + LRAT RUP UNSAT `.slab` (`BVLRATR5`)!"""
    global _BVLRAT_R5_PROG_CACHE
    t0 = time.perf_counter_ns()
    if _BVLRAT_R5_PROG_CACHE is None:
        _BVLRAT_R5_PROG_CACHE = assemble_bvlrat_r5_checker()
    prog_w = _BVLRAT_R5_PROG_CACHE

    tgt_id = int(info["tgt_id"])
    width = int(sat_res["proved_width"])
    in_width = int(sat_res["in_width"])
    s_live = int(info["s_live"])
    n_vars = int(sat_res["n_vars"])
    n_orig = int(sat_res["n_orig_clauses"])
    lrat_steps: List[Tuple[int, List[int], List[int]]] = sat_res["lrat_steps"]
    max_cid = n_orig
    lrat_stream: List[int] = []
    tot_derived_lits = 0
    for cid, lits, hints in lrat_steps:
        if cid > max_cid:
            max_cid = cid
        lrat_stream.append(int(cid))
        lrat_stream.append(len(lits))
        lrat_stream.extend(int(x) for x in lits)
        lrat_stream.append(len(hints))
        lrat_stream.extend(int(x) for x in hints)
        tot_derived_lits += len(lits)

    inp_w = [
        MAGIC_BVLRAT_R5,
        tgt_id,
        width,
        in_width,
        s_live,
        int(info["w0"]) & MASK64,
        int(info["w1"]) & MASK64,
        int(info["w2"]) & MASK64,
        int(info["w3"]) & MASK64,
        n_vars,
        max_cid,
        len(lrat_stream),
    ] + lrat_stream

    val_sz = 2 * n_vars + 4
    dir_sz = max_cid + 4
    orig_lits_ub = n_orig * 4 + width + 64
    mem_len = 1760 + val_sz * 2 + dir_sz + orig_lits_ub + tot_derived_lits + 256
    tot_hints = sum(len(h) for (_, _, h) in lrat_steps)
    gas = 500_000 + n_orig * 200 + len(lrat_steps) * 600 + tot_hints * 700 + tot_derived_lits * 160
    if gas > S.MAX_SLAB_VM_STEPS:
        gas = S.MAX_SLAB_VM_STEPS

    slab_path.parent.mkdir(parents=True, exist_ok=True)
    # Negative canary: corrupt final LRAT conflict hint -> MUST be rejected by C99 checker!
    bad_inp = list(inp_w)
    if len(lrat_stream) >= 1:
        bad_inp[-1] = 1 if bad_inp[-1] != 1 else 2
    _check_silvm_canary_rejected_c99(prog_w, bad_inp, mem_len, gas, slab_path.parent, "bvlratr5")

    sb = B.SlabBuilder()
    prog_e = B.word_slice_lit(prog_w)
    inp_e = B.word_slice_lit(inp_w)
    st0_e = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(0)] * 16, B.slice_zero(B.w64_lit(mem_len)))
    sf = B.silvm_exec(prog_e, inp_e, st0_e, B.w64_lit(gas))
    sb.add_thm(
        L.and_f(B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)), B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1))),
        L.pair_f(
            B.idf(B.w64(), B.vm_status(sf), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        ),
        name=thm_name,
    )
    built = sb.build()
    atomic_write_bytes(slab_path, built.slab_bytes)
    ccx = verify_opposite_ccx_with_tamper(slab_path, built.zone_a_len)
    return {
        "kind": "BV_LRAT_R5_MOD_A_SLAB",
        "thm_name": thm_name,
        "tgt_id": tgt_id,
        "target_name": str(BV_TARGET_SPECS[tgt_id]["name"]),
        "s_live": s_live,
        "proved_width": width,
        "in_width": in_width,
        "n_vars": n_vars,
        "n_orig_clauses": n_orig,
        "lrat_steps": len(lrat_steps),
        "slab_name": slab_path.name,
        "slab_bytes": len(built.slab_bytes),
        "slab_blake3": verify_v3.blake3_hash(built.slab_bytes).hex(),
        "zone_a_bytes": built.zone_a_len,
        "merkle_root": built.content_merkle_root.hex(),
        "vm_steps": ccx["vm_steps"],
        "r_n": ccx["r_n"],
        "ccx_a": ccx["ccx_a"],
        "ccx_b": ccx["ccx_b"],
        "parity_ok": ccx["parity_ok"],
        "tamper_rejected": ccx["tamper_rejected"],
        "siv3_pp_text": run_siv3_pp_text(slab_path),
        "wall_ns": time.perf_counter_ns() - t0,
    }
