r"""Phase 3C Infinite Witness Foundry & Exact Algebra Engines (`units/infinite/`).

Clean-Sheet Master Plan v3.4 (`2LTT-Silicon` x `SILICON-GENESIS`, Phase 3 Wave 2).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, zero `sorry`,
zero `flint`/`sympy` imports).

Provides shared Ring-2 opposite-CCX (`siv3_check_gcc_o2.exe == siv3.exe`) helpers and
canonical `SilVM-0` Module-A `Spec` / `Spec(bad) -> Empty` slab emitters with guaranteed
`dead_slices == 0` (every `WORD_SLICE_LIT` transitively DAG-reachable from verified item roots).
"""

from __future__ import annotations

import ctypes
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from bench import mod_a_lib as L  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
FOUNDRY_OUT_DIR: Path = Path(r"E:\math-big-bang-v2\phase3c_foundry")
HSACO_MACE4_TIER1: Path = Path(r"E:\math-big-bang-v2\hsaco\bb3_mace4_tier1.hsaco")

MASK64: int = (1 << 64) - 1

# Frozen Phase-3C Foundry WordSlice Magic Headers (ASCII-mnemonic LE u64)
MAGIC_FMOD: int = 0x464D4F4456333031   # "FMODV301" - Finite-Model Countermodel
MAGIC_BS23: int = 0x4253323356333031   # "BS23V301" - Baumslag-Solitar BS(2,3) Britton
MAGIC_H4PC: int = 0x4834504356333031   # "H4PCV301" - Higman H_4 Power Circuit
MAGIC_SIGM1: int = 0x5349474D31563331  # "SIGM1V31" - Sigma_1^0 Refuter & CRDT Admission
MAGIC_SNF: int = 0x534E465633303130    # "SNFV3010" - Unimodular Smith Normal Form
MAGIC_GROEB: int = 0x47524F4542563331  # "GROEBV31" - Exact Groebner / Nullstellensatz

_OK_LINE_RE = re.compile(r"^OK ([0-9a-f]{64}) (\d+) (\d+)$")


def i64_to_u64(v: int) -> int:
    """Pack signed integer into 64-bit two's complement unsigned word."""
    return int(v) & MASK64


def u64_to_i64(w: int) -> int:
    """Decode 64-bit two's complement unsigned word into Python signed int."""
    u = int(w) & MASK64
    return u - (1 << 64) if (u & (1 << 63)) else u


def int_to_i256_limbs(v: int) -> Tuple[int, int, int, int]:
    """Encode signed Python int in [-2^255, 2^255 - 1] to 4 LE u64 two's-complement limbs."""
    lo_bound = -(1 << 255)
    hi_bound = (1 << 255) - 1
    if not (lo_bound <= v <= hi_bound):
        raise ValueError(f"Integer overflows signed 256-bit range: {v}")
    u = v & ((1 << 256) - 1)
    return (
        u & MASK64,
        (u >> 64) & MASK64,
        (u >> 128) & MASK64,
        (u >> 192) & MASK64,
    )


def i256_limbs_to_int(limbs: Sequence[int]) -> int:
    """Decode 4 LE u64 two's-complement limbs to signed Python int."""
    if len(limbs) != 4:
        raise ValueError(f"Expected 4 limbs, got {len(limbs)}")
    u = (
        (int(limbs[0]) & MASK64)
        | ((int(limbs[1]) & MASK64) << 64)
        | ((int(limbs[2]) & MASK64) << 128)
        | ((int(limbs[3]) & MASK64) << 192)
    )
    if u & (1 << 255):
        return u - (1 << 256)
    return u


def discover_l3_ccx_masks() -> Tuple[int, int]:
    """Dynamically discover two distinct L3 CCX affinity masks on Windows."""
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


def verify_slab_opposite_ccx(slab_path: Path) -> Dict[str, Any]:
    """Run opposite-CCX C99 (`siv3_check_gcc_o2.exe`) == Rust (`siv3.exe`) Ring-2 parity check."""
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
    ok = pa.returncode == 0 and pb.returncode == 0 and ma is not None and mb is not None and sa == sb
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


def add_silvm_spec_item(
    sb: B.SlabBuilder,
    pr: L.ModAPrelude,
    prog_words: Sequence[int],
    inp_words: Sequence[int],
    mem_size: int,
    gas: int,
    *,
    expect_accept: bool,
    thm_name: str,
) -> int:
    """Emit formal Module-A `Spec(inp, gas)` DEF + Ring-2 theorem (positive OR `Pi (_ : Spec), Empty`).

    Every `WORD_SLICE_LIT` (`prog`, `inp`, initial `mem`) is strictly DAG-bound to the verified
    theorem root, guaranteeing `dead_slices == 0` under transitive DAG reachability inspection.
    """
    prog_e = B.word_slice_lit(prog_words)
    inp_e = B.word_slice_lit(inp_words)
    st0 = B.mk_ground_vm_state(mem_words=(0,) * mem_size)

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
                )(B.silvm_exec(prog_e, inp, st0, g)),
            ),
        ),
    )

    spec_app = B.app(B.const(spec_def), inp_e, B.w64_lit(gas))
    if expect_accept:
        sf_c = B.silvm_exec(prog_e, inp_e, st0, B.w64_lit(gas))
        pf = L.pair_f(
            B.idf(B.w64(), B.vm_status(sf_c), B.w64_lit(1)),
            B.idf(B.w64(), B.vm_reg(0, sf_c), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
            B.refl_f(B.w64(), B.w64_lit(1)),
        )
        return sb.add_thm(spec_app, pf, name=thm_name)
    neg_ty = B.arrow(spec_app, B.empty())
    neg_pf = B.lam(
        "h_bad",
        spec_app,
        lambda h_bad: pr.w64_lit_ne(0, 1, B.snd(h_bad)),
    )
    return sb.add_thm(neg_ty, neg_pf, name=thm_name)


def build_and_verify_silvm_slab(
    out_path: Path,
    prog_words: Sequence[int],
    inp_words: Sequence[int],
    mem_size: int,
    gas: int,
    *,
    expect_accept: bool,
    thm_name: str,
) -> Dict[str, Any]:
    """Assemble, pre-check in Python `SilVM-0`, emit `.slab`, and verify opposite-CCX Ring-2 parity."""
    st_ref, steps_ref = S.silvm_exec(
        prog_words,
        inp_words,
        S.make_initial_state(mem_words=(0,) * mem_size),
        gas,
    )
    expected_r0 = 1 if expect_accept else 0
    assert st_ref.status == S.STATUS_HALT_OK and st_ref.regs[0] == expected_r0, (
        f"SilVM-0 pre-check failed for {thm_name}: status={st_ref.status}, "
        f"r0={st_ref.regs[0]} != expected {expected_r0} (steps={steps_ref})"
    )
    sb = B.SlabBuilder()
    pr = L.ModAPrelude(sb, include_intz=False)
    add_silvm_spec_item(
        sb,
        pr,
        prog_words,
        inp_words,
        mem_size,
        gas,
        expect_accept=expect_accept,
        thm_name=thm_name,
    )
    built = sb.build()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(built.slab_bytes)
    par = verify_slab_opposite_ccx(out_path)
    assert par["ok"], f"Opposite-CCX Ring-2 parity FAILED for {out_path.name}: {par}"
    return {
        "name": thm_name,
        "slab_path": str(out_path),
        "slab_file": out_path.name,
        "expect_accept": expect_accept,
        "syntactic_pi_to_empty": not expect_accept,
        "merkle_root": built.content_merkle_root.hex(),
        "r_n": par["r_n"],
        "units": par["units"],
        "vm_steps": par["vm_steps"],
        "vm_steps_ref": steps_ref,
        "zone_a_len": built.zone_a_len,
        "prog_words": len(prog_words),
        "inp_words": len(inp_words),
        "axiom_mask": 0,
        "slab_caps": 0,
    }


# ---------------------------------------------------------------------------
# Shared Overflow-Safe Signed 128-Bit `SilVM-0` Macro Helpers
# ---------------------------------------------------------------------------

def emit_store_mem_const(a: S.SilVMAssembler, addr: int, val_reg: str, addr_reg: str) -> None:
    a.movi(addr_reg, addr)
    a.store_mem(addr_reg, val_reg)


def emit_load_mem_const(a: S.SilVMAssembler, dst_reg: str, addr: int, addr_reg: str) -> None:
    a.movi(addr_reg, addr)
    a.load_mem(dst_reg, addr_reg)


def emit_check_signed_bound(
    a: S.SilVMAssembler,
    r_val: str,
    bound: int,
    r_t1: str,
    r_t2: str,
    r_t3: str,
    r_zero: str,
    reject_label: str,
) -> None:
    """Reject if signed two's-complement `r_val` does not satisfy `-bound <= r_val <= +bound`."""
    a.mov64(r_t1, bound, r_t2)
    a.add_carry(r_t1, r_t2, r_val, r_t1, r_zero)
    a.mov64(r_t2, (bound << 1) + 1, r_t3)
    a.lt(r_t1, r_t1, r_t2)
    a.movi(r_t2, 1)
    a.bit_xor(r_t1, r_t1, r_t2)
    a.br_if(r_t1, reject_label)


def emit_smul64_to_128(
    a: S.SilVMAssembler,
    r_a: str,
    r_b: str,
    r_lo: str,
    r_hi: str,
    r_t1: str,
    r_t2: str,
    r_t3: str,
    r_t4: str,
    r_zero: str,
) -> None:
    """Exact signed 64x64 -> signed 128-bit `(r_lo, r_hi)` using `mul_wide` + 128-bit negation."""
    a.movi(r_t1, 63)
    a.shr(r_t2, r_a, r_t1)              # sa
    a.sub_borrow(r_t3, r_t4, r_zero, r_a, r_zero)
    a.cmov(r_t3, r_t2, r_t3, r_a)       # ua = |a|
    a.shr(r_t4, r_b, r_t1)              # sb
    a.bit_xor(r_t2, r_t2, r_t4)         # neg = sa ^ sb
    a.sub_borrow(r_t1, r_lo, r_zero, r_b, r_zero)
    a.cmov(r_t1, r_t4, r_t1, r_b)       # ub = |b|
    a.mul_wide(r_lo, r_hi, r_t3, r_t1)  # unsigned |a| * |b|
    # Negate 128-bit (r_lo, r_hi) if neg != 0
    a.sub_borrow(r_t3, r_t4, r_zero, r_lo, r_zero)
    a.sub_borrow(r_t1, r_t4, r_zero, r_hi, r_t4)
    a.cmov(r_lo, r_t2, r_t3, r_lo)
    a.cmov(r_hi, r_t2, r_t1, r_hi)
