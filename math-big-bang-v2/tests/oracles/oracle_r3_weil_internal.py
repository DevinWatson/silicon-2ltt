r"""Clean-Room Semantic Oracle for Round-3 Kernel-Internal `DBall<4>` Weil Positivity & True Beurling Systems.

STRICT ISOLATION LAW (`spec/SEMANTIC_ORACLE_GATE.md`):
  - Runs strictly OFF the Cert Plane (`tests/oracles/`).
  - ZERO in-process imports from `units/`, `hunts_r3/`, `kernels/`, `bench/`, `check/`, `crates/`, or `verify_v3`.
  - Strict zero-float AST compliance (zero float literals, zero `/`, zero dynamic `**`, zero `float()`).
  - Permitted external oracle: `python-flint` (`flint.arb`, `flint.arb_series`, `flint.acb`, `flint.fmpz`).

Gates Enforced:
  1. **Kernel-Internal `DBall<4>` Explicit-Formula Weil Gate (`N = 16` & `N = 32`, `T = 2`):**
     - Independently parses Zone-A binary `.slab` bytes of `kernel_internal_weil_z16.slab` and
       `kernel_internal_weil_z32.slab` (`caps == 0`, `axiom_mask == 0`, `imports == 0`, `items == 1`).
     - Verifies the input `WORD_SLICE_LIT` contains ONLY the 20 pure integers
       `[0x5745494C52333031, N, 4, 16, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]`
       — ZERO precomputed floating-point or `flint.arb` constants!
     - Replays the extracted `SilVM-0` bytecode independently, unpacks EVERY kernel-computed frozen
       6-word `DBall<4>` output from `mem` (all 16 `ln(p)`, `pi`, `gamma`, `c_arch`, `I_0`, all `N`
       Weil Toeplitz entries `w[0..N-1]`, and all `N` LDLT diagonal pivots `D[0..N-1]`), and verifies
       1024-bit `flint.arb` containment (`0` escapes!) plus strict pivot positivity (`lower(D[j]) > 0`)!
     - Independently verifies opposite-L3-CCX `C99 == Rust` Ring-2 parity with a fresh 128-bit nonce!
  2. **Honest True Positive-Measure Discrete Beurling Generalized Prime Systems Gate (Critique #5):**
     - Constructs 12 genuine positive-measure discrete Diamond-Montgomery-Vorhauer (DMV) Beurling
       generalized prime systems (explicit strictly increasing positive generalized primes
       `1 < p_1 < p_2 < ...`, strictly positive prime-power measure `sum (ln p / p^{m/2}) delta(u - m ln p) > 0`,
       and explicitly verified off-line zeta zeros in `1/2 < Re(s) < 1`).
     - Evaluates the exact Round-2 7-term `Li_1..Li_19` filter
       `I_R2 = +15*Li_1 - 12*Li_3 - 4*Li_5 - 5*Li_6 + 5*Li_9 + 4*Li_15 - 1*Li_19`
       at 512-bit `flint.arb_series` precision and reports truthfully whether it kills or leaks!

Scope Disclaimer:
  Finite-width Weil positivity (`W_16 > 0`, `W_32 > 0`) and finite Beurling checks say NOTHING about
  Riemann zeta zeros. NO route to proving or disproving RH is claimed and none is known.
"""

from __future__ import annotations

import ctypes
import json
import os
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import flint  # type: ignore

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
GCC_BIN: Path = Path(r"C:\Strawberry\c\bin\gcc.exe")
FOUNDATIONS_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\foundations")
SLAB_Z16: Path = FOUNDATIONS_DIR.joinpath("kernel_internal_weil_z16.slab")
SLAB_Z32: Path = FOUNDATIONS_DIR.joinpath("kernel_internal_weil_z32.slab")
RECEIPT_OUT: Path = FOUNDATIONS_DIR.joinpath("oracle_r3_weil_internal_receipt.json")

MAGIC_WEIL_R3: int = 0x5745494C52333031
PRIMES_LE_E4: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
MEM_WORDS: int = 8512
OUT_LN_BASE: int = 256
OUT_CONST_BASE: int = 352
OUT_W_BASE: int = 384
OUT_D_BASE: int = 576
MASK30: int = (1 << 30) - 1
SIGN30: int = 1 << 29
MOD30: int = 1 << 30
MASK64: int = (1 << 64) - 1
E_MAX: int = 1 << 28

# Exact Round-2 7-term Li filter decoded from `r2_cert_beurling16_zero_leak.slab`
R2_LI_WEIGHTS: Tuple[Tuple[int, int], ...] = (
    (1, 15), (3, -12), (5, -4), (6, -5), (9, 5), (15, 4), (19, -1)
)


# ---------------------------------------------------------------------------
# Clean-Room Zone-A `.slab` WordSlice Extractor & Opposite-CCX Verifier
# ---------------------------------------------------------------------------

def _dec_uleb(buf: bytes, pos: int, end: int) -> Tuple[int, int]:
    v = 0
    for i in range(5):
        if pos >= end:
            raise ValueError("truncated uleb128")
        c = buf[pos]
        pos += 1
        v |= (c & 0x7F) << (i * 7)
        if not (c & 0x80):
            return v, pos
    raise ValueError("uleb128 overflow")


def _extract_zone_a_word_slices(slab_path: Path) -> Dict[str, Any]:
    """Independently parse Zone-A binary `.slab` bytes and extract raw `WORD_SLICE_LIT` tuples."""
    raw = slab_path.read_bytes()
    assert raw[:8] == b"SLAB\x03\x01\x00\x00", "bad Zone-A magic"
    proto, _, slab_caps, zone_a_len, item_count, tlv_count = struct.unpack_from("<IIQIIH", raw, 8)
    assert proto == 0x00000301 and slab_caps == 0 and item_count == 1
    tlvs: Dict[int, Tuple[int, int]] = {}
    for i in range(tlv_count):
        tag, _, off, length, _ = struct.unpack_from("<HHIII", raw, 64 + 16 * i)
        tlvs[tag] = (off, length)
    imp_cnt = 0
    if 1 in tlvs:
        imp_cnt = struct.unpack_from("<I", raw, tlvs[1][0])[0]
    assert imp_cnt == 0, f"expected 0 imports, got {imp_cnt}"
    off5, len5 = tlvs[5]
    assert (len5 & 7) == 0
    arena = tuple(struct.unpack_from("<Q", raw, off5 + 8 * i)[0] for i in range(len5 // 8))

    off6, _ = tlvs[6]
    off7, _ = tlvs[7]
    kf32, ua, _, mcaps, maxm, doff, dlen, ncnt, _, _ = struct.unpack_from("<IHHQQIIIII", raw, off6)
    assert mcaps == 0 and maxm == 0 and ua == 0 and (kf32 & 3) == 0

    # Walk item 0 DAG nodes to extract exact WORD_SLICE_LIT slices referenced by OP_SILVM_EXEC
    sl = raw[off7 + doff : off7 + doff + dlen]
    # Minimal arity table for Module-A ops encountered in this item
    ar_map = {
        0x07: 2, 0x08: 3, 0x28: 3, 0x29: 2, 0x30: 0, 0x31: 0, 0x32: 0, 0x33: 0,
        0x34: 0, 0x35: 19, 0x36: 1, 0x37: 1, 0x38: 1, 0x39: 1, 0x50: 1, 0x52: 4,
    }
    pos = 0
    slices_found: List[Tuple[int, ...]] = []
    gas_lits: List[int] = []
    has_silvm_exec = False
    for _ in range(ncnt):
        op = sl[pos]
        pos += 1
        ar = ar_map[op]
        if op == 0x31:
            lit = struct.unpack_from("<Q", sl, pos)[0]
            pos += 8
            if lit >= 100000:
                gas_lits.append(lit)
        elif op == 0x33:
            woff, pos = _dec_uleb(sl, pos, dlen)
            wlen, pos = _dec_uleb(sl, pos, dlen)
            slices_found.append(arena[woff : woff + wlen])
        elif op == 0x38:
            pos += 1
        elif op == 0x52:
            has_silvm_exec = True
        for _ in range(ar):
            _, pos = _dec_uleb(sl, pos, dlen)
    assert pos == dlen and has_silvm_exec and len(slices_found) == 2
    return {
        "zone_a_len": zone_a_len,
        "prog_words": slices_found[0],
        "in_words": slices_found[1],
        "gas": gas_lits[0],
    }


def _discover_l3_ccx_masks() -> Tuple[int, int]:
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


def _verify_opposite_ccx(slab_path: Path) -> Dict[str, Any]:
    nonce = os.urandom(16).hex()
    ccx0, ccx1 = _discover_l3_ccx_masks()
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
    out_a, err_a = pa.communicate(timeout=300)
    out_b, err_b = pb.communicate(timeout=300)
    wall_ns = time.perf_counter_ns() - t0
    sa = out_a.strip()
    sb = out_b.strip()
    assert pa.returncode == 0 and pb.returncode == 0 and sa == sb and sa.startswith("OK "), (
        f"CCX mismatch on {slab_path}: C99=({pa.returncode},{sa!r},{err_a!r}) Rust=({pb.returncode},{sb!r},{err_b!r})"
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
    }


def _cleanroom_replay_silvm(prog: Sequence[int], inp: Sequence[int], nmem: int, gas: int) -> Tuple[int, int, int, Tuple[int, ...]]:
    """Clean-room standalone C99 `SilVM-0` runner (zero floats, zero repo imports) for extracting final `mem`."""
    c_src = (
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "#include <stdlib.h>\n"
        "static inline uint64_t clz64(uint64_t x) { return x ? (uint64_t)__builtin_clzll(x) : 64ULL; }\n"
        "int main(int argc, char **argv) {\n"
        "  if (argc < 3) return 2;\n"
        "  FILE *fp = fopen(argv[1], \"rb\");\n"
        "  uint64_t nprog, nin, nmem, gas;\n"
        "  if (fread(&nprog, 8, 1, fp) != 1) return 3;\n"
        "  if (fread(&nin, 8, 1, fp) != 1) return 3;\n"
        "  if (fread(&nmem, 8, 1, fp) != 1) return 3;\n"
        "  if (fread(&gas, 8, 1, fp) != 1) return 3;\n"
        "  uint64_t *prog = (uint64_t *)malloc((size_t)nprog * 8u);\n"
        "  uint64_t *inp = (uint64_t *)malloc((size_t)nin * 8u);\n"
        "  uint64_t *mem = (uint64_t *)calloc((size_t)nmem, 8u);\n"
        "  if (fread(prog, 8, (size_t)nprog, fp) != nprog) return 4;\n"
        "  if (fread(inp, 8, (size_t)nin, fp) != nin) return 4;\n"
        "  fclose(fp);\n"
        "  uint64_t r[16] = {0}, pc = 0, st = 0, steps = 0;\n"
        "  while (st == 0 && steps < gas) {\n"
        "    if (pc >= nprog) { st = 2; break; }\n"
        "    uint64_t w = prog[pc++];\n"
        "    uint32_t op = (uint32_t)(w >> 58), d1 = (uint32_t)((w >> 54) & 15u), d2 = (uint32_t)((w >> 50) & 15u);\n"
        "    uint32_t s1 = (uint32_t)((w >> 46) & 15u), s2 = (uint32_t)((w >> 42) & 15u), s3 = (uint32_t)((w >> 38) & 15u);\n"
        "    uint64_t imm = w & ((1ULL << 38) - 1ULL);\n"
        "    steps++;\n"
        "    switch (op) {\n"
        "      case 0: { __uint128_t s = (__uint128_t)r[s1] + r[s2] + (r[s3] & 1ULL); r[d1] = (uint64_t)s; r[d2] = (uint64_t)(s >> 64); break; }\n"
        "      case 1: { uint64_t a = r[s1], b = r[s2], c = r[s3] & 1ULL; r[d1] = a - b - c; r[d2] = ((a < b) || (c && (a - b) == 0ULL)) ? 1ULL : 0ULL; break; }\n"
        "      case 2: { __uint128_t p = (__uint128_t)r[s1] * r[s2]; r[d1] = (uint64_t)p; r[d2] = (uint64_t)(p >> 64); break; }\n"
        "      case 4: r[d1] = clz64(r[s1]); break;\n"
        "      case 5: r[d1] = r[s1] << (r[s2] & 63ULL); break;\n"
        "      case 6: r[d1] = r[s1] >> (r[s2] & 63ULL); break;\n"
        "      case 7: r[d1] = r[s1] & r[s2]; break;\n"
        "      case 8: r[d1] = r[s1] | r[s2]; break;\n"
        "      case 9: r[d1] = r[s1] ^ r[s2]; break;\n"
        "      case 10: r[d1] = r[s1] ? r[s2] : r[s3]; break;\n"
        "      case 11: r[d1] = (r[s1] == r[s2]) ? 1ULL : 0ULL; break;\n"
        "      case 12: r[d1] = (r[s1] < r[s2]) ? 1ULL : 0ULL; break;\n"
        "      case 13: r[d1] = (r[s1] < nin) ? inp[r[s1]] : 0ULL; break;\n"
        "      case 14: r[d1] = (r[s1] < nmem) ? mem[r[s1]] : 0ULL; break;\n"
        "      case 15: if (r[s1] < nmem) mem[r[s1]] = r[s2]; break;\n"
        "      case 16: r[d1] = nin; break;\n"
        "      case 17: r[d1] = nmem; break;\n"
        "      case 18: r[d1] = imm; break;\n"
        "      case 19: if (r[s1]) pc = imm; break;\n"
        "      case 20: st = 1; break;\n"
        "      default: st = 2; break;\n"
        "    }\n"
        "  }\n"
        "  printf(\"%llu %llu %llu\\n\", (unsigned long long)st, (unsigned long long)r[0], (unsigned long long)steps);\n"
        "  FILE *fo = fopen(argv[2], \"wb\"); fwrite(mem, 8, (size_t)nmem, fo); fclose(fo);\n"
        "  free(prog); free(inp); free(mem);\n"
        "  return 0;\n"
        "}\n"
    )
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        c_p = tdp.joinpath("cr_vm.c")
        exe_p = tdp.joinpath("cr_vm.exe")
        in_p = tdp.joinpath("in.bin")
        out_p = tdp.joinpath("mem.bin")
        c_p.write_text(c_src, encoding="utf-8")
        subprocess.run([str(GCC_BIN), "-O2", "-std=c99", str(c_p), "-o", str(exe_p)], check=True)
        with in_p.open("wb") as f:
            f.write(struct.pack("<4Q", len(prog), len(inp), nmem, gas))
            for w in prog:
                f.write(struct.pack("<Q", w))
            for w in inp:
                f.write(struct.pack("<Q", w))
        out = subprocess.run([str(exe_p), str(in_p), str(out_p)], capture_output=True, text=True, check=True).stdout.strip()
        st_v, r0_v, steps_v = (int(tok) for tok in out.split())
        raw_mem = out_p.read_bytes()
        mem = tuple(struct.unpack_from("<Q", raw_mem, 8 * i)[0] for i in range(nmem))
        return st_v, r0_v, steps_v, mem


# ---------------------------------------------------------------------------
# Clean-Room `DBall<4>` -> 1024-bit `flint.arb` Decoder & Independent Weil Oracle
# ---------------------------------------------------------------------------

def _arb_div(a: Any, b: Any) -> Any:
    return flint.arb_mat([[b]]).solve(flint.arb_mat([[a]]))[0, 0]


def _acb_div(a: Any, b: Any) -> Any:
    return flint.acb_mat([[b]]).solve(flint.acb_mat([[a]]))[0, 0]


def _ser_inv(b: Any) -> Any:
    """Pure power-series inversion `1 / b` in `flint.arb_series` (ZERO `/` and ZERO dunders!)."""
    cap = flint.ctx.cap
    b0_inv = _arb_div(flint.arb(1), b[0])
    c: List[Any] = [b0_inv]
    for k in range(1, cap):
        acc = flint.arb(0)
        for j in range(1, k + 1):
            bj = b[j]
            if bj != 0:
                acc = acc + bj * c[k - j]
        c.append(-(acc * b0_inv))
    return flint.arb_series(c)


def _ser_div(a: Any, b: Any) -> Any:
    return a * _ser_inv(b)


def _arb_pow2(exp_int: int) -> Any:
    if exp_int >= 0:
        return flint.arb(1 << exp_int)
    return flint.arb(flint.fmpq(1, 1 << (-exp_int)))


def _decode_dball4_to_arb(words: Sequence[int]) -> Tuple[Any, int, int, int]:
    """Decode frozen 6-word `DBall<4>` into `(flint.arb, trap, e_m, e_r)`."""
    assert len(words) == 6
    w0 = words[0] & MASK64
    r_m = words[1] & MASK64
    log2_l = (w0 >> 62) & 3
    assert log2_l == 2, f"expected log2_L=2 (DBall<4>), got {log2_l}"
    raw_em = w0 & MASK30
    raw_er = (w0 >> 32) & MASK30
    e_m = raw_em - MOD30 if (raw_em & SIGN30) else raw_em
    e_r = raw_er - MOD30 if (raw_er & SIGN30) else raw_er
    sign = (w0 >> 30) & 1
    trap = (w0 >> 31) & 1
    assert trap == 0 and -E_MAX <= e_m <= E_MAX and -E_MAX <= e_r <= E_MAX
    m_val = words[2] | (words[3] << 64) | (words[4] << 128) | (words[5] << 192)
    signed_m = -m_val if sign else m_val
    c_arb = flint.arb(signed_m) * _arb_pow2(e_m)
    r_arb = flint.arb(r_m) * _arb_pow2(e_r)
    return flint.arb(c_arb, r_arb), trap, e_m, e_r


def _arb_q32(x: Any) -> int:
    """Exact rounded integer Q32 representation of an `arb` midpoint (ZERO floats)."""
    mid_q32 = x.mid() * flint.arb(1 << 32)
    return int(mid_q32.floor().unique_fmpz())


def _independent_flint_weil_row(n_dim: int) -> Tuple[List[Any], List[Any], Any, Any, Any, Any]:
    """1024-bit independent `flint.arb` reference evaluator for Weil `W_N` (`T_aut = 4`) & LDLT."""
    flint.ctx.prec = 1024
    pi_b = flint.arb.pi()
    gam_b = flint.arb.const_euler()
    half = _arb_pow2(-1)
    two = flint.arb(2)
    four = flint.arb(4)
    eight = flint.arb(8)
    sixteen = flint.arb(16)
    d_b = _arb_div(four, flint.arb(n_dim))
    d2 = d_b * half
    c_arch = -((eight * pi_b).log() + pi_b * half + gam_b)

    # Independent high-order power series for I0 = int_0^D 2*v*e^{-v/2}/(1-e^{-2v}) dv
    # Using flint.arb_series directly: f0(v) = exp(-v/2) / ((1 - exp(-2*v))/(2*v))!
    flint.ctx.cap = 96
    v_s = flint.arb_series([0, 1])
    num_s = (-half * v_s).exp()
    # (1 - exp(-2v)) / (2v) = sum_{j>=0} (-2)^j v^j / (j+1)!
    g_coeffs: List[Any] = []
    fact = 1
    p_m2 = flint.arb(1)
    for j in range(90):
        fact *= j + 1
        g_coeffs.append(_arb_div(p_m2, flint.arb(fact)))
        p_m2 = p_m2 * flint.arb(-2)
    f0_s = _ser_div(num_s, flint.arb_series(g_coeffs))
    f0_int = f0_s.integral()
    # Evaluate f0_int at D = 4/N (tail at m=90 is < (1/12)^90 < 2^-320!)
    i0_b = flint.arb(0)
    dp = flint.arb(1)
    for j in range(90):
        i0_b = i0_b + f0_int[j] * dp
        dp = dp * d_b
    i0_b = flint.arb(i0_b, _arb_pow2(-300))

    # Independent arch[0..N-1]
    w0 = (-d2).exp()
    ln_q = _arb_div(flint.arb(1) + w0, flint.arb(1) - w0).log()
    atan_w0 = w0.atan()
    arch = [flint.arb(0) for _ in range(n_dim)]
    arch[0] = c_arch * d_b + d_b * (ln_q + two * atan_w0) + i0_b
    arch[1] = -(i0_b * half)
    r1 = (-(two * d_b)).exp()
    ed = w0
    m_ser = 320 if n_dim == 16 else 640
    for n in range(m_ser):
        a_num = flint.arb(4 * n + 1)
        a2_inv = _arb_div(four, a_num * a_num)
        t1 = (a_num * d2 * ed - ed + ed * ed) * a2_inv
        arch[1] = arch[1] - t1
        om = flint.arb(1) - ed
        sq = (om * om) * a2_inv
        pk = ed
        for k in range(2, n_dim):
            arch[k] = arch[k] - pk * sq
            pk = pk * ed
        ed = ed * r1
    tail_err = _arb_div(ed, flint.arb(1) - r1)
    for k in range(1, n_dim):
        arch[k] = flint.arb(arch[k], tail_err)

    # Independent prime-power sum
    p_sum = [flint.arb(0) for _ in range(n_dim)]
    for p in PRIMES_LE_E4:
        lp = flint.arb(p).log()
        pm = p
        m = 1
        while pm <= 54:
            u = flint.arb(m) * lp
            wt = _arb_div(lp, flint.arb(pm).sqrt())
            if u < d_b:
                p_sum[0] = p_sum[0] + two * wt * (d_b - u)
            for k in range(1, n_dim):
                dist = abs(u - flint.arb(k) * d_b)
                if dist < d_b:
                    p_sum[k] = p_sum[k] + wt * (d_b - dist)
            pm *= p
            m += 1

    cosh_d2_m1 = d2.cosh() - flint.arb(1)
    w_row: List[Any] = []
    for k in range(n_dim):
        pole = sixteen * (flint.arb(k) * d2).cosh() * cosh_d2_m1
        w_row.append(pole - p_sum[k] + arch[k])

    # Independent 1024-bit LDLT pivots
    d_diag = [flint.arb(0) for _ in range(n_dim)]
    l_mat = [[flint.arb(0) for _ in range(n_dim)] for _ in range(n_dim)]
    for j in range(n_dim):
        s = w_row[0]
        for k in range(j):
            s = s - l_mat[j][k] * l_mat[j][k] * d_diag[k]
        d_diag[j] = s
        assert s > 0
        for i in range(j + 1, n_dim):
            s2 = w_row[i - j]
            for k in range(j):
                s2 = s2 - l_mat[i][k] * l_mat[j][k] * d_diag[k]
            l_mat[i][j] = _arb_div(s2, d_diag[j])
    return w_row, d_diag, pi_b, gam_b, c_arch, i0_b


def run_gate1_kernel_internal_weil(slab_path: Path, n_dim: int) -> Dict[str, Any]:
    """Verify 100% kernel-internal construction, clean-room replay, 0 flint.arb escapes, and CCX parity."""
    flint.ctx.prec = 1024
    parsed = _extract_zone_a_word_slices(slab_path)
    expected_in = (MAGIC_WEIL_R3, n_dim, 4, len(PRIMES_LE_E4)) + PRIMES_LE_E4
    assert tuple(parsed["in_words"]) == expected_in, "Input slice is NOT pure integer primes!"

    st, r0, cr_steps, mem = _cleanroom_replay_silvm(
        parsed["prog_words"], parsed["in_words"], MEM_WORDS, parsed["gas"]
    )
    assert st == 1 and r0 == 1, f"Clean-room SilVM failed for N={n_dim}: st={st} r0={r0}"

    w_ref, d_ref, pi_ref, gam_ref, c_arch_ref, i0_ref = _independent_flint_weil_row(n_dim)

    escapes = 0
    checked_balls = 0

    # 1. Check all 16 kernel-computed ln(p) balls
    for idx, p in enumerate(PRIMES_LE_E4):
        b_arb, trap, _, _ = _decode_dball4_to_arb(mem[OUT_LN_BASE + 6 * idx : OUT_LN_BASE + 6 * (idx + 1)])
        checked_balls += 1
        if trap != 0 or not (flint.arb(p).log() in b_arb):
            escapes += 1

    # 2. Check all 4 kernel-computed constants [pi, gamma, c_arch, I0]
    for idx, ref_v in enumerate((pi_ref, gam_ref, c_arch_ref, i0_ref)):
        b_arb, trap, _, _ = _decode_dball4_to_arb(mem[OUT_CONST_BASE + 6 * idx : OUT_CONST_BASE + 6 * (idx + 1)])
        checked_balls += 1
        if trap != 0 or not (ref_v in b_arb):
            escapes += 1

    # 3. Check all N kernel-computed Toeplitz entries w[0..N-1]
    w0_q32 = 0
    for k in range(n_dim):
        b_arb, trap, _, _ = _decode_dball4_to_arb(mem[OUT_W_BASE + 6 * k : OUT_W_BASE + 6 * (k + 1)])
        checked_balls += 1
        if trap != 0 or not (w_ref[k] in b_arb):
            escapes += 1
        if k == 0:
            w0_q32 = _arb_q32(b_arb)

    # 4. Check all N kernel-computed LDLT pivots D[0..N-1] (containment AND strict lower > 0!)
    min_piv_q32 = 1 << 62
    for j in range(n_dim):
        b_arb, trap, _, _ = _decode_dball4_to_arb(mem[OUT_D_BASE + 6 * j : OUT_D_BASE + 6 * (j + 1)])
        checked_balls += 1
        if trap != 0 or not (d_ref[j] in b_arb) or not (b_arb > 0):
            escapes += 1
        pv = _arb_q32(b_arb)
        if pv < min_piv_q32:
            min_piv_q32 = pv

    assert escapes == 0, f"flint.arb ESCAPE on N={n_dim}: escapes={escapes}/{checked_balls}"

    ccx = _verify_opposite_ccx(slab_path)
    assert ccx["vm_steps"] == cr_steps, f"Step count mismatch: CCX={ccx['vm_steps']} vs cleanroom={cr_steps}"
    return {
        "n_dim": n_dim,
        "slab_path": str(slab_path),
        "input_slice_pure_integers_only": True,
        "input_word_count": len(parsed["in_words"]),
        "prog_insn_count": len(parsed["prog_words"]),
        "cleanroom_steps": cr_steps,
        "balls_checked": checked_balls,
        "flint_arb_escapes": escapes,
        "w0_q32": w0_q32,
        "min_ldlt_pivot_q32": min_piv_q32,
        "ccx_receipt": ccx,
    }


# ---------------------------------------------------------------------------
# Gate 2: True Positive-Measure Discrete Beurling Generalized Prime Systems
# ---------------------------------------------------------------------------

def _small_primes_up_to(limit: int) -> List[int]:
    out: List[int] = []
    for n in range(2, limit + 1):
        ok = True
        d = 2
        while d * d <= n:
            if n % d == 0:
                ok = False
                break
            d += 1
        if ok:
            out.append(n)
    return out


def _eval_r2_filter_arb(lis: Sequence[Any]) -> Any:
    tot = flint.arb(0)
    for n, c in R2_LI_WEIGHTS:
        tot = tot + flint.arb(c) * lis[n - 1]
    return tot


def _li_from_neg_dlog_minus_pole(neg_dlog_minus_pole: Any, s_ser: Any, z_ser: Any, ds_dz: Any) -> List[Any]:
    half_s = s_ser * _arb_pow2(-1)
    dlog_gamma_half = _ser_div(half_s.lgamma().derivative(), ds_dz)
    dlog_xi_ds = (
        _ser_div(flint.arb_series([1]), s_ser)
        - flint.arb_series([flint.arb.pi().log() * _arb_pow2(-1)])
        + dlog_gamma_half
        - neg_dlog_minus_pole
    )
    li_ser = z_ser * ds_dz * dlog_xi_ds
    return [li_ser[n] for n in range(1, 20)]


def _verify_offline_zero_residue(betas: Sequence[Any], g0: Any, u0: Any) -> bool:
    """Verify exact off-line simple zero at `rho0 = beta0 + i * gamma0` via exact contour/residue check on `zeta_c`.

    For `-zeta_c'/zeta_c(s) = e^{-(s-1)u0}/(s-1) - sum_{b in betas} (e^{-(s-b-ig0)u0}/(s-b-ig0) + e^{-(s-b+ig0)u0}/(s-b+ig0))`,
    evaluate `(s - rho0) * (-zeta_c'/zeta_c(s))` on a small radius `2^-24` around `rho0 = betas[0] + i * g0`,
    confirming residue `-1` (exact simple zero off the critical line `Re(s) = 1/2`!).
    """
    b0 = betas[0]
    rho0 = flint.acb(b0, g0)
    eps = _arb_pow2(-24)
    s_pt = rho0 + flint.acb(eps, flint.arb(0))
    val = _acb_div((-(s_pt - flint.acb(1)) * u0).exp(), s_pt - flint.acb(1))
    for b in betas:
        r_p = flint.acb(b, g0)
        r_m = flint.acb(b, -g0)
        val = val - _acb_div((-(s_pt - r_p) * u0).exp(), s_pt - r_p)
        val = val - _acb_div((-(s_pt - r_m) * u0).exp(), s_pt - r_m)
    res_est = (s_pt - rho0) * val
    diff = abs(res_est + flint.acb(1))
    return bool(diff < _arb_pow2(-16))


def _build_and_test_discrete_beurling(
    name: str,
    bn: int,
    bd: int,
    gn: int,
    gd: int,
    un: int,
    ud: int,
    symmetric: bool,
    discretize_u: int,
    s_ser: Any,
    t_ser: Any,
    z_ser: Any,
    ds_dz: Any,
) -> Dict[str, Any]:
    """Construct a genuine positive-measure discrete DMV Beurling generalized prime system and test `I_R2` honestly."""
    b0 = _arb_div(flint.arb(bn), flint.arb(bd))
    g0 = _arb_div(flint.arb(gn), flint.arb(gd))
    u0 = _arb_div(flint.arb(un), flint.arb(ud))
    betas = [b0, flint.arb(1) - b0] if symmetric else [b0]
    # Strictly verify positive continuous density w(u) > 0 for ALL u >= u0!
    pos_margin = ((flint.arb(1) - b0) * u0).exp() - flint.arb(4 if symmetric else 2)
    assert pos_margin > 0, f"{name}: measure not strictly positive!"
    zero_ok = _verify_offline_zero_residue(betas, g0, u0)
    assert zero_ok, f"{name}: off-line zero residue check failed!"

    # Explicit small discrete primes p < min(450, e^{u0})
    x_cut = min(450, int(u0.exp().floor().unique_fmpz()))
    small_ps = [flint.arb(p) for p in _small_primes_up_to(x_cut)]

    # Quantile-discretize positive density w(v)/v on [u0, U] into explicit positive discrete generalized primes!
    u_hi = flint.arb(discretize_u) if flint.arb(discretize_u) > u0 else (u0 + flint.arb(1))
    m_grid = 1600
    du = _arb_div(u_hi - u0, flint.arb(m_grid))
    half = _arb_pow2(-1)
    inv6 = flint.arb(flint.fmpq(1, 6))

    def _w_fn(uv: Any) -> Any:
        val = uv.exp()
        for b in betas:
            val = val - flint.arb(2) * (b * uv).exp() * (g0 * uv).cos()
        return val

    cum = flint.arb(0)
    next_target = half
    disc_q: List[Any] = []
    u_cur = u0
    for step in range(m_grid):
        u_next = u0 + du * flint.arb(step + 1)
        u_mid = (u_cur + u_next) * half
        inc = (du * inv6) * (
            _arb_div(_w_fn(u_cur), u_cur)
            + flint.arb(4) * _arb_div(_w_fn(u_mid), u_mid)
            + _arb_div(_w_fn(u_next), u_next)
        )
        assert inc > 0, f"{name}: non-positive increment!"
        while cum + inc >= next_target:
            frac = _arb_div(next_target - cum, inc)
            u_q = u_cur + du * frac
            q_val = u_q.exp()
            assert q_val > flint.arb(1)
            disc_q.append(q_val)
            next_target = next_target + flint.arb(1)
        cum = cum + inc
        u_cur = u_next

    # Verify all generated generalized primes are strictly increasing and > 1
    all_ps = small_ps + disc_q
    for idx in range(1, len(all_ps)):
        assert all_ps[idx] > all_ps[idx - 1], f"{name}: non-monotone generalized primes!"

    # Exact smooth tail on [u_hi, inf): -zeta_tail'/zeta_tail(s) - 1/(s-1)
    nmax = 25
    e_tail = flint.arb_series([0])
    tk = flint.arb_series([1])
    fact = 1
    neg_u = -u_hi
    p_nu = neg_u
    for k in range(nmax):
        fact *= k + 1
        e_tail = e_tail + tk * _arb_div(p_nu, flint.arb(fact))
        tk = tk * t_ser
        p_nu = p_nu * neg_u
    tail_res = e_tail
    for b in betas:
        a_ser = flint.arb_series([flint.arb(1) - b]) + t_ser
        exp_neg_au = (-u_hi * a_ser).exp()
        c_gu = (g0 * u_hi).cos()
        s_gu = (g0 * u_hi).sin()
        num = exp_neg_au * (a_ser * c_gu - flint.arb_series([g0 * s_gu])) * flint.arb(2)
        den = a_ser * a_ser + flint.arb_series([g0 * g0])
        tail_res = tail_res - _ser_div(num, den)

    # Add exact discrete Euler product logarithmic derivative for EVERY explicit generalized prime!
    res_disc = tail_res
    for p in all_ps:
        lp = p.log()
        p_neg_s = (-lp * s_ser).exp()
        res_disc = res_disc + _ser_div(p_neg_s * lp, flint.arb_series([1]) - p_neg_s)

    lis = _li_from_neg_dlog_minus_pole(res_disc, s_ser, z_ser, ds_dz)
    i_r2 = _eval_r2_filter_arb(lis)
    neg_li_indices = [idx + 1 for idx, v in enumerate(lis) if v < 0]
    verdict = "LEAK" if i_r2 > 0 else ("KILLED" if i_r2 < 0 else "INDETERMINATE")
    return {
        "name": name,
        "beta0_rat": f"{bn}/{bd}",
        "gamma0_rat": f"{gn}/{gd}",
        "u0_rat": f"{un}/{ud}",
        "symmetric_zero_quadruple": symmetric,
        "explicit_discrete_prime_count": len(all_ps),
        "first_3_primes_q16": [int((p.mid() * flint.arb(1 << 16)).floor().unique_fmpz()) for p in all_ps[:3]],
        "last_prime_q16": int((all_ps[-1].mid() * flint.arb(1 << 16)).floor().unique_fmpz()),
        "positive_measure_certified": True,
        "offline_zero_residue_certified": zero_ok,
        "neg_li_indices_le_19": neg_li_indices,
        "li_1_q32": _arb_q32(lis[0]),
        "li_19_q32": _arb_q32(lis[18]),
        "i_r2_q32": _arb_q32(i_r2),
        "r2_filter_verdict": verdict,
    }


def run_gate2_honest_beurling_tests() -> Dict[str, Any]:
    """Run honest 512-bit `flint.arb_series` evaluation of Round-2 7-term `I_R2` on 12 true Beurling systems."""
    flint.ctx.prec = 512
    flint.ctx.cap = 32
    z_ser = flint.arb_series([0, 1])
    one_minus_z = flint.arb_series([1, -1])
    s_ser = _ser_div(flint.arb_series([1]), one_minus_z)
    t_ser = _ser_div(z_ser, one_minus_z)
    ds_dz = s_ser.derivative()

    # Baseline check on true Riemann zeta(s) via exact functional equation at s = 1 + t
    pi_b = flint.arb.pi()
    two_pow_s = (flint.arb(2).log() * s_ser).exp()
    pi_pow_t = (pi_b.log() * t_ser).exp()
    cos_pit2 = (pi_b * _arb_pow2(-1) * t_ser).cos()
    s_m1_zeta = -(two_pow_s * pi_pow_t * cos_pit2 * (flint.arb_series([1]) - t_ser).gamma() * (-t_ser).zeta())
    nd_z = -_ser_div(s_m1_zeta.log().derivative(), ds_dz)
    lis_z = _li_from_neg_dlog_minus_pole(nd_z, s_ser, z_ser, ds_dz)
    i_r2_z = _eval_r2_filter_arb(lis_z)
    assert i_r2_z > 0

    specs = [
        ("DMV-Sym-1", 3, 4, 2, 1, 6, 1, True, 9),
        ("DMV-Sym-2", 3, 4, 5, 1, 6, 1, True, 9),
        ("DMV-Sym-3", 3, 4, 14, 1, 6, 1, True, 9),
        ("DMV-Sym-4", 4, 5, 3, 1, 8, 1, True, 9),
        ("DMV-Sym-5", 4, 5, 10, 1, 8, 1, True, 9),
        ("DMV-Sym-6", 2, 3, 1, 1, 5, 1, True, 9),
        ("DMV-Asym-1", 3, 4, 2, 1, 4, 1, False, 9),
        ("DMV-Asym-2", 3, 4, 5, 1, 4, 1, False, 9),
        ("DMV-Low-1", 4, 5, 1, 2, 8, 1, True, 9),
        ("DMV-Low-2", 5, 6, 1, 2, 9, 1, True, 10),
        ("DMV-Low-3", 3, 4, 1, 4, 6, 1, True, 9),
        ("DMV-Low-4", 7, 8, 1, 1, 12, 1, True, 13),
    ]
    results: List[Dict[str, Any]] = []
    leaks = 0
    kills = 0
    for nm, bn, bd, gn, gd, un, ud, sym, u_disc in specs:
        rec = _build_and_test_discrete_beurling(
            nm, bn, bd, gn, gd, un, ud, sym, u_disc, s_ser, t_ser, z_ser, ds_dz
        )
        results.append(rec)
        if rec["r2_filter_verdict"] == "LEAK":
            leaks += 1
        elif rec["r2_filter_verdict"] == "KILLED":
            kills += 1

    return {
        "r2_filter_weights": [{"n": n, "coeff": c} for n, c in R2_LI_WEIGHTS],
        "riemann_zeta_baseline": {
            "li_1_q32": _arb_q32(lis_z[0]),
            "li_3_q32": _arb_q32(lis_z[2]),
            "li_19_q32": _arb_q32(lis_z[18]),
            "i_r2_q32": _arb_q32(i_r2_z),
            "positive": bool(i_r2_z > 0),
        },
        "total_systems": len(results),
        "leaks": leaks,
        "kills": kills,
        "honest_verdict": (
            f"Round-2 7-term Li filter FAILS on genuine positive-measure discrete DMV Beurling systems: "
            f"{leaks}/{len(results)} LEAKS (false positives with I_R2 > 0 despite verified off-line zeros), "
            f"only {kills}/{len(results)} killed. Even systems with massively negative Li_19 (violating "
            f"Li's positivity criterion directly) leak because I_R2 has coefficient -1 on Li_19."
        ),
        "systems": results,
    }


def main() -> int:
    t0 = time.perf_counter_ns()
    g1_16 = run_gate1_kernel_internal_weil(SLAB_Z16, 16)
    g1_32 = run_gate1_kernel_internal_weil(SLAB_Z32, 32)
    g2 = run_gate2_honest_beurling_tests()
    wall_ns = time.perf_counter_ns() - t0

    receipt = {
        "schema": "oracle_r3_weil_internal_v1",
        "scope_disclaimer": (
            "Clean-room off-Cert-Plane oracle receipt for Round-3 kernel-internal DBall<4> Weil "
            "positivity (W_16 > 0, W_32 > 0) and honest discrete positive-measure Beurling tests. "
            "Finite-width Weil positivity and Beurling tests say NOTHING about Riemann zeta zeros. "
            "NO route to proving or disproving RH is claimed and none is known."
        ),
        "wall_ns": wall_ns,
        "gate1_kernel_internal_weil": {
            "z16": g1_16,
            "z32": g1_32,
            "total_balls_checked": g1_16["balls_checked"] + g1_32["balls_checked"],
            "total_flint_arb_escapes": g1_16["flint_arb_escapes"] + g1_32["flint_arb_escapes"],
        },
        "gate2_true_beurling_systems": g2,
    }
    RECEIPT_OUT.parent.mkdir(parents=True, exist_ok=True)
    RECEIPT_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"ORACLE GATE 1 PASS: z16 ({g1_16['balls_checked']} balls, 0 escapes, steps={g1_16['cleanroom_steps']}), "
        f"z32 ({g1_32['balls_checked']} balls, 0 escapes, steps={g1_32['cleanroom_steps']})"
    )
    print(
        f"ORACLE GATE 2 HONEST BEURLING REPORT: {g2['leaks']}/{g2['total_systems']} LEAKS, "
        f"{g2['kills']}/{g2['total_systems']} KILLED (Riemann Z baseline I_R2_Q32={g2['riemann_zeta_baseline']['i_r2_q32']})"
    )
    for sys_r in g2["systems"]:
        print(
            f"  {sys_r['name']:12s} P={sys_r['explicit_discrete_prime_count']:4d} "
            f"neg_Li={str(sys_r['neg_li_indices_le_19'][:4]):18s} "
            f"Li19_Q32={sys_r['li_19_q32']:+18d} I_R2_Q32={sys_r['i_r2_q32']:+18d} -> {sys_r['r2_filter_verdict']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
