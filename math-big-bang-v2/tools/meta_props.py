"""Pure-Integer Meta-Property & SilVM-0 Confluence Harness (`tools/meta_props.py`).

Clean-Sheet Master Plan v3.3 (`2LTT-Silicon` x `SILICON-GENESIS`), Step 1C.
100% Zero-Float Cert-Plane AST compliant (no floats, no `/`, no `Path /`, no timers).

Part A — All 21 Opcodes x All Trap/Aliasing/Boundary SilVM-0 Confluence:
  Emits genuine `.slab` slabs proving:
    1. `IdF VMState (silvm_step p inp s0) ((lam r0. silvm_step p inp (mk ... r0 ...)) r0_lit)` via `reflF`
    2. True open-binder `Pi (u_x : Word64), IdF VMState (silvm_step p inp (mk ... u_x ...)) s_exp(u_x)`
       forcing `R-SILVM-STEP-SYM` in both C99 and Rust
    3. `IdF VMState (silvm_exec p inp s0 1) s_exp` + multi-step `silvm_exec` binary-halving confluence
  Cross-checks every expected `VMState` against `units/silvm_asm.py`'s ISA reference oracle and verifies
  bit-exact `R_N` parity across C99 (`siv3_check_gcc_o2.exe`), Rust (`siv3.exe`), and `RefOracle`
  (both `ictx_len=0` and `ictx_len=1`).

Part B — Seeded Typed Meta-Property Suite (`SplitMix64`, N >= 5,000):
  1. Subject Reduction up to `<=` (`infer(t') <= infer(t)`): N >= 2,000 well-typed beta/iota/zeta terms
     across `Sort(F/S,u)`, `Lift`, `Pi`, `Sigma`, `Bool`, `Nat`, `IW`, `IdF`/`EqS`, `DEF`, and `SilVM-0`
     (+ 3-way C99/Rust/RefOracle `.slab` parity on stratified samples).
  2. Lazy-vs-Eager `DEF` & eta Confluence: N >= 1,500 `DEF` + `Pi`/`Sigma`/`Unit`/`Lift` conversion pairs
     (plus non-eta negative guards), verified 3-way (`C99 == Rust == RefOracle`).
  3. Deterministic Exit-2 `BUDGET` Termination: N >= 1,500 budget-stress slabs covering all 5 budget codes
     `ERR BUDGET 801..805` across C99 and Rust with zero hangs or crashes.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, NamedTuple, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import ref_oracle as RO  # noqa: E402
from units import silvm_asm as S  # noqa: E402

C99_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")
SCRATCH_ROOT: Path = Path(r"E:\math-big-bang-v2\tmp-1c-fuzz\meta_props")
REPRO_DIR: Path = Path(r"E:\math-big-bang-v2\tmp-1c-fuzz\repros")
RECEIPT_PATH: Path = REPO_ROOT.joinpath("evidence", "step1c_meta_props.json")

DEFAULT_SEED: int = 0x51C03E7A20261121
MASK64: int = (1 << 64) - 1
W64_MAX: int = MASK64
NONCE_HEX: str = "cafebabedeadbeef0123456789abcdef"
NONCE_BYTES: bytes = bytes.fromhex(NONCE_HEX)


# ---------------------------------------------------------------------------
# Pure-Integer Deterministic SplitMix64 PRNG
# ---------------------------------------------------------------------------

class SplitMix64:
    """Deterministic pure-integer SplitMix64 PRNG."""

    __slots__ = ("state",)

    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def randbelow(self, n: int) -> int:
        if n <= 1:
            return 0
        return self.next_u64() % n

    def choice(self, seq: Sequence[Any]) -> Any:
        return seq[self.randbelow(len(seq))]

    def rand_u64_interesting(self) -> int:
        pick = self.randbelow(16)
        corners = (
            0, 1, 2, 3, 63, 64, 65, 127,
            (1 << 32) - 1, 1 << 32, (1 << 63) - 1, 1 << 63, W64_MAX - 1, W64_MAX,
        )
        if pick < len(corners):
            return corners[pick]
        return self.next_u64()


# ---------------------------------------------------------------------------
# Checker Subprocess & Parity Infrastructure
# ---------------------------------------------------------------------------

class CheckOutcome(NamedTuple):
    exit_code: int
    status: str       # "OK" or "ERR" or "CRASH" or "TIMEOUT"
    line: str
    r_n: str
    item_count: int
    vm_steps: int
    phase: str
    code_id: int
    item_idx: int
    node_idx: int


def parse_checker_output(rc: int, stdout: str, stderr: str) -> CheckOutcome:
    raw_line = stdout.strip().splitlines()[0].strip() if stdout.strip() else ""
    parts = raw_line.split()
    if rc == 0 and len(parts) == 4 and parts[0] == "OK":
        return CheckOutcome(
            exit_code=0,
            status="OK",
            line=raw_line,
            r_n=parts[1],
            item_count=int(parts[2]),
            vm_steps=int(parts[3]),
            phase="OK",
            code_id=0,
            item_idx=0,
            node_idx=0,
        )
    if rc in (1, 2, 3) and len(parts) == 5 and parts[0] == "ERR":
        return CheckOutcome(
            exit_code=rc,
            status="ERR",
            line=raw_line,
            r_n="",
            item_count=0,
            vm_steps=0,
            phase=parts[1],
            code_id=int(parts[2]),
            item_idx=int(parts[3]),
            node_idx=int(parts[4]),
        )
    detail = raw_line or stderr.strip()[:120]
    return CheckOutcome(
        exit_code=rc,
        status="CRASH",
        line=f"CRASH(rc={rc}): {detail}",
        r_n="",
        item_count=0,
        vm_steps=0,
        phase="CRASH",
        code_id=rc,
        item_idx=0,
        node_idx=0,
    )


def run_binary(bin_path: Path, slab_path: Path, nonce_hex: str, timeout_s: int = 30) -> CheckOutcome:
    try:
        res = subprocess.run(
            [str(bin_path), "verify", str(slab_path), "--nonce", nonce_hex],
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return CheckOutcome(-1, "TIMEOUT", "TIMEOUT", "", 0, 0, "TIMEOUT", 0, 0, 0)
    return parse_checker_output(res.returncode, res.stdout, res.stderr)


def run_oracle(raw: bytes, nonce: bytes, ictx_len: int = 0) -> CheckOutcome:
    r = RO.verify_slab_bytes(raw, nonce, ictx_len=ictx_len)
    if r["ok"]:
        return CheckOutcome(
            exit_code=0,
            status="OK",
            line=r["line"],
            r_n=r["r_n"],
            item_count=int(r["item_count"]),
            vm_steps=int(r["vm_steps"]),
            phase="OK",
            code_id=0,
            item_idx=0,
            node_idx=0,
        )
    return CheckOutcome(
        exit_code=int(r["exit_code"]),
        status="ERR",
        line=r["line"],
        r_n="",
        item_count=0,
        vm_steps=0,
        phase=str(r["phase"]),
        code_id=int(r["code_id"]),
        item_idx=int(r["item_idx"]),
        node_idx=int(r["node_idx"]),
    )


def outcomes_match_exact(a: CheckOutcome, b: CheckOutcome, *, check_vm_steps: bool = True) -> bool:
    if a.exit_code != b.exit_code or a.status != b.status:
        return False
    if a.status == "OK":
        if a.r_n != b.r_n or a.item_count != b.item_count:
            return False
        if check_vm_steps and a.vm_steps != b.vm_steps:
            return False
        return True
    if a.status == "ERR":
        return (a.phase, a.code_id) == (b.phase, b.code_id)
    return False


def save_repro(name: str, slab_bytes: bytes, detail: Dict[str, Any]) -> Path:
    REPRO_DIR.mkdir(parents=True, exist_ok=True)
    p = REPRO_DIR.joinpath(f"{name}.slab")
    p.write_bytes(slab_bytes)
    meta_p = REPRO_DIR.joinpath(f"{name}.json")
    meta_p.write_text(json.dumps(detail, indent=2) + "\n", encoding="utf-8")
    return p


def _blake3_file(path: Path) -> str:
    return M.blake3_hash(path.read_bytes()).hex()


def _write_slot_and_check(
    slot_path: Path,
    slab_bytes: bytes,
    nonce_hex: str,
    nonce_bytes: bytes,
    *,
    run_ref: bool,
    run_ref_ictx1: bool = False,
    timeout_s: int = 30,
) -> Tuple[CheckOutcome, CheckOutcome, Optional[CheckOutcome], Optional[CheckOutcome]]:
    slot_path.write_bytes(slab_bytes)
    c_out = run_binary(C99_BIN, slot_path, nonce_hex, timeout_s=timeout_s)
    r_out = run_binary(RUST_BIN, slot_path, nonce_hex, timeout_s=timeout_s)
    o_out = run_oracle(slab_bytes, nonce_bytes, ictx_len=0) if run_ref else None
    o1_out = run_oracle(slab_bytes, nonce_bytes, ictx_len=1) if run_ref_ictx1 else None
    return (c_out, r_out, o_out, o1_out)


# ---------------------------------------------------------------------------
# Part A: All 21 Opcodes x All 4 TRAP Triggers x rd1==rd2 x status x ALU Edges
# ---------------------------------------------------------------------------

class PartACase(NamedTuple):
    case_id: str
    category: str
    opcode: int
    prog: Tuple[int, ...]
    inp: Tuple[int, ...]
    state0: S.VMState
    unused_reg: int


def _vm_state_to_expr(st: S.VMState) -> B.Expr:
    return B.mk_ground_vm_state(st.mem, st.regs, pc=st.pc, status=st.status)


def _vm_state_with_var_reg(st: S.VMState, reg_idx: int, var_expr: B.Expr) -> B.Expr:
    regs = [var_expr if k == reg_idx else B.w64_lit(st.regs[k]) for k in range(16)]
    return B.mk_vm_state(B.w64_lit(st.pc), B.w64_lit(st.status), regs, B.word_slice_lit(st.mem))


def _pick_unused_reg(word: int) -> int:
    d = S.unpack_inst(word)
    used = {d.rd1, d.rd2, d.rs1, d.rs2, d.rs3}
    for r in range(15, -1, -1):
        if r not in used:
            return r
    return 15


def _build_part_a_cases() -> List[PartACase]:
    cases: List[PartACase] = []
    base_regs = (
        0x1122334455667788,
        0x99AABBCCDDEEFF01,
        0x0000000000000001,
        0x0000000000000000,
        W64_MAX,
        0x8000000000000000,
        0x0000000000000007,
        0x0000000000000040,  # 64
        0x0000000000000041,  # 65
        0x000000000000003F,  # 63
        0x0000000000000002,
        0x0000000000000005,
        0xFEDCBA9876543210,
        0x123456789ABCDEF0,
        0xA5A5A5A5A5A5A5A5,
        0x5A5A5A5A5A5A5A5A,
    )
    inp_std = (0xCAFEBABE00000001, 0xDEADBEEF00000002, 0x0123456789ABCDEF)
    mem_std = (0x1001, 0x2002, 0x3003, 0x4004)

    def _add(cid: str, cat: str, op: int, prog: Sequence[int], inp: Sequence[int], st: S.VMState, ureg: int = -1) -> None:
        p_t = tuple(w & MASK64 for w in prog)
        if ureg < 0:
            ureg = _pick_unused_reg(p_t[st.pc]) if (st.pc < len(p_t)) else 14
        cases.append(PartACase(cid, cat, op, p_t, tuple(inp), st, ureg))

    # 1. All 21 opcodes (0..20) standard execution
    op_insts: List[Tuple[str, int, int, int]] = [
        ("op00_add_carry", 0, S.pack_inst(0, rd1=0, rd2=1, rs1=12, rs2=13, rs3=2), 0),
        ("op01_sub_borrow", 1, S.pack_inst(1, rd1=0, rd2=1, rs1=12, rs2=13, rs3=2), 0),
        ("op02_mul_wide", 2, S.pack_inst(2, rd1=0, rd2=1, rs1=12, rs2=13), 0),
        ("op03_clmul_wide", 3, S.pack_inst(3, rd1=0, rd2=1, rs1=14, rs2=15), 0),
        ("op04_clz64_nz", 4, S.pack_inst(4, rd1=0, rs1=6), 0),
        ("op05_shl_normal", 5, S.pack_inst(5, rd1=0, rs1=13, rs2=6), 0),
        ("op06_shr_normal", 6, S.pack_inst(6, rd1=0, rs1=12, rs2=6), 0),
        ("op07_and", 7, S.pack_inst(7, rd1=0, rs1=14, rs2=15), 0),
        ("op08_or", 8, S.pack_inst(8, rd1=0, rs1=14, rs2=15), 0),
        ("op09_xor", 9, S.pack_inst(9, rd1=0, rs1=14, rs2=15), 0),
        ("op10_cmov_nz", 10, S.pack_inst(10, rd1=0, rs1=2, rs2=12, rs3=13), 0),
        ("op10_cmov_z", 10, S.pack_inst(10, rd1=0, rs1=3, rs2=12, rs3=13), 0),
        ("op11_eq_true", 11, S.pack_inst(11, rd1=0, rs1=6, rs2=6), 0),
        ("op11_eq_false", 11, S.pack_inst(11, rd1=0, rs1=6, rs2=7), 0),
        ("op12_lt_true", 12, S.pack_inst(12, rd1=0, rs1=3, rs2=4), 0),
        ("op12_lt_false", 12, S.pack_inst(12, rd1=0, rs1=4, rs2=3), 0),
        ("op13_load_in_ib", 13, S.pack_inst(13, rd1=0, rs1=2), 0),
        ("op14_load_mem_ib", 14, S.pack_inst(14, rd1=0, rs1=10), 0),
        ("op15_store_mem_ib", 15, S.pack_inst(15, rs1=10, rs2=12), 0),
        ("op16_len_in", 16, S.pack_inst(16, rd1=0), 0),
        ("op17_len_mem", 17, S.pack_inst(17, rd1=0), 0),
        ("op18_movi", 18, S.pack_inst(18, rd1=0, imm=0x2A5A5A5A5A), 0),
        ("op19_br_if_taken", 19, S.pack_inst(19, rs1=2, imm=77), 0),
        ("op19_br_if_not_taken", 19, S.pack_inst(19, rs1=3, imm=77), 0),
        ("op20_halt", 20, S.pack_inst(20), 0),
    ]
    for cid, op, ins, pc0 in op_insts:
        st0 = S.make_initial_state(mem_std, base_regs, pc=pc0, status=0)
        _add(cid, "all_21_opcodes", op, (ins,), inp_std, st0)

    # 2. All 4 TRAP(2) triggers
    # Trigger 1: PC_OOB
    _add("trap_pc_oob_empty", "trap_pc_oob", 20, (), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0), 14)
    _add("trap_pc_oob_past_end", "trap_pc_oob", 20, (S.pack_inst(20),), inp_std, S.make_initial_state(mem_std, base_regs, pc=1, status=0), 14)
    _add("trap_pc_oob_w64max", "trap_pc_oob", 20, (S.pack_inst(20),), inp_std, S.make_initial_state(mem_std, base_regs, pc=W64_MAX, status=0), 14)

    # Trigger 2: BAD_OP (op >= 21)
    for bad_op in (21, 22, 31, 63):
        raw_ins = S.pack_inst(bad_op, allow_raw=True)
        _add(f"trap_bad_op_{bad_op}", "trap_bad_op", bad_op, (raw_ins,), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0), 14)

    # Trigger 3: NONZERO_UNUSED bits across diverse opcodes
    unused_cases = [
        ("trap_unused_add_imm", 0, S.pack_inst(0, rd1=0, rd2=1, rs1=2, rs2=3, rs3=4, imm=1, allow_raw=True)),
        ("trap_unused_mul_rs3", 2, S.pack_inst(2, rd1=0, rd2=1, rs1=2, rs2=3, rs3=1, allow_raw=True)),
        ("trap_unused_clz_rs2", 4, S.pack_inst(4, rd1=0, rs1=1, rs2=1, allow_raw=True)),
        ("trap_unused_shl_rd2", 5, S.pack_inst(5, rd1=0, rd2=1, rs1=2, rs2=3, allow_raw=True)),
        ("trap_unused_store_rd1", 15, S.pack_inst(15, rd1=1, rs1=2, rs2=3, allow_raw=True)),
        ("trap_unused_len_in_rs1", 16, S.pack_inst(16, rd1=0, rs1=1, allow_raw=True)),
        ("trap_unused_movi_rd2", 18, S.pack_inst(18, rd1=0, rd2=1, imm=7, allow_raw=True)),
        ("trap_unused_br_if_rd1", 19, S.pack_inst(19, rd1=1, rs1=2, imm=0, allow_raw=True)),
        ("trap_unused_halt_bit0", 20, S.pack_inst(20, imm=1, allow_raw=True)),
        ("trap_unused_halt_rd1", 20, S.pack_inst(20, rd1=1, allow_raw=True)),
    ]
    for cid, op, raw_ins in unused_cases:
        _add(cid, "trap_unused_bits", op, (raw_ins,), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0), 14)

    # Trigger 4: OOB LOAD_IN, LOAD_MEM, STORE_MEM (both exact len and W64_MAX and empty)
    _add("trap_load_in_oob_exact", "trap_mem_oob", 13, (S.pack_inst(13, rd1=0, rs1=11),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))
    _add("trap_load_in_oob_empty", "trap_mem_oob", 13, (S.pack_inst(13, rd1=0, rs1=3),), (), S.make_initial_state(mem_std, base_regs, pc=0, status=0))
    _add("trap_load_in_oob_max", "trap_mem_oob", 13, (S.pack_inst(13, rd1=0, rs1=4),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))
    _add("trap_load_mem_oob_exact", "trap_mem_oob", 14, (S.pack_inst(14, rd1=0, rs1=11),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))
    _add("trap_load_mem_oob_empty", "trap_mem_oob", 14, (S.pack_inst(14, rd1=0, rs1=3),), inp_std, S.make_initial_state((), base_regs, pc=0, status=0))
    _add("trap_store_mem_oob_exact", "trap_mem_oob", 15, (S.pack_inst(15, rs1=11, rs2=12),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))
    _add("trap_store_mem_oob_empty", "trap_mem_oob", 15, (S.pack_inst(15, rs1=3, rs2=12),), inp_std, S.make_initial_state((), base_regs, pc=0, status=0))
    _add("trap_store_mem_oob_max", "trap_mem_oob", 15, (S.pack_inst(15, rs1=4, rs2=12),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))

    # 3. rd1 == rd2 aliasing for ALL 4 two-output opcodes (+ source==dest aliasing)
    for op, nm in ((0, "add_carry"), (1, "sub_borrow"), (2, "mul_wide"), (3, "clmul_wide")):
        if op in (0, 1):
            ins_same = S.pack_inst(op, rd1=0, rd2=0, rs1=4, rs2=4, rs3=2)
            ins_src = S.pack_inst(op, rd1=1, rd2=2, rs1=1, rs2=2, rs3=1)
        else:
            ins_same = S.pack_inst(op, rd1=0, rd2=0, rs1=4, rs2=12)
            ins_src = S.pack_inst(op, rd1=1, rd2=2, rs1=1, rs2=2)
        _add(f"alias_rd1_eq_rd2_{nm}", "aliasing", op, (ins_same,), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))
        _add(f"alias_rd_eq_rs_{nm}", "aliasing", op, (ins_src,), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=0))

    # 4. status in {0, 1, 2, 3} idle preservation (including over bad_op & OOB pc!)
    for st_code in (1, 2, 3):
        _add(f"status_{st_code}_idle_add", "status_idle", 0, (S.pack_inst(0, rd1=0, rd2=1, rs1=2, rs2=4, rs3=2),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=st_code))
        _add(f"status_{st_code}_idle_oob_pc", "status_idle", 20, (), inp_std, S.make_initial_state(mem_std, base_regs, pc=99, status=st_code), 14)
        _add(f"status_{st_code}_idle_bad_op", "status_idle", 63, (S.pack_inst(63, allow_raw=True),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=st_code), 14)
        _add(f"status_{st_code}_idle_store", "status_idle", 15, (S.pack_inst(15, rs1=3, rs2=4),), inp_std, S.make_initial_state(mem_std, base_regs, pc=0, status=st_code))

    # 5. ALU edge corners (clz64(0), shl/shr 64/65/max, sub_borrow(0, 2^64-1, 1), mul_wide, clmul_wide, add_carry)
    edge_specs: List[Tuple[str, int, int, Tuple[int, ...]]] = [
        ("edge_clz64_0", 4, S.pack_inst(4, rd1=0, rs1=3), base_regs),
        ("edge_clz64_1", 4, S.pack_inst(4, rd1=0, rs1=2), base_regs),
        ("edge_clz64_msb", 4, S.pack_inst(4, rd1=0, rs1=5), base_regs),
        ("edge_clz64_max", 4, S.pack_inst(4, rd1=0, rs1=4), base_regs),
        ("edge_shl_0", 5, S.pack_inst(5, rd1=0, rs1=4, rs2=3), base_regs),
        ("edge_shl_63", 5, S.pack_inst(5, rd1=0, rs1=2, rs2=9), base_regs),
        ("edge_shl_64", 5, S.pack_inst(5, rd1=0, rs1=4, rs2=7), base_regs),
        ("edge_shl_65", 5, S.pack_inst(5, rd1=0, rs1=4, rs2=8), base_regs),
        ("edge_shl_max", 5, S.pack_inst(5, rd1=0, rs1=4, rs2=4), base_regs),
        ("edge_shr_0", 6, S.pack_inst(6, rd1=0, rs1=4, rs2=3), base_regs),
        ("edge_shr_63", 6, S.pack_inst(6, rd1=0, rs1=5, rs2=9), base_regs),
        ("edge_shr_64", 6, S.pack_inst(6, rd1=0, rs1=4, rs2=7), base_regs),
        ("edge_shr_65", 6, S.pack_inst(6, rd1=0, rs1=4, rs2=8), base_regs),
        ("edge_shr_max", 6, S.pack_inst(6, rd1=0, rs1=4, rs2=4), base_regs),
        ("edge_sub_borrow_0_max_1", 1, S.pack_inst(1, rd1=0, rd2=1, rs1=3, rs2=4, rs3=2), base_regs),
        ("edge_sub_borrow_0_0_1", 1, S.pack_inst(1, rd1=0, rd2=1, rs1=3, rs2=3, rs3=2), base_regs),
        ("edge_sub_borrow_eq_bin0", 1, S.pack_inst(1, rd1=0, rd2=1, rs1=11, rs2=11, rs3=3), base_regs),
        ("edge_sub_borrow_eq_bin1", 1, S.pack_inst(1, rd1=0, rd2=1, rs1=11, rs2=11, rs3=2), base_regs),
        ("edge_sub_borrow_even_bin2", 1, S.pack_inst(1, rd1=0, rd2=1, rs1=3, rs2=4, rs3=10), base_regs),
        ("edge_add_carry_max_0_1", 0, S.pack_inst(0, rd1=0, rd2=1, rs1=4, rs2=3, rs3=2), base_regs),
        ("edge_add_carry_max_max_1", 0, S.pack_inst(0, rd1=0, rd2=1, rs1=4, rs2=4, rs3=2), base_regs),
        ("edge_add_carry_cin2_lsb0", 0, S.pack_inst(0, rd1=0, rd2=1, rs1=4, rs2=3, rs3=10), base_regs),
        ("edge_mul_wide_max_max", 2, S.pack_inst(2, rd1=0, rd2=1, rs1=4, rs2=4), base_regs),
        ("edge_mul_wide_msb_2", 2, S.pack_inst(2, rd1=0, rd2=1, rs1=5, rs2=10), base_regs),
        ("edge_clmul_wide_max_max", 3, S.pack_inst(3, rd1=0, rd2=1, rs1=4, rs2=4), base_regs),
        ("edge_clmul_wide_msb_msb", 3, S.pack_inst(3, rd1=0, rd2=1, rs1=5, rs2=5), base_regs),
        ("edge_cmov_w64max", 10, S.pack_inst(10, rd1=0, rs1=4, rs2=12, rs3=13), base_regs),
        ("edge_lt_eq_max", 12, S.pack_inst(12, rd1=0, rs1=4, rs2=4), base_regs),
    ]
    for cid, op, ins, regs in edge_specs:
        _add(cid, "alu_edges", op, (ins,), inp_std, S.make_initial_state(mem_std, regs, pc=0, status=0))

    return cases


def _build_part_a_slab(c: PartACase) -> Tuple[bytes, S.VMState]:
    exp_st = S.silvm_step(c.prog, c.inp, c.state0)
    sb = B.SlabBuilder()
    p_e = B.word_slice_lit(c.prog)
    i_e = B.word_slice_lit(c.inp)
    s0_e = _vm_state_to_expr(c.state0)
    exp_e = _vm_state_to_expr(exp_st)

    # Item 0: Exact brief confluence: IdF VMState (silvm_step p inp s0) ((lam r0. silvm_step p inp (mk ... r0 ...)) r0_lit)
    lhs0 = B.silvm_step(p_e, i_e, s0_e)
    rhs0 = B.app(
        B.lam("r0", B.w64(), lambda r0: B.silvm_step(p_e, i_e, _vm_state_with_var_reg(c.state0, 0, r0))),
        B.w64_lit(c.state0.regs[0]),
    )
    sb.add_thm(B.idf(B.vm_state(), lhs0, rhs0), B.refl_f(B.vm_state(), exp_e), name=f"{c.case_id}_lam_r0")

    # Item 1: True open-binder R-SILVM-STEP-SYM confluence via unused register u_x
    u = c.unused_reg
    ty1 = B.pi(
        "ux",
        B.w64(),
        lambda ux: B.idf(
            B.vm_state(),
            B.silvm_step(p_e, i_e, _vm_state_with_var_reg(c.state0, u, ux)),
            _vm_state_with_var_reg(exp_st, u, ux),
        ),
    )
    pf1 = B.lam("ux", B.w64(), lambda ux: B.refl_f(B.vm_state(), _vm_state_with_var_reg(exp_st, u, ux)))
    sb.add_thm(ty1, pf1, name=f"{c.case_id}_open_sym")

    # Item 2: silvm_exec gas=1 == expected VMState (oracle cross-check)
    ex1 = B.silvm_exec(p_e, i_e, s0_e, B.w64_lit(1))
    sb.add_thm(B.idf(B.vm_state(), ex1, exp_e), B.refl_f(B.vm_state(), exp_e), name=f"{c.case_id}_exec1")

    built = sb.build()
    return (built.slab_bytes, exp_st)


def _build_part_a_exec_multistep_slabs() -> List[Tuple[str, bytes]]:
    """Multi-step silvm_exec binary-halving confluence (gas in {0, 1, 2, 3, 5, 7, 13})."""
    out: List[Tuple[str, bytes]] = []
    # Program: r0 = r0 + r1; store mem[0] = r0; r2 = r2 - 1; br_if r2 -> 0; halt
    asm = S.SilVMAssembler()
    asm.label("loop")
    asm.add_carry(0, 3, 0, 1, 4)
    asm.store_mem(5, 0)
    asm.sub_borrow(2, 6, 2, 7, 4)
    asm.br_if(2, "loop")
    asm.halt()
    prog = asm.assemble()
    inp = (10, 20)
    regs0 = [0, 7, 3, 0, 0, 0, 0, 1] + [0] * 8
    st0 = S.make_initial_state((0, 0), regs0, pc=0, status=0)

    for gas in (0, 1, 2, 3, 5, 7, 13, 25):
        exp_st, _steps = S.silvm_exec(prog, inp, st0, gas)
        exp_rec = S.silvm_exec_bin_rec(prog, inp, st0, gas)
        assert exp_st == exp_rec
        sb = B.SlabBuilder()
        p_e, i_e, s0_e, exp_e = B.word_slice_lit(prog), B.word_slice_lit(inp), _vm_state_to_expr(st0), _vm_state_to_expr(exp_st)
        g_e = B.w64_lit(gas)
        # Ground fast-path vs dummy-Lam r0
        lhs = B.silvm_exec(p_e, i_e, s0_e, g_e)
        rhs = B.app(
            B.lam("r0", B.w64(), lambda r0: B.silvm_exec(p_e, i_e, _vm_state_with_var_reg(st0, 0, r0), g_e)),
            B.w64_lit(st0.regs[0]),
        )
        sb.add_thm(B.idf(B.vm_state(), lhs, rhs), B.refl_f(B.vm_state(), exp_e), name=f"exec_g{gas}_lam")
        # Open unused reg r15 forcing R-SILVM-EXEC-HALF binary halving in C99 & Rust
        ty_sym = B.pi(
            "ux",
            B.w64(),
            lambda ux: B.idf(
                B.vm_state(),
                B.silvm_exec(p_e, i_e, _vm_state_with_var_reg(st0, 15, ux), g_e),
                _vm_state_with_var_reg(exp_st, 15, ux),
            ),
        )
        pf_sym = B.lam("ux", B.w64(), lambda ux: B.refl_f(B.vm_state(), _vm_state_with_var_reg(exp_st, 15, ux)))
        sb.add_thm(ty_sym, pf_sym, name=f"exec_g{gas}_open_half")
        out.append((f"exec_multistep_gas_{gas}", sb.build().slab_bytes))
    return out


def run_part_a(workers: int) -> Dict[str, Any]:
    cases = _build_part_a_cases()
    exec_slabs = _build_part_a_exec_multistep_slabs()
    all_items: List[Tuple[str, str, int, bytes]] = []
    for c in cases:
        sb_bytes, _ = _build_part_a_slab(c)
        all_items.append((c.case_id, c.category, c.opcode, sb_bytes))
    for cid, sb_bytes in exec_slabs:
        all_items.append((cid, "exec_multistep", -1, sb_bytes))

    part_a_dir = SCRATCH_ROOT.joinpath("part_a")
    part_a_dir.mkdir(parents=True, exist_ok=True)

    category_counts: Dict[str, int] = {}
    opcodes_covered: set[int] = set()
    rn_parity_pass = 0
    vm_steps_exact_pass = 0
    vm_steps_known_rust_deltas: List[Dict[str, Any]] = []
    failures: List[Dict[str, Any]] = []

    def _run_one(idx: int) -> Tuple[int, str, str, int, CheckOutcome, CheckOutcome, CheckOutcome, CheckOutcome]:
        cid, cat, op, raw = all_items[idx]
        sp = part_a_dir.joinpath(f"pa_{idx:03d}_{cid}.slab")
        c_o, r_o, o0, o1 = _write_slot_and_check(sp, raw, NONCE_HEX, NONCE_BYTES, run_ref=True, run_ref_ictx1=True)
        assert o0 is not None and o1 is not None
        return (idx, cid, cat, op, c_o, r_o, o0, o1)

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(_run_one, range(len(all_items))))

    for idx, cid, cat, op, c_o, r_o, o0, o1 in results:
        category_counts[cat] = category_counts.get(cat, 0) + 1
        if 0 <= op <= 20:
            opcodes_covered.add(op)
        ok_exit = (c_o.exit_code == 0 and r_o.exit_code == 0 and o0.exit_code == 0 and o1.exit_code == 0)
        ok_rn = ok_exit and (c_o.r_n == r_o.r_n == o0.r_n == o1.r_n) and (c_o.item_count == r_o.item_count == o0.item_count)
        ok_vm = ok_rn and (c_o.vm_steps == r_o.vm_steps == o0.vm_steps) and (o1.vm_steps == 0)
        if not ok_rn:
            repro_p = save_repro(
                f"part_a_{cid}",
                all_items[idx][3],
                {"case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o0.line, "oracle_ictx1": o1.line},
            )
            failures.append({"case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o0.line, "repro": str(repro_p)})
        else:
            rn_parity_pass += 1
            if ok_vm:
                vm_steps_exact_pass += 1
            elif c_o.vm_steps == o0.vm_steps and r_o.vm_steps != c_o.vm_steps:
                vm_steps_known_rust_deltas.append(
                    {"case_id": cid, "c99_vm_steps": c_o.vm_steps, "oracle_vm_steps": o0.vm_steps, "rust_vm_steps": r_o.vm_steps}
                )
            else:
                repro_p = save_repro(
                    f"part_a_vmsteps_{cid}",
                    all_items[idx][3],
                    {"case_id": cid, "c99": c_o.line, "rust": r_o.line, "oracle": o0.line, "oracle_ictx1": o1.line},
                )
                failures.append({"case_id": cid, "reason": "vm_steps_divergence", "c99": c_o.line, "rust": r_o.line, "oracle": o0.line, "repro": str(repro_p)})

    return {
        "total_cases": len(all_items),
        "opcodes_covered_count": len(opcodes_covered),
        "all_21_opcodes_covered": len(opcodes_covered) == 21,
        "category_counts": category_counts,
        "rn_parity_pass": rn_parity_pass,
        "vm_steps_exact_pass": vm_steps_exact_pass,
        "vm_steps_rust_known_g053_pattern_count": len(vm_steps_known_rust_deltas),
        "vm_steps_rust_known_g053_samples": vm_steps_known_rust_deltas[:5],
        "failures": failures,
    }


# ---------------------------------------------------------------------------
# Part B1: Subject Reduction up to `<=` (`infer(t') <= infer(t)`), N >= 2,000
# ---------------------------------------------------------------------------

class SRCase(NamedTuple):
    family: str
    sb: B.SlabBuilder
    orig_expr: B.Expr
    stepped_expr: B.Expr
    expected_ty: B.Expr
    univ_arity: int
    check_stage_eq_kind: str  # "idf", "eqs", or "none"


def _make_iw_spec(stage: int, k_val: int, has_inf_b: bool, u_a: int, u_b: int) -> Tuple[B.Expr, B.Expr, B.Expr, B.Expr, B.Expr, B.Expr, B.Expr, B.Expr]:
    """Return (I, A, k_fin, r_fin, has_inf, B_fam, r_inf, iw_ty_at_tt)."""
    idx_ty = B.unit()
    u_a_ty = B.unit_at(stage, u_a)
    u_b_ty = B.unit_at(stage, u_b)
    a_fam = B.lam("_i", idx_ty, lambda _: u_a_ty)
    k_fin = B.lam("_i", idx_ty, lambda _: B.lam("_a", u_a_ty, lambda _: B.nat_lit(k_val)))
    r_fin = B.lam("_i", idx_ty, lambda _: B.lam("_a", u_a_ty, lambda _: B.lam("_n", B.nat(), lambda _: B.tt())))
    hi_v = B.true_v() if has_inf_b else B.false_v()
    has_inf = B.lam("_i", idx_ty, lambda _: B.lam("_a", u_a_ty, lambda _: hi_v))
    b_fam = B.lam("_i", idx_ty, lambda _: B.lam("_a", u_a_ty, lambda _: u_b_ty))
    r_inf = B.lam("_i", idx_ty, lambda _: B.lam("_a", u_a_ty, lambda _: B.lam("_b", u_b_ty, lambda _: B.tt())))
    iw_ty = B.iw(stage, idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, B.tt())
    return (idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, iw_ty)


def _gen_sr_case(rng: SplitMix64, idx: int) -> SRCase:
    fam_idx = idx % 10
    sb = B.SlabBuilder()

    if fam_idx == 0:
        # Sort(F/S, u) + strict F <= S tightening on beta-reduction!
        u = rng.randbelow(5)
        v = u + rng.randbelow(5)
        sub = rng.randbelow(3)
        if sub == 0:
            # (lam X : Sort(S, u). Lift.{u, v} X) (UnitAt(F, u)) : Sort(S, max(u, v))
            # reduces to Lift.{u, v} (UnitAt(F, u)) : Sort(F, max(u, v)) <= Sort(S, max(u, v))
            arg = B.unit_at(M.STAGE_F, u)
            orig = B.app(B.lam("X", B.sort_s(u), lambda x: B.lift(u, v, x)), arg)
            stepped = B.lift(u, v, arg)
            return SRCase("sort_f_to_s_tighten", sb, orig, stepped, B.sort_s(v), 0, "eqs")
        elif sub == 1:
            # (lam X : Sort(S, u). X) (UnitAt(F, u)) : Sort(S, u) -> UnitAt(F, u) : Sort(F, u) <= Sort(S, u)
            arg = B.unit_at(M.STAGE_F, u)
            orig = B.app(B.lam("X", B.sort_s(u), lambda x: x), arg)
            return SRCase("sort_f_to_s_tighten", sb, orig, arg, B.sort_s(u), 0, "eqs")
        else:
            # (lam X : Sort(F, u). Pi(_ : X). X) (UnitAt(F, u))
            arg = B.unit_at(M.STAGE_F, u)
            orig = B.app(B.lam("X", B.sort_f(u), lambda x: B.arrow(x, x)), arg)
            stepped = B.arrow(arg, arg)
            return SRCase("sort_f_to_s_tighten", sb, orig, stepped, B.sort_f(u), 0, "idf")

    if fam_idx == 1:
        # Lift beta: lower(lift.{u, v} A x) -> x across F and S stages and levels
        u = rng.randbelow(4)
        v = rng.randbelow(6)
        st = rng.randbelow(2)
        if st == 0:
            a_ty = B.unit_at(M.STAGE_F, u) if u > 0 else rng.choice((B.bool_t(), B.nat(), B.w64(), B.unit()))
            x_val = (
                B.tt_at(M.STAGE_F, u)
                if u > 0
                else (B.true_v() if a_ty.op == M.OP_BOOL else (B.nat_lit(rng.randbelow(4)) if a_ty.op == M.OP_NAT else (B.w64_lit(rng.rand_u64_interesting()) if a_ty.op == M.OP_WORD64 else B.tt())))
            )
            orig = B.lift_lower(B.lift_intro(u, v, a_ty, x_val))
            return SRCase("lift_beta", sb, orig, x_val, a_ty, 0, "idf")
        else:
            # Strict stage Lift: Lift.{u, v} (UnitAt(S, u)) or Lift.{u+1, v} (Sort(S, u))
            if rng.randbelow(2) == 0:
                a_ty = B.unit_at(M.STAGE_S, u)
                x_val = B.tt_at(M.STAGE_S, u)
                orig = B.lift_lower(B.lift_intro(u, v, a_ty, x_val))
                return SRCase("lift_beta", sb, orig, x_val, a_ty, 0, "eqs")
            else:
                # Lift.{u+1, v} (Sort(S, u)) containing UnitAt(F, u) via head coercion F <= S!
                a_ty = B.sort_s(u)
                x_val = B.unit_at(M.STAGE_F, u)
                orig = B.lift_lower(B.lift_intro(u + 1, v, a_ty, x_val))
                return SRCase("lift_beta", sb, orig, x_val, a_ty, 0, "eqs")

    if fam_idx == 2:
        # Pi (Lam/App) beta: dependent & higher-order functions
        sub = rng.randbelow(3)
        if sub == 0:
            # Dependent: (lam b : Bool. Bool.rec (lam _. Sort(F,0)) Nat Word64 b) b0
            b0 = B.true_v() if rng.randbelow(2) == 1 else B.false_v()
            mot = B.lam("_b", B.bool_t(), lambda _: B.sort_f(0))
            body_fn = lambda b: B.bool_rec(mot, B.nat(), B.w64(), b)
            orig = B.app(B.lam("b", B.bool_t(), body_fn), b0)
            stepped = body_fn(b0)
            return SRCase("pi_beta", sb, orig, stepped, B.sort_f(0), 0, "idf")
        elif sub == 1:
            # Higher-order: (lam f : Nat -> Nat. f (f k)) (lam n : Nat. succ n)
            k = rng.randbelow(5)
            f_arg = B.lam("n", B.nat(), lambda n: B.succ(n))
            orig = B.app(B.lam("f", B.arrow(B.nat(), B.nat()), lambda f: B.app(f, B.app(f, B.nat_lit(k)))), f_arg)
            stepped = B.app(f_arg, B.app(f_arg, B.nat_lit(k)))
            return SRCase("pi_beta", sb, orig, stepped, B.nat(), 0, "idf")
        else:
            # Polymorphic-type dependent identity applied to Word64
            w = B.w64_lit(rng.rand_u64_interesting())
            orig = B.app(B.lam("A", B.sort_f(0), lambda a: B.lam("x", a, lambda x: x)), B.w64())
            stepped = B.lam("x", B.w64(), lambda x: x)
            _ = w
            return SRCase("pi_beta", sb, orig, stepped, B.arrow(B.w64(), B.w64()), 0, "idf")

    if fam_idx == 3:
        # Sigma (fst/snd on pair) beta, including dependent snd and mixed F/S stage
        sub = rng.randbelow(3)
        if sub == 0:
            b0 = B.true_v() if rng.randbelow(2) == 1 else B.false_v()
            mot = B.lam("_b", B.bool_t(), lambda _: B.sort_f(0))
            sty = B.sigma("b", B.bool_t(), lambda b: B.bool_rec(mot, B.nat(), B.w64(), b))
            snd_v = B.w64_lit(rng.rand_u64_interesting()) if b0.op == M.OP_TRUE else B.nat_lit(rng.randbelow(4))
            pr = B.pair(sty, b0, snd_v)
            if rng.randbelow(2) == 0:
                return SRCase("sigma_beta", sb, B.fst(pr), b0, B.bool_t(), 0, "idf")
            exp_t = B.w64() if b0.op == M.OP_TRUE else B.nat()
            return SRCase("sigma_beta", sb, B.snd(pr), snd_v, exp_t, 0, "idf")
        elif sub == 1:
            # Mixed-stage Sigma(X : Sort(S, 0), EqS Unit tt tt): fst reduces to Nat : Sort(F, 0) <= Sort(S, 0)!
            sty = B.prod(B.sort_s(0), B.eqs(B.unit(), B.tt(), B.tt()))
            pr = B.pair(sty, B.nat(), B.refl_s(B.unit(), B.tt()))
            return SRCase("sigma_beta", sb, B.fst(pr), B.nat(), B.sort_s(0), 0, "eqs")
        else:
            sty = B.prod(B.w64(), B.bool_t())
            a_v = B.w64_lit(rng.rand_u64_interesting())
            b_v = B.true_v() if rng.randbelow(2) else B.false_v()
            pr = B.pair(sty, a_v, b_v)
            if rng.randbelow(2) == 0:
                return SRCase("sigma_beta", sb, B.fst(pr), a_v, B.w64(), 0, "idf")
            return SRCase("sigma_beta", sb, B.snd(pr), b_v, B.bool_t(), 0, "idf")

    if fam_idx == 4:
        # Bool.rec iota into BOTH Sort(F, w) and Sort(S, w)
        st = rng.randbelow(2)
        b_is_true = rng.randbelow(2) == 1
        b_v = B.true_v() if b_is_true else B.false_v()
        if st == 0:
            mot = B.lam("_b", B.bool_t(), lambda _: B.w64())
            bf = B.w64_lit(rng.rand_u64_interesting())
            bt = B.w64_lit(rng.rand_u64_interesting())
            orig = B.bool_rec(mot, bf, bt, b_v)
            return SRCase("bool_iota", sb, orig, bt if b_is_true else bf, B.w64(), 0, "idf")
        else:
            u = rng.randbelow(3)
            # Motive into Sort(S, u): false -> UnitAt(F, u) (tightens F <= S!), true -> UnitAt(S, u)
            mot = B.lam("_b", B.bool_t(), lambda _: B.sort_s(u))
            bf = B.unit_at(M.STAGE_F, u)
            bt = B.unit_at(M.STAGE_S, u)
            orig = B.bool_rec(mot, bf, bt, b_v)
            return SRCase("bool_iota", sb, orig, bt if b_is_true else bf, B.sort_s(u), 0, "eqs")

    if fam_idx == 5:
        # Nat.rec iota (zero and succ k) into BOTH Sort(F, w) and Sort(S, w)
        st = rng.randbelow(2)
        k = rng.randbelow(5)
        n_v = B.nat_lit(k)
        if st == 0:
            mot = B.lam("_n", B.nat(), lambda _: B.w64())
            z_v = B.w64_lit(rng.rand_u64_interesting())
            inc_v = B.w64_lit(rng.randbelow(100) + 1)
            s_v = B.lam("_k", B.nat(), lambda _: B.lam("ih", B.w64(), lambda ih: B.w64_add_lo(ih, inc_v, B.w64_lit(0))))
            orig = B.nat_rec(mot, z_v, s_v, n_v)
            if k == 0:
                stepped = z_v
            else:
                km1 = B.nat_lit(k - 1)
                stepped = B.app(s_v, km1, B.nat_rec(mot, z_v, s_v, km1))
            return SRCase("nat_iota", sb, orig, stepped, B.w64(), 0, "idf")
        else:
            # Strict motive Nat -> Sort(S, 0); zero branch returns Nat : Sort(F, 0) <= Sort(S, 0)!
            mot = B.lam("_n", B.nat(), lambda _: B.sort_s(0))
            z_v = B.nat()
            s_v = B.lam("_k", B.nat(), lambda _: B.lam("ih", B.sort_s(0), lambda ih: B.prod(B.bool_t(), ih)))
            orig = B.nat_rec(mot, z_v, s_v, n_v)
            if k == 0:
                stepped = z_v
            else:
                km1 = B.nat_lit(k - 1)
                stepped = B.app(s_v, km1, B.nat_rec(mot, z_v, s_v, km1))
            return SRCase("nat_iota", sb, orig, stepped, B.sort_s(0), 0, "eqs")

    if fam_idx == 6:
        # IW.rec iota on sup(W, a, c_fin, c_inf) across IW^f and IW^s, k_fin in {0, 1, 2}, has_inf in {False, True}
        st = rng.randbelow(2)
        k_val = rng.randbelow(3)
        has_inf_b = rng.randbelow(2) == 1
        u_a = rng.randbelow(2)
        u_b = rng.randbelow(2)
        u_w = u_a if u_a >= u_b else u_b
        w_lvl = rng.randbelow(2)
        w_inf = u_b if u_b >= w_lvl else w_lvl
        idx_ty, _a_f, _kf, _rf, _hi, _bf, _ri, iw_ty = _make_iw_spec(st, k_val, has_inf_b, u_a, u_b)
        # Build a base leaf using an IW with k=0, has_inf=False? Wait: if k_val > 0 or has_inf_b, we need sub-trees
        # of the SAME IW! Wait: if k_val > 0, every node has k_val children, so there's no finite closed tree unless
        # we use k_fin depending on a (e.g. A = Bool: false -> leaf (k=0, has_inf=False), true -> node (k=k_val, has_inf=has_inf_b))!
        a_fam = B.lam("_i", idx_ty, lambda _: B.bool_t())
        k_fin = B.lam(
            "_i", idx_ty,
            lambda _: B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.nat()), B.nat_lit(0), B.nat_lit(k_val), a)),
        )
        r_fin = B.lam("_i", idx_ty, lambda _: B.lam("_a", B.bool_t(), lambda _: B.lam("_n", B.nat(), lambda _: B.tt())))
        hi_t = B.true_v() if has_inf_b else B.false_v()
        has_inf = B.lam(
            "_i", idx_ty,
            lambda _: B.lam("a", B.bool_t(), lambda a: B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), hi_t, a)),
        )
        u_b_ty = B.unit_at(st, u_b)
        b_fam = B.lam("_i", idx_ty, lambda _: B.lam("_a", B.bool_t(), lambda _: u_b_ty))
        r_inf = B.lam("_i", idx_ty, lambda _: B.lam("_a", B.bool_t(), lambda _: B.lam("_b", u_b_ty, lambda _: B.tt())))
        iw_ty = B.iw(st, idx_ty, a_fam, k_fin, r_fin, has_inf, b_fam, r_inf, B.tt())
        u_w = u_b  # since u_a = 0 (Bool : Sort(F, 0))

        # Leaf: a = false, k = 0, has_inf = false
        leaf = B.sup(iw_ty, B.false_v(), B.tt_at(st, u_w), B.tt_at(st, u_w))
        if rng.randbelow(2) == 0:
            # Reduce on leaf
            target_w = leaf
            a_chosen = B.false_v()
            cf_chosen = B.tt_at(st, u_w)
            ci_chosen = B.tt_at(st, u_w)
            k_chosen = 0
            hi_chosen = False
        else:
            # Reduce on branch (a = true) with k_val finite children = leaf, and inf child if has_inf_b
            cf_chosen = B.fin_tuple([iw_ty] * k_val, [leaf] * k_val, stage=st, u_w=u_w)
            ci_chosen = B.lam("_b", u_b_ty, lambda _: leaf) if has_inf_b else B.tt_at(st, u_w)
            target_w = B.sup(iw_ty, B.true_v(), cf_chosen, ci_chosen)
            a_chosen = B.true_v()
            k_chosen = k_val
            hi_chosen = has_inf_b

        res_ty = B.unit_at(st, w_lvl)
        res_val = B.tt_at(st, w_lvl)
        mot = B.lam("_i", idx_ty, lambda _: B.lam("_w", iw_ty, lambda _: res_ty))

        # Build step : Pi i a cf ci ihf ihi. res_ty
        def _ch_fin_ty(a_v: B.Expr) -> B.Expr:
            return B.nat_rec(
                B.lam("_", B.nat(), lambda _: B.sort(st, u_w)),
                B.unit_at(st, u_w),
                B.lam("_m", B.nat(), lambda _: B.lam("acc", B.sort(st, u_w), lambda acc: B.prod(iw_ty, acc))),
                B.app(k_fin, B.tt(), a_v),
            )

        def _ch_inf_ty(a_v: B.Expr) -> B.Expr:
            return B.bool_rec(
                B.lam("_", B.bool_t(), lambda _: B.sort(st, u_w)),
                B.unit_at(st, u_w),
                B.arrow(u_b_ty, iw_ty),
                B.app(has_inf, B.tt(), a_v),
            )

        def _ih_fin_ty(a_v: B.Expr, cf_v: B.Expr) -> B.Expr:
            def _cf_at(m: B.Expr) -> B.Expr:
                return B.nat_rec(
                    B.lam("_", B.nat(), lambda _: B.sort(st, u_w)),
                    B.unit_at(st, u_w),
                    B.lam("_m2", B.nat(), lambda _: B.lam("acc", B.sort(st, u_w), lambda acc: B.prod(iw_ty, acc))),
                    m,
                )
            return B.app(
                B.nat_rec(
                    B.lam("m", B.nat(), lambda m: B.arrow(_cf_at(m), B.sort(st, w_lvl))),
                    B.lam("_c", B.unit_at(st, u_w), lambda _: B.unit_at(st, w_lvl)),
                    B.lam(
                        "m", B.nat(),
                        lambda m: B.lam(
                            "ih", B.arrow(_cf_at(m), B.sort(st, w_lvl)),
                            lambda ih: B.lam("c", _cf_at(B.succ(m)), lambda c: B.prod(res_ty, B.app(ih, B.snd(c)))),
                        ),
                    ),
                    B.app(k_fin, B.tt(), a_v),
                ),
                cf_v,
            )

        def _ih_inf_ty(a_v: B.Expr, ci_v: B.Expr) -> B.Expr:
            def _ci_m(b0: B.Expr) -> B.Expr:
                return B.bool_rec(
                    B.lam("_", B.bool_t(), lambda _: B.sort(st, u_w)),
                    B.unit_at(st, u_w),
                    B.arrow(u_b_ty, iw_ty),
                    b0,
                )
            return B.app(
                B.bool_rec(
                    B.lam("b0", B.bool_t(), lambda b0: B.arrow(_ci_m(b0), B.sort(st, w_inf))),
                    B.lam("_", B.unit_at(st, u_w), lambda _: B.unit_at(st, w_inf)),
                    B.lam("_f", B.arrow(u_b_ty, iw_ty), lambda _: B.arrow(u_b_ty, res_ty)),
                    B.app(has_inf, B.tt(), a_v),
                ),
                ci_v,
            )

        step = B.lam(
            "i", idx_ty,
            lambda _i: B.lam(
                "a", B.bool_t(),
                lambda a: B.lam(
                    "cf", _ch_fin_ty(a),
                    lambda cf: B.lam(
                        "ci", _ch_inf_ty(a),
                        lambda ci: B.lam(
                            "_ihf", _ih_fin_ty(a, cf),
                            lambda _: B.lam("_ihi", _ih_inf_ty(a, ci), lambda _: res_val),
                        ),
                    ),
                ),
            ),
        )
        orig = B.iw_rec(mot, step, target_w)
        # Construct exact 1-step reduced RHS: step tt a_chosen cf_chosen ci_chosen ih_fin_v ih_inf_v
        ih_elems: List[B.Expr] = []
        cur_cf = cf_chosen
        for _ in range(k_chosen):
            ih_elems.append(B.iw_rec(mot, step, B.fst(cur_cf)))
            cur_cf = B.snd(cur_cf)
        ih_fin_v = B.fin_tuple([res_ty] * k_chosen, ih_elems, stage=st, u_w=w_lvl)
        ih_inf_v = (
            B.lam("b", u_b_ty, lambda b: B.iw_rec(mot, step, B.app(ci_chosen, b)))
            if hi_chosen
            else B.tt_at(st, w_inf)
        )
        stepped = B.app(step, B.tt(), a_chosen, cf_chosen, ci_chosen, ih_fin_v, ih_inf_v)
        return SRCase("iw_iota", sb, orig, stepped, res_ty, 0, "idf" if st == M.STAGE_F else "eqs")

    if fam_idx == 7:
        # IdF (J_f) and EqS (J_s, K_s) beta reductions
        sub = rng.randbelow(3)
        val_a = B.w64_lit(rng.rand_u64_interesting())
        val_d = B.w64_lit(rng.rand_u64_interesting())
        if sub == 0:
            mot = B.lam("y", B.w64(), lambda y: B.lam("_p", B.idf(B.w64(), val_a, y), lambda _: B.w64()))
            orig = B.j_f(B.w64(), val_a, mot, val_d, val_a, B.refl_f(B.w64(), val_a))
            return SRCase("id_eq_iota", sb, orig, val_d, B.w64(), 0, "idf")
        elif sub == 1:
            # J_s with strict motive Sort(S, 0) returning Nat : Sort(F, 0) <= Sort(S, 0)
            mot = B.lam("y", B.w64(), lambda y: B.lam("_p", B.eqs(B.w64(), val_a, y), lambda _: B.sort_s(0)))
            orig = B.j_s(B.w64(), val_a, mot, B.nat(), val_a, B.refl_s(B.w64(), val_a))
            return SRCase("id_eq_iota", sb, orig, B.nat(), B.sort_s(0), 0, "eqs")
        else:
            # K_s with strict motive EqS -> Sort(S, 0) returning UnitAt(S, 0) or Bool (F <= S)
            d_expr = B.bool_t() if rng.randbelow(2) == 0 else B.unit_at(M.STAGE_S, 0)
            mot = B.lam("_e", B.eqs(B.w64(), val_a, val_a), lambda _: B.sort_s(0))
            orig = B.k_s(B.w64(), val_a, mot, d_expr, B.refl_s(B.w64(), val_a))
            return SRCase("id_eq_iota", sb, orig, d_expr, B.sort_s(0), 0, "eqs")

    if fam_idx == 8:
        # DEF zeta-unfolding (monomorphic & universe-polymorphic, including F <= S tightening)
        sub = rng.randbelow(3)
        if sub == 0:
            # DEF with declared type Sort(S, u) whose body is UnitAt(F, u) -> zeta tightens F <= S!
            u = rng.randbelow(4)
            body = B.unit_at(M.STAGE_F, u)
            imp = sb.add_import_def(B.sort_s(u), body, univ_arity=0)
            return SRCase("def_zeta", sb, B.const(imp), body, B.sort_s(u), 0, "eqs")
        elif sub == 1:
            # Universe-polymorphic DEF: id.{u} : Pi A:Sort(F,u), A -> A
            u0 = B.lparam(0)
            d_ty = B.pi("A", B.sort_f(u0), lambda a: B.arrow(a, a))
            d_bd = B.lam("A", B.sort_f(u0), lambda a: B.lam("x", a, lambda x: x))
            imp = sb.add_import_def(d_ty, d_bd, univ_arity=1)
            inst_u = rng.randbelow(5)
            orig = B.const(imp, (inst_u,))
            stepped = B.lam("A", B.sort_f(inst_u), lambda a: B.lam("x", a, lambda x: x))
            exp_ty = B.pi("A", B.sort_f(inst_u), lambda a: B.arrow(a, a))
            return SRCase("def_zeta", sb, orig, stepped, exp_ty, 0, "idf")
        else:
            # Chained DEF D0 -> D1
            w = B.w64_lit(rng.rand_u64_interesting())
            d0 = sb.add_import_def(B.w64(), w)
            d1_body = B.w64_xor(B.const(d0), B.w64_lit(0x55AA))
            d1 = sb.add_import_def(B.w64(), d1_body)
            return SRCase("def_zeta", sb, B.const(d1), d1_body, B.w64(), 0, "idf")

    # fam_idx == 9: SilVM-0 / Word64 / WordSlice / VMState iota reductions
    sub = rng.randbelow(4)
    if sub == 0:
        # w64_bin_rec at g=0 and g>0
        g_val = 0 if rng.randbelow(3) == 0 else (rng.randbelow(31) + 1)
        mot = B.lam("_g", B.w64(), lambda _: B.w64())
        base_v = B.w64_lit(rng.rand_u64_interesting())
        step_v = B.lam(
            "x", B.w64(),
            lambda x: B.lam(
                "_nz", B.idf(B.bool_t(), B.w64_eq(x, B.w64_lit(0)), B.false_v()),
                lambda _: B.lam("ih", B.w64(), lambda ih: B.w64_add_lo(ih, x, B.w64_lit(0))),
            ),
        )
        orig = B.w64_bin_rec(mot, base_v, step_v, B.w64_lit(g_val))
        if g_val == 0:
            stepped = base_v
        else:
            stepped = B.app(
                step_v,
                B.w64_lit(g_val),
                B.refl_f(B.bool_t(), B.false_v()),
                B.w64_bin_rec(mot, base_v, step_v, B.w64_lit(g_val >> 1)),
            )
        return SRCase("silvm_alu_iota", sb, orig, stepped, B.w64(), 0, "idf")
    elif sub == 1:
        # VMState projection beta
        regs = [rng.rand_u64_interesting() for _ in range(16)]
        pc0 = rng.randbelow(100)
        st0 = rng.randbelow(3)
        mem = (rng.rand_u64_interesting(), rng.rand_u64_interesting())
        mk = B.mk_ground_vm_state(mem, regs, pc=pc0, status=st0)
        which = rng.randbelow(4)
        if which == 0:
            return SRCase("silvm_alu_iota", sb, B.vm_pc(mk), B.w64_lit(pc0), B.w64(), 0, "idf")
        elif which == 1:
            return SRCase("silvm_alu_iota", sb, B.vm_status(mk), B.w64_lit(st0), B.w64(), 0, "idf")
        elif which == 2:
            rk = rng.randbelow(16)
            return SRCase("silvm_alu_iota", sb, B.vm_reg(rk, mk), B.w64_lit(regs[rk]), B.w64(), 0, "idf")
        return SRCase("silvm_alu_iota", sb, B.vm_mem(mk), B.word_slice_lit(mem), B.word_slice(), 0, "idf")
    elif sub == 2:
        # ALU literal fold iota
        a, b, c = rng.rand_u64_interesting(), rng.rand_u64_interesting(), rng.rand_u64_interesting()
        pick = rng.randbelow(8)
        if pick == 0:
            lo, _ = S.alu_add_carry(a, b, c)
            return SRCase("silvm_alu_iota", sb, B.w64_add_lo(B.w64_lit(a), B.w64_lit(b), B.w64_lit(c)), B.w64_lit(lo), B.w64(), 0, "idf")
        elif pick == 1:
            _, bo = S.alu_sub_borrow(a, b, c)
            return SRCase("silvm_alu_iota", sb, B.w64_sub_bout(B.w64_lit(a), B.w64_lit(b), B.w64_lit(c)), B.w64_lit(bo), B.w64(), 0, "idf")
        elif pick == 2:
            _, hi = S.alu_mul_wide(a, b)
            return SRCase("silvm_alu_iota", sb, B.w64_mul_hi(B.w64_lit(a), B.w64_lit(b)), B.w64_lit(hi), B.w64(), 0, "idf")
        elif pick == 3:
            lo, _ = S.alu_clmul_wide(a, b)
            return SRCase("silvm_alu_iota", sb, B.w64_clmul_lo(B.w64_lit(a), B.w64_lit(b)), B.w64_lit(lo), B.w64(), 0, "idf")
        elif pick == 4:
            return SRCase("silvm_alu_iota", sb, B.w64_clz(B.w64_lit(a)), B.w64_lit(S.alu_clz64(a)), B.w64(), 0, "idf")
        elif pick == 5:
            return SRCase("silvm_alu_iota", sb, B.w64_shl(B.w64_lit(a), B.w64_lit(b)), B.w64_lit(S.alu_shl(a, b)), B.w64(), 0, "idf")
        elif pick == 6:
            eq_b = B.true_v() if a == b else B.false_v()
            return SRCase("silvm_alu_iota", sb, B.w64_eq(B.w64_lit(a), B.w64_lit(b)), eq_b, B.bool_t(), 0, "idf")
        else:
            lt_b = B.true_v() if a < b else B.false_v()
            return SRCase("silvm_alu_iota", sb, B.w64_lt(B.w64_lit(a), B.w64_lit(b)), lt_b, B.bool_t(), 0, "idf")
    else:
        # WordSlice literal fold iota
        words = tuple(rng.rand_u64_interesting() for _ in range(rng.randbelow(5)))
        i_v = rng.randbelow(6)
        v_v = rng.rand_u64_interesting()
        pick = rng.randbelow(3)
        if pick == 0:
            return SRCase("silvm_alu_iota", sb, B.slice_len(B.word_slice_lit(words)), B.w64_lit(len(words)), B.w64(), 0, "idf")
        elif pick == 1:
            return SRCase("silvm_alu_iota", sb, B.slice_get(B.word_slice_lit(words), B.w64_lit(i_v)), B.w64_lit(S.slice_get(words, i_v)), B.w64(), 0, "idf")
        else:
            new_w = S.slice_set(words, i_v, v_v)
            return SRCase("silvm_alu_iota", sb, B.slice_set(B.word_slice_lit(words), B.w64_lit(i_v), B.w64_lit(v_v)), B.word_slice_lit(new_w), B.word_slice(), 0, "idf")


def _check_sr_in_oracle(case: SRCase) -> Tuple[bool, bool, str, bytes]:
    """Build slab with Item 0 = orig, Item 1 = stepped, Item 2 = IdF/EqS orig stepped; verify SR via RefOracle."""
    sb = case.sb
    sb.add_thm(case.expected_ty, case.orig_expr, univ_arity=case.univ_arity, name="sr_orig")
    sb.add_thm(case.expected_ty, case.stepped_expr, univ_arity=case.univ_arity, name="sr_stepped")
    if case.check_stage_eq_kind == "idf":
        sb.add_thm(
            B.idf(case.expected_ty, case.orig_expr, case.stepped_expr),
            B.refl_f(case.expected_ty, case.stepped_expr),
            univ_arity=case.univ_arity,
            name="sr_conv_idf",
        )
    elif case.check_stage_eq_kind == "eqs":
        sb.add_thm(
            B.eqs(case.expected_ty, case.orig_expr, case.stepped_expr),
            B.refl_s(case.expected_ty, case.stepped_expr),
            univ_arity=case.univ_arity,
            name="sr_conv_eqs",
        )
    built = sb.build()
    slab_bytes = built.slab_bytes
    dec = M.decode_slab(slab_bytes)

    # First verify full slab via RefOracle (verifies imports + all items + conv)
    res = RO.verify_slab_bytes(slab_bytes, NONCE_BYTES)
    if not res["ok"]:
        return (False, False, f"oracle slab reject: {res['line']}", slab_bytes)

    # Now explicitly invoke RefOracle FrameChecker to assert direct infer(t') <= infer(t)
    verified_imps: List[RO.VerifiedImport] = []
    ctx = RO.EvalCtx(verified_imps, dec.word_slices, ictx_len=0)
    for ii, imp in enumerate(dec.imports):
        ctx.reset_for_unit(ii)
        mfv_i, _ = RO._compute_mfv_and_reach(imp.nodes, (imp.type_root,) if imp.body_root is None else (imp.type_root, imp.body_root), ii)
        fc_i = RO.FrameChecker(ctx, imp.nodes, mfv_i, imp.univ_arity, False)
        t_tm, _ = fc_i.infer_node(imp.type_root, ())
        b_tm = fc_i.infer_node(imp.body_root, ())[0] if imp.body_root is not None else None
        verified_imps.append(RO.VerifiedImport(imp.kind_flags & 3, imp.univ_arity, imp.caps, imp.axiom_mask, imp.max_rank, imp.cid, t_tm, b_tm))

    m0, m1 = dec.items[0], dec.items[1]
    ctx.reset_for_unit(0)
    mfv0, _ = RO._compute_mfv_and_reach(m0.nodes, (m0.type_root, m0.body_root), 0)
    fc0 = RO.FrameChecker(ctx, m0.nodes, mfv0, m0.univ_arity, True)
    tm_t, ty_t = fc0.infer_node(m0.body_root, ())

    mfv1, _ = RO._compute_mfv_and_reach(m1.nodes, (m1.type_root, m1.body_root), 1)
    fc1 = RO.FrameChecker(ctx, m1.nodes, mfv1, m1.univ_arity, True)
    tm_tp, ty_tp = fc1.infer_node(m1.body_root, ())

    # Assert infer(t') <= infer(t) directly!
    try:
        RO.check_le(ctx, 0, ty_tp, ty_t)
    except RO.OracleError as exc:
        return (False, False, f"SR check_le(infer(t'), infer(t)) failed: {exc}", slab_bytes)

    w_t = RO.whnf_full(ctx, ty_t)
    w_tp = RO.whnf_full(ctx, ty_tp)
    strict_tightened = (
        w_t.tag == "Sort"
        and w_tp.tag == "Sort"
        and w_tp.extra[0] == M.STAGE_F
        and w_t.extra[0] == M.STAGE_S
    )

    if not RO.conv(ctx, 0, ty_t, tm_t, tm_tp):
        return (False, strict_tightened, "SR conv(ty_t, t, t') returned False", slab_bytes)

    return (True, strict_tightened, "OK", slab_bytes)


def run_part_b1(rng: SplitMix64, total_n: int, sample_3way: int, workers: int) -> Dict[str, Any]:
    family_counts: Dict[str, int] = {}
    passed = 0
    strict_f_le_s_tightenings = 0
    failures: List[Dict[str, Any]] = []
    sampled_slabs: List[Tuple[int, str, bytes]] = []
    stride = max(1, total_n // max(1, sample_3way))

    for i in range(total_n):
        c = _gen_sr_case(rng, i)
        ok, tightened, msg, slab_bytes = _check_sr_in_oracle(c)
        family_counts[c.family] = family_counts.get(c.family, 0) + 1
        if ok:
            passed += 1
            if tightened:
                strict_f_le_s_tightenings += 1
            if len(sampled_slabs) < sample_3way and (i % stride == 0):
                sampled_slabs.append((i, c.family, slab_bytes))
        else:
            rp = save_repro(f"b1_sr_{i}_{c.family}", slab_bytes, {"idx": i, "family": c.family, "msg": msg})
            failures.append({"idx": i, "family": c.family, "msg": msg, "repro": str(rp)})
            if len(failures) >= 10:
                break

    # Verify stratified sample of >= 250 SR slabs 3-way (C99 == Rust == RefOracle)
    b1_dir = SCRATCH_ROOT.joinpath("part_b1")
    b1_dir.mkdir(parents=True, exist_ok=True)
    slot_paths = [b1_dir.joinpath(f"slot_{w:02d}.slab") for w in range(workers)]

    def _run_sample(task: Tuple[int, int, str, bytes]) -> Tuple[int, str, CheckOutcome, CheckOutcome, CheckOutcome]:
        t_idx, orig_i, fam, raw = task
        sp = slot_paths[t_idx % workers]
        # Dedicated per-task file avoids cross-thread slot reuse race!
        p = b1_dir.joinpath(f"sr_{orig_i:04d}.slab")
        c_o, r_o, o_o, _ = _write_slot_and_check(p, raw, NONCE_HEX, NONCE_BYTES, run_ref=True)
        assert o_o is not None
        return (orig_i, fam, c_o, r_o, o_o)

    sample_3way_pass = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        s_results = list(ex.map(_run_sample, [(ti, oi, fm, rw) for ti, (oi, fm, rw) in enumerate(sampled_slabs)]))

    for orig_i, fam, c_o, r_o, o_o in s_results:
        if c_o.exit_code == 0 and outcomes_match_exact(c_o, r_o) and outcomes_match_exact(c_o, o_o):
            sample_3way_pass += 1
        else:
            raw_match = [rw for oi, _fm, rw in sampled_slabs if oi == orig_i][0]
            rp = save_repro(
                f"b1_3way_{orig_i}_{fam}",
                raw_match,
                {"idx": orig_i, "family": fam, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line},
            )
            failures.append({"idx": orig_i, "family": fam, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line, "repro": str(rp)})

    # Cleanup temp sr_*.slab files to keep disk clean
    for p in b1_dir.glob("sr_*.slab"):
        try:
            p.unlink()
        except OSError:
            pass

    return {
        "total_cases": total_n,
        "passed": passed,
        "strict_f_le_s_tightenings": strict_f_le_s_tightenings,
        "family_counts": family_counts,
        "sample_3way_total": len(sampled_slabs),
        "sample_3way_pass": sample_3way_pass,
        "failures": failures,
    }


# ---------------------------------------------------------------------------
# Part B2: Lazy-vs-Eager DEF & Eta Confluence (N >= 1,500, Full 3-Way Parity)
# ---------------------------------------------------------------------------

def _gen_b2_case(rng: SplitMix64, idx: int) -> Tuple[str, int, bytes]:
    """Generate a DEF/eta conversion slab; returns (category, expected_exit, slab_bytes)."""
    cat_idx = idx % 8
    sb = B.SlabBuilder()

    if cat_idx == 0:
        # Lazy DEF same-head spine conversion (convertible args, no unfolding needed)
        v1 = rng.rand_u64_interesting()
        v2 = rng.rand_u64_interesting()
        f_ty = B.arrow(B.w64(), B.arrow(B.w64(), B.w64()))
        f_bd = B.lam("x", B.w64(), lambda x: B.lam("y", B.w64(), lambda y: B.w64_xor(x, y)))
        imp_f = sb.add_import_def(f_ty, f_bd)
        lhs = B.app(B.const(imp_f), B.w64_add_lo(B.w64_lit(v1), B.w64_lit(0), B.w64_lit(0)), B.w64_lit(v2))
        rhs = B.app(B.const(imp_f), B.w64_lit(v1), B.w64_xor(B.w64_lit(v2), B.w64_lit(0)))
        sb.add_thm(B.idf(B.w64(), lhs, rhs), B.refl_f(B.w64(), rhs), name="def_lazy_same_head")
        return ("def_lazy_same_head", 0, sb.build().slab_bytes)

    if cat_idx == 1:
        # Lazy DEF fallback: same head with UNEQUAL args, but body is constant so unfolding equalizes!
        # Plus occasional genuinely unequal negative case (exit 1, ERR CONV 701)
        a = rng.rand_u64_interesting()
        b = (a ^ 0x1) & MASK64
        c_val = rng.rand_u64_interesting()
        if rng.randbelow(4) != 0:
            d_ty = B.arrow(B.w64(), B.w64())
            d_bd = B.lam("_x", B.w64(), lambda _: B.w64_lit(c_val))
            imp = sb.add_import_def(d_ty, d_bd)
            lhs = B.app(B.const(imp), B.w64_lit(a))
            rhs = B.app(B.const(imp), B.w64_lit(b))
            sb.add_thm(B.idf(B.w64(), lhs, rhs), B.refl_f(B.w64(), rhs), name="def_const_fallback_ok")
            return ("def_lazy_fallback_ok", 0, sb.build().slab_bytes)
        else:
            d_ty = B.arrow(B.w64(), B.w64())
            d_bd = B.lam("x", B.w64(), lambda x: x)
            imp = sb.add_import_def(d_ty, d_bd)
            lhs = B.app(B.const(imp), B.w64_lit(a))
            rhs = B.app(B.const(imp), B.w64_lit(b))
            sb.add_thm(B.idf(B.w64(), lhs, rhs), B.refl_f(B.w64(), rhs), name="def_unequal_neg")
            return ("def_lazy_unequal_neg", 1, sb.build().slab_bytes)

    if cat_idx == 2:
        # Asymmetric DEF chains imp1 > imp2 and imp2 > imp1, including universe polymorphism
        u0 = B.lparam(0)
        id_ty = B.pi("A", B.sort_f(u0), lambda a: B.arrow(a, a))
        id_bd = B.lam("A", B.sort_f(u0), lambda a: B.lam("x", a, lambda x: x))
        d0 = sb.add_import_def(id_ty, id_bd, univ_arity=1)
        d1_bd = B.lam("A", B.sort_f(u0), lambda a: B.lam("x", a, lambda x: B.app(B.const(d0, (u0,)), a, x)))
        d1 = sb.add_import_def(id_ty, d1_bd, univ_arity=1)
        d2_bd = B.lam("A", B.sort_f(u0), lambda a: B.lam("x", a, lambda x: B.app(B.const(d1, (u0,)), a, x)))
        d2 = sb.add_import_def(id_ty, d2_bd, univ_arity=1)
        w = B.w64_lit(rng.rand_u64_interesting())
        swap = rng.randbelow(2) == 1
        e_hi = B.app(B.const(d2, (0,)), B.w64(), w)
        e_lo = B.app(B.const(d0, (0,)), B.w64(), w)
        lhs, rhs = (e_lo, e_hi) if swap else (e_hi, e_lo)
        sb.add_thm(B.idf(B.w64(), lhs, rhs), B.refl_f(B.w64(), w), name="def_asym_chain")
        return ("def_asym_poly_chain", 0, sb.build().slab_bytes)

    if cat_idx == 3:
        # Pi-eta: open neutral f == lam x. f x, and 2-arg f == lam x y. f x y
        sub = rng.randbelow(3)
        if sub == 0:
            dom, cod = rng.choice(((B.nat(), B.bool_t()), (B.w64(), B.w64()), (B.bool_t(), B.nat())))
            ft = B.arrow(dom, cod)
            ty = B.pi("f", ft, lambda f: B.idf(ft, f, B.lam("x", dom, lambda x: B.app(f, x))))
            pf = B.lam("f", ft, lambda f: B.refl_f(ft, f))
            sb.add_thm(ty, pf, name="pi_eta_open")
        elif sub == 1:
            # 2-arg curried Pi-eta
            ft = B.arrow(B.bool_t(), B.arrow(B.nat(), B.w64()))
            ty = B.pi("f", ft, lambda f: B.idf(ft, f, B.lam("b", B.bool_t(), lambda b: B.lam("n", B.nat(), lambda n: B.app(f, b, n)))))
            pf = B.lam("f", ft, lambda f: B.refl_f(ft, f))
            sb.add_thm(ty, pf, name="pi_eta_2arg")
        else:
            # Pi-eta with DEF function
            ft = B.arrow(B.w64(), B.w64())
            c = B.w64_lit(rng.rand_u64_interesting())
            d_fn = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, c, B.w64_lit(0))))
            lhs = B.const(d_fn)
            rhs = B.lam("z", B.w64(), lambda z: B.app(B.const(d_fn), z))
            sb.add_thm(B.idf(ft, lhs, rhs), B.refl_f(ft, lhs), name="pi_eta_def")
        return ("pi_eta", 0, sb.build().slab_bytes)

    if cat_idx == 4:
        # Sigma-eta: open neutral p == pair(Sigma, fst p, snd p) (dependent & mixed F/S)
        sub = rng.randbelow(3)
        if sub == 0:
            sty = B.prod(B.w64(), B.bool_t())
            ty = B.pi("p", sty, lambda p: B.idf(sty, p, B.pair(sty, B.fst(p), B.snd(p))))
            pf = B.lam("p", sty, lambda p: B.refl_f(sty, p))
            sb.add_thm(ty, pf, name="sigma_eta_nondep")
        elif sub == 1:
            mot = B.lam("_b", B.bool_t(), lambda _: B.sort_f(0))
            sty = B.sigma("b", B.bool_t(), lambda b: B.bool_rec(mot, B.nat(), B.w64(), b))
            ty = B.pi("p", sty, lambda p: B.idf(sty, p, B.pair(sty, B.fst(p), B.snd(p))))
            pf = B.lam("p", sty, lambda p: B.refl_f(sty, p))
            sb.add_thm(ty, pf, name="sigma_eta_dep")
        else:
            # Mixed F/S Sigma-eta using EqS
            sty = B.prod(B.bool_t(), B.eqs(B.unit(), B.tt(), B.tt()))
            ty = B.pi("p", sty, lambda p: B.eqs(sty, p, B.pair(sty, B.fst(p), B.snd(p))))
            pf = B.lam("p", sty, lambda p: B.refl_s(sty, p))
            sb.add_thm(ty, pf, name="sigma_eta_strict")
        return ("sigma_eta", 0, sb.build().slab_bytes)

    if cat_idx == 5:
        # Unit-eta: x == y, x == tt, f x == g y, UnitAt(F, u)
        sub = rng.randbelow(3)
        if sub == 0:
            ty = B.pi("x", B.unit(), lambda x: B.pi("y", B.unit(), lambda y: B.idf(B.unit(), x, y)))
            pf = B.lam("x", B.unit(), lambda x: B.lam("y", B.unit(), lambda _y: B.refl_f(B.unit(), B.tt())))
            sb.add_thm(ty, pf, name="unit_eta_xy")
        elif sub == 1:
            ft = B.arrow(B.nat(), B.unit())
            ty = B.pi("f", ft, lambda f: B.pi("g", ft, lambda g: B.idf(ft, f, g)))
            pf = B.lam("f", ft, lambda f: B.lam("g", ft, lambda _g: B.refl_f(ft, f)))
            sb.add_thm(ty, pf, name="unit_eta_fn")
        else:
            u = rng.randbelow(5) + 1
            ut = B.unit_at(M.STAGE_F, u)
            ty = B.pi("x", ut, lambda x: B.idf(ut, x, B.tt_at(M.STAGE_F, u)))
            pf = B.lam("x", ut, lambda x: B.refl_f(ut, x))
            sb.add_thm(ty, pf, name="unit_at_f_eta")
        return ("unit_eta", 0, sb.build().slab_bytes)

    if cat_idx == 6:
        # Lift-eta & Lift level-max conversion (positive & negative)
        u = rng.randbelow(4)
        v = u + rng.randbelow(4)
        sub = rng.randbelow(4)
        if sub == 0:
            lt = B.lift(u, v, B.unit_at(M.STAGE_F, u))
            ty = B.pi("e", lt, lambda e: B.idf(lt, e, B.lift_intro(u, v, B.unit_at(M.STAGE_F, u), B.lift_lower(e))))
            pf = B.lam("e", lt, lambda e: B.refl_f(lt, e))
            sb.add_thm(ty, pf, name="lift_eta_f")
            return ("lift_eta", 0, sb.build().slab_bytes)
        elif sub == 1:
            # Lift.{u, v1} A == Lift.{u, v2} A when v1 <= u and v2 <= u (both max to u!)
            u_hi = rng.randbelow(4) + 2
            v1 = rng.randbelow(u_hi + 1)
            v2 = rng.randbelow(u_hi + 1)
            a_ty = B.unit_at(M.STAGE_F, u_hi)
            l1 = B.lift(u_hi, v1, a_ty)
            l2 = B.lift(u_hi, v2, a_ty)
            sb.add_thm(B.idf(B.sort_f(u_hi), l1, l2), B.refl_f(B.sort_f(u_hi), l1), name="lift_max_eq_ok")
            return ("lift_eta", 0, sb.build().slab_bytes)
        elif sub == 2:
            # Strict Lift-eta
            a_ty = B.unit_at(M.STAGE_S, u)
            lt = B.lift(u, v, a_ty)
            ty = B.pi("e", lt, lambda e: B.eqs(lt, e, B.lift_intro(u, v, a_ty, B.lift_lower(e))))
            pf = B.lam("e", lt, lambda e: B.refl_s(lt, e))
            sb.add_thm(ty, pf, name="lift_eta_s")
            return ("lift_eta", 0, sb.build().slab_bytes)
        else:
            # Negative: Lift.{0, 1} Nat != Lift.{0, 2} Nat (ERR CONV 701)
            l1 = B.lift(0, 1, B.nat())
            l2 = B.lift(0, 2, B.nat())
            sb.add_thm(B.idf(B.sort_f(2), l1, l2), B.refl_f(B.sort_f(2), l1), name="lift_max_neq_neg")
            return ("lift_eta_neg", 1, sb.build().slab_bytes)

    # cat_idx == 7: Negative non-eta guards (Bool, Nat, VMState, IdF, EqS, Sort(F)!=Sort(S) in conv)
    sub = rng.randbelow(5)
    if sub == 0:
        # No Bool-eta: b != Bool.rec (lam _. Bool) false true b
        ty = B.pi("b", B.bool_t(), lambda b: B.idf(B.bool_t(), b, B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), B.true_v(), b)))
        pf = B.lam("b", B.bool_t(), lambda b: B.refl_f(B.bool_t(), b))
        sb.add_thm(ty, pf, name="no_bool_eta")
    elif sub == 1:
        # No VMState-eta in conv
        ty = B.pi(
            "s", B.vm_state(),
            lambda s: B.idf(
                B.vm_state(),
                s,
                B.mk_vm_state(B.vm_pc(s), B.vm_status(s), [B.vm_reg(k, s) for k in range(16)], B.vm_mem(s)),
            ),
        )
        pf = B.lam("s", B.vm_state(), lambda s: B.refl_f(B.vm_state(), s))
        sb.add_thm(ty, pf, name="no_vmstate_eta")
    elif sub == 2:
        # No IdF-eta (K_f): p != reflF
        ty = B.pi("p", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda p: B.idf(B.idf(B.bool_t(), B.true_v(), B.true_v()), p, B.refl_f(B.bool_t(), B.true_v())))
        pf = B.lam("p", B.idf(B.bool_t(), B.true_v(), B.true_v()), lambda p: B.refl_f(B.idf(B.bool_t(), B.true_v(), B.true_v()), p))
        sb.add_thm(ty, pf, name="no_idf_eta")
    elif sub == 3:
        # No EqS-eta in conv: e != reflS (K_s is propositional, not definitional)
        et = B.eqs(B.bool_t(), B.true_v(), B.true_v())
        ty = B.pi("e", et, lambda e: B.eqs(et, e, B.refl_s(B.bool_t(), B.true_v())))
        pf = B.lam("e", et, lambda e: B.refl_s(et, e))
        sb.add_thm(ty, pf, name="no_eqs_eta")
    else:
        # No F<=S coercion inside conv: EqS (Sort(S, 1)) (Sort(F, 0)) (Sort(S, 0))
        u = rng.randbelow(4)
        sb.add_thm(B.eqs(B.sort_s(u + 1), B.sort_f(u), B.sort_s(u)), B.refl_s(B.sort_s(u + 1), B.sort_f(u)), name="no_sort_f_eq_s_conv")
    return ("non_eta_neg_guard", 1, sb.build().slab_bytes)


def run_part_b2(rng: SplitMix64, total_n: int, workers: int) -> Dict[str, Any]:
    b2_dir = SCRATCH_ROOT.joinpath("part_b2")
    b2_dir.mkdir(parents=True, exist_ok=True)
    items = [_gen_b2_case(rng, i) for i in range(total_n)]

    cat_counts: Dict[str, int] = {}
    ok_cases = 0
    neg_cases = 0
    parity_pass = 0
    failures: List[Dict[str, Any]] = []

    def _worker_batch(worker_id: int) -> List[Tuple[int, str, int, CheckOutcome, CheckOutcome, CheckOutcome]]:
        slot_p = b2_dir.joinpath(f"slot_{worker_id:02d}.slab")
        out_batch: List[Tuple[int, str, int, CheckOutcome, CheckOutcome, CheckOutcome]] = []
        for idx in range(worker_id, total_n, workers):
            cat, exp_ec, raw = items[idx]
            c_o, r_o, o_o, _ = _write_slot_and_check(slot_p, raw, NONCE_HEX, NONCE_BYTES, run_ref=True)
            assert o_o is not None
            out_batch.append((idx, cat, exp_ec, c_o, r_o, o_o))
        return out_batch

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        batches = list(ex.map(_worker_batch, range(workers)))

    for batch in batches:
        for idx, cat, exp_ec, c_o, r_o, o_o in batch:
            cat_counts[cat] = cat_counts.get(cat, 0) + 1
            if exp_ec == 0:
                ok_cases += 1
            else:
                neg_cases += 1
            good = (
                c_o.exit_code == exp_ec
                and outcomes_match_exact(c_o, r_o)
                and outcomes_match_exact(c_o, o_o)
            )
            if good:
                parity_pass += 1
            else:
                rp = save_repro(
                    f"b2_{idx}_{cat}",
                    items[idx][2],
                    {"idx": idx, "cat": cat, "exp_exit": exp_ec, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line},
                )
                failures.append({"idx": idx, "cat": cat, "exp_exit": exp_ec, "c99": c_o.line, "rust": r_o.line, "oracle": o_o.line, "repro": str(rp)})

    for p in b2_dir.glob("slot_*.slab"):
        try:
            p.unlink()
        except OSError:
            pass

    return {
        "total_cases": total_n,
        "ok_cases": ok_cases,
        "neg_cases": neg_cases,
        "parity_3way_pass": parity_pass,
        "category_counts": cat_counts,
        "failures": failures[:20],
        "failure_count": len(failures),
    }


# ---------------------------------------------------------------------------
# Part B3: Deterministic Exit-2 BUDGET Termination (N >= 1,500 across 801..805)
# ---------------------------------------------------------------------------

_B803_IMP_BASE_CACHE: Optional[Tuple[List[M.DagNode], bytes]] = None


def _get_b803_imp_base() -> Tuple[List[M.DagNode], bytes]:
    """Precompute a 4100-deep OP_PI DAG + its top canon_hash once (avoids 4100x BLAKE3 per slab)."""
    global _B803_IMP_BASE_CACHE
    if _B803_IMP_BASE_CACHE is not None:
        return _B803_IMP_BASE_CACHE
    nodes: List[M.DagNode] = [M.DagNode(M.OP_UNIT)]
    h_unit = M.blake3_keyed_hash(M.K_NODE, bytes([M.OP_UNIT]))
    cur_h = h_unit
    for i in range(4100):
        nodes.append(M.DagNode(M.OP_PI, (M.TermRef.inline_prim(2), M.TermRef.local(i))))
        cur_h = M.blake3_keyed_hash(M.K_NODE, bytes([M.OP_PI]) + h_unit + cur_h)
    _B803_IMP_BASE_CACHE = (nodes, cur_h)
    return _B803_IMP_BASE_CACHE


def _build_budget_803_slab(rng: SplitMix64, variant: int) -> bytes:
    """Iterative deep-DAG builder hitting ERR BUDGET 803 (stack_depth > 4096) in < 2 ms."""
    depth = 4110 + rng.randbelow(200)
    kind = variant % 7

    if kind == 0:
        # Deep Succ tower: succ(succ(...zero...)) : Nat
        nodes: List[M.DagNode] = [M.DagNode(M.OP_NAT), M.DagNode(M.OP_ZERO)]
        prev = 1
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_SUCC, (M.TermRef.local(prev),)))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    if kind == 1:
        # Deep Alu XOR chain: xor(xor(...w0, w1), w1) : Word64
        w0 = rng.rand_u64_interesting()
        w1 = rng.rand_u64_interesting()
        nodes = [M.DagNode(M.OP_WORD64), M.DagNode(M.OP_W64_LIT, (), w0), M.DagNode(M.OP_W64_LIT, (), w1)]
        prev = 1
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_W64_XOR, (M.TermRef.local(prev), M.TermRef.local(2))))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    if kind == 2:
        # Deep App chain: f(f(...zero))
        nodes = [
            M.DagNode(M.OP_NAT),
            M.DagNode(M.OP_LAM, (M.TermRef.inline_prim(7), M.TermRef.inline_var(0))),
            M.DagNode(M.OP_ZERO),
        ]
        prev = 2
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_APP, (M.TermRef.local(1), M.TermRef.local(prev))))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    if kind == 3:
        # Deep Lift_lower(Lift_intro(...)) chain
        nodes = [M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT)]
        prev = 1
        l0 = M.Level.const(0)
        for _ in range(depth // 2 + 4):
            li = len(nodes)
            nodes.append(M.DagNode(M.OP_LIFT_INTRO, (M.TermRef.inline_prim(2), M.TermRef.local(prev)), (l0, l0)))
            nodes.append(M.DagNode(M.OP_LIFT_LOWER, (M.TermRef.local(li),)))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    if kind == 4:
        # Deep Pi tower: Unit -> Unit -> ... -> Unit : Sort(F, 0)
        nodes = [M.DagNode(M.OP_SORT, (), (M.STAGE_F, M.Level.const(0))), M.DagNode(M.OP_UNIT)]
        prev = 1
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_PI, (M.TermRef.inline_prim(2), M.TermRef.local(prev))))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    if kind == 5:
        # Deep BoolRec chain
        nodes = [
            M.DagNode(M.OP_BOOL),
            M.DagNode(M.OP_LAM, (M.TermRef.inline_prim(4), M.TermRef.inline_prim(4))),
            M.DagNode(M.OP_TRUE),
        ]
        prev = 2
        for _ in range(depth):
            nodes.append(M.DagNode(M.OP_BOOL_REC, (M.TermRef.local(1), M.TermRef.inline_prim(5), M.TermRef.inline_prim(6), M.TermRef.local(prev))))
            prev = len(nodes) - 1
        za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, tuple(nodes), 0, prev),))
        return za

    # kind == 6: ImportSig stack overflow propagation -> MUST exit 2 (ERR BUDGET 803, NOT IMPORT 408!)
    base_nodes, cur_h = _get_b803_imp_base()
    imp_nodes = list(base_nodes)
    h_unit = M.blake3_keyed_hash(M.K_NODE, bytes([M.OP_UNIT]))
    prev = len(imp_nodes) - 1
    extra = depth - 4100
    for _ in range(extra):
        imp_nodes.append(M.DagNode(M.OP_PI, (M.TermRef.inline_prim(2), M.TermRef.local(prev))))
        prev = len(imp_nodes) - 1
        cur_h = M.blake3_keyed_hash(M.K_NODE, bytes([M.OP_PI]) + h_unit + cur_h)
    imp = M.ImportSigSpec(M.compute_claim_cid(0, 0, 0, cur_h), 0, 0, 0, 0, M.KIND_THM, tuple(imp_nodes), prev, None)
    m_nodes = (M.DagNode(M.OP_UNIT), M.DagNode(M.OP_TT))
    za, _ = M.encode_zone_a((M.ItemSpec(M.KIND_THM, 0, 0, 0, m_nodes, 0, 1),), (imp,))
    return za


def _build_budget_804_slab(rng: SplitMix64, variant: int) -> bytes:
    """Slice-word exhaustion slabs hitting ERR BUDGET 804 (live_slice_words > 2^23 = 8,388,608)."""
    kind = variant % 4
    cap = 1 << 21  # 2,097,152

    if kind == 0:
        # slice_zero(cap) + 4 in-bounds slice_set calls = 5 * 2^21 = 10,485,760 > 2^23
        v_a = rng.rand_u64_interesting()
        v_b = rng.rand_u64_interesting()
        sb = B.SlabBuilder()
        s0 = B.slice_zero(B.w64_lit(cap))
        cur = s0
        for step_i in range(4):
            cur = B.slice_set(cur, B.w64_lit(step_i), B.w64_lit(v_a if (step_i & 1) == 0 else v_b))
        sb.add_thm(B.idf(B.w64(), B.slice_len(cur), B.w64_lit(cap)), B.refl_f(B.w64(), B.w64_lit(cap)))
        return sb.build().slab_bytes

    if kind == 1:
        # 5 distinct slice_zero(cap) allocations summed in a single item
        extra = rng.randbelow(1000)
        sb = B.SlabBuilder()
        acc = B.w64_lit(0)
        for j in range(5):
            sz = B.slice_zero(B.w64_lit(cap - 10 + j + extra))
            acc = B.w64_add_lo(acc, B.slice_len(sz), B.w64_lit(0))
        sb.add_thm(B.idf(B.w64(), acc, B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
        return sb.build().slab_bytes

    if kind == 2:
        # SilVM-0 STORE_MEM via 4 sequential silvm_step calls on a 2^21-word slice_zero memory
        asm = S.SilVMAssembler()
        asm.store_mem(0, 1)
        prog = asm.assemble()
        sb = B.SlabBuilder()
        p_e = B.word_slice_lit(prog)
        i_e = B.word_slice_lit(())
        m0 = B.slice_zero(B.w64_lit(cap))
        r_vals = [B.w64_lit(0), B.w64_lit(rng.rand_u64_interesting())] + [B.w64_lit(0)] * 14
        st = B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), r_vals, m0)
        for j in range(4):
            st = B.silvm_step(p_e, i_e, B.mk_vm_state(B.w64_lit(0), B.w64_lit(0), [B.w64_lit(j), B.w64_lit(j + 1)] + [B.w64_lit(0)] * 14, B.vm_mem(st)))
        sb.add_thm(B.idf(B.w64(), B.vm_pc(st), B.w64_lit(1)), B.refl_f(B.w64(), B.w64_lit(1)))
        return sb.build().slab_bytes

    # kind == 3: ImportSig DEF budget 804 propagation (body reflF forces conv -> slice_zero + 4 slice_set!)
    sb = B.SlabBuilder()
    s0 = B.slice_zero(B.w64_lit(cap))
    cur = s0
    for j in range(4):
        cur = B.slice_set(cur, B.w64_lit(j), B.w64_lit(j + 42))
    imp_ty = B.idf(B.w64(), B.slice_len(cur), B.w64_lit(cap))
    sb.add_import_def(imp_ty, B.refl_f(B.w64(), B.w64_lit(cap)))
    sb.add_thm(B.unit(), B.tt())
    return sb.build().slab_bytes


def _build_budget_801_802_slab(rng: SplitMix64, variant: int) -> bytes:
    """Exponential DEF / Nat.rec / w64_bin_rec growth slabs hitting ERR BUDGET 801 or 802."""
    kind = variant % 4

    if kind == 0:
        # Exponential DEF doubling chain: d_0(x) = w64_add_lo(x, 1, 0), d_{k}(x) = d_{k-1}(d_{k-1}(x))
        # Depth 22 => 2^22 = 4,194,304 calls -> hits 801/802 in ~50 ms!
        levels = 22 + rng.randbelow(3)
        sb = B.SlabBuilder()
        ft = B.arrow(B.w64(), B.w64())
        c = B.w64_lit((rng.randbelow(15) + 1))
        prev = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, c, B.w64_lit(0))))
        for _ in range(levels):
            p_h = prev
            prev = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x, ph=p_h: B.app(B.const(ph), B.app(B.const(ph), x))))
        call_e = B.app(B.const(prev), B.w64_lit(0))
        sb.add_thm(B.idf(B.w64(), call_e, B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
        return sb.build().slab_bytes

    if kind == 1:
        # Nat.rec exponential doubling of a binary tree of XORs (shallow stack <= 25, 2^22 steps/slots!)
        # f_0(x) = xor(x, 1); f_{k+1}(x) = xor(f_k(x), f_k(x))
        k = 22 + rng.randbelow(3)
        sb = B.SlabBuilder()
        ft = B.arrow(B.w64(), B.w64())
        mot = B.lam("_n", B.nat(), lambda _: ft)
        base = B.lam("x", B.w64(), lambda x: B.w64_xor(x, B.w64_lit(1)))
        step = B.lam(
            "_n", B.nat(),
            lambda _: B.lam("f", ft, lambda f: B.lam("x", B.w64(), lambda x: B.w64_xor(B.app(f, x), B.app(f, x)))),
        )
        fn_e = B.nat_rec(mot, base, step, B.nat_lit(k))
        sb.add_thm(B.idf(B.w64(), B.app(fn_e, B.w64_lit(rng.randbelow(100))), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
        return sb.build().slab_bytes

    if kind == 2:
        # w64_bin_rec exponential tree (shallow stack <= 25, 2^22 steps/slots!)
        bits = 22 + rng.randbelow(3)
        g_val = (1 << bits) - 1
        sb = B.SlabBuilder()
        ft = B.arrow(B.w64(), B.w64())
        mot = B.lam("_g", B.w64(), lambda _: ft)
        base = B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, B.w64_lit(1), B.w64_lit(0)))
        step = B.lam(
            "g", B.w64(),
            lambda g: B.lam(
                "_nz", B.idf(B.bool_t(), B.w64_eq(g, B.w64_lit(0)), B.false_v()),
                lambda _: B.lam("f", ft, lambda f: B.lam("x", B.w64(), lambda x: B.w64_xor(B.app(f, x), B.app(f, x)))),
            ),
        )
        fn_e = B.w64_bin_rec(mot, base, step, B.w64_lit(g_val))
        sb.add_thm(B.idf(B.w64(), B.app(fn_e, B.w64_lit(0)), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
        return sb.build().slab_bytes

    # kind == 3: ImportSig DEF exponential budget propagation (must exit 2, NOT IMPORT 408)
    sb = B.SlabBuilder()
    ft = B.arrow(B.w64(), B.w64())
    prev = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x: B.w64_add_lo(x, B.w64_lit(1), B.w64_lit(0))))
    for _ in range(23):
        p_h = prev
        prev = sb.add_import_def(ft, B.lam("x", B.w64(), lambda x, ph=p_h: B.w64_xor(B.app(B.const(ph), x), B.app(B.const(ph), x))))
    call_e = B.app(B.const(prev), B.w64_lit(0))
    sb.add_import_def(B.idf(B.w64(), call_e, B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    sb.add_thm(B.unit(), B.tt())
    return sb.build().slab_bytes


def _build_budget_805_slab(rng: SplitMix64, variant: int) -> bytes:
    """SilVM-0 step exhaustion slabs hitting ERR BUDGET 805 (slab_vm_steps > 2^30)."""
    asm = S.SilVMAssembler()
    asm.br_if(0, 0)
    prog = asm.assemble()
    regs0 = [1] + [0] * 15
    cap_vm = 1 << 30

    sb = B.SlabBuilder()
    p_e = B.word_slice_lit(prog)
    i_e = B.word_slice_lit(())
    s0_e = B.mk_ground_vm_state((), regs0, pc=0, status=0)

    if variant % 3 == 0:
        # Single item gas = 2^30 + 1 + rand
        gas = cap_vm + 1 + rng.randbelow(1000)
        ex_e = B.silvm_exec(p_e, i_e, s0_e, B.w64_lit(gas))
        sb.add_thm(B.idf(B.w64(), B.vm_pc(ex_e), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    elif variant % 3 == 1:
        # Cumulative across 2 items: 2^29 + (2^29 + 1) = 2^30 + 1
        g1 = 1 << 29
        g2 = (1 << 29) + 1
        ex1 = B.silvm_exec(p_e, i_e, s0_e, B.w64_lit(g1))
        ex2 = B.silvm_exec(p_e, i_e, s0_e, B.w64_lit(g2))
        sb.add_thm(B.idf(B.w64(), B.vm_pc(ex1), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
        sb.add_thm(B.idf(B.w64(), B.vm_pc(ex2), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    else:
        # gas = W64_MAX
        ex_e = B.silvm_exec(p_e, i_e, s0_e, B.w64_lit(W64_MAX))
        sb.add_thm(B.idf(B.w64(), B.vm_pc(ex_e), B.w64_lit(0)), B.refl_f(B.w64(), B.w64_lit(0)))
    return sb.build().slab_bytes


def run_part_b3(rng: SplitMix64, total_n: int, workers: int) -> Dict[str, Any]:
    b3_dir = SCRATCH_ROOT.joinpath("part_b3")
    b3_dir.mkdir(parents=True, exist_ok=True)

    # Distribution across all 5 budget codes (801..805) summing to total_n (>= 1,500)
    n_805 = 10 if total_n >= 1500 else max(2, total_n // 100)
    n_801_802 = 50 if total_n >= 1500 else max(4, total_n // 30)
    n_804 = 240 if total_n >= 1500 else max(8, total_n // 6)
    n_803 = total_n - n_805 - n_801_802 - n_804

    specs: List[Tuple[str, bytes]] = []
    for i in range(n_803):
        specs.append(("budget_803_stack", _build_budget_803_slab(rng, i)))
    for i in range(n_804):
        specs.append(("budget_804_slice", _build_budget_804_slab(rng, i)))
    for i in range(n_801_802):
        specs.append(("budget_801_802_exp", _build_budget_801_802_slab(rng, i)))
    for i in range(n_805):
        specs.append(("budget_805_vm", _build_budget_805_slab(rng, i)))

    code_counts_c99: Dict[str, int] = {}
    code_counts_rust: Dict[str, int] = {}
    exit2_both = 0
    exact_code_parity = 0
    failures: List[Dict[str, Any]] = []

    def _worker_batch(worker_id: int) -> List[Tuple[int, str, CheckOutcome, CheckOutcome]]:
        slot_p = b3_dir.joinpath(f"slot_{worker_id:02d}.slab")
        out_b: List[Tuple[int, str, CheckOutcome, CheckOutcome]] = []
        for idx in range(worker_id, len(specs), workers):
            cat, raw = specs[idx]
            c_o, r_o, _, _ = _write_slot_and_check(slot_p, raw, NONCE_HEX, NONCE_BYTES, run_ref=False, timeout_s=60)
            out_b.append((idx, cat, c_o, r_o))
        return out_b

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        batches = list(ex.map(_worker_batch, range(workers)))

    for batch in batches:
        for idx, cat, c_o, r_o in batch:
            ck = f"{c_o.phase}_{c_o.code_id}"
            rk = f"{r_o.phase}_{r_o.code_id}"
            code_counts_c99[ck] = code_counts_c99.get(ck, 0) + 1
            code_counts_rust[rk] = code_counts_rust.get(rk, 0) + 1
            both_b = (c_o.exit_code == 2 and r_o.exit_code == 2 and c_o.phase == "BUDGET" and r_o.phase == "BUDGET")
            if both_b:
                exit2_both += 1
                if c_o.code_id == r_o.code_id:
                    exact_code_parity += 1
                else:
                    rp = save_repro(
                        f"b3_code_diff_{idx}_{cat}",
                        specs[idx][1],
                        {"idx": idx, "cat": cat, "c99": c_o.line, "rust": r_o.line},
                    )
                    failures.append({"idx": idx, "cat": cat, "c99": c_o.line, "rust": r_o.line, "repro": str(rp)})
            else:
                rp = save_repro(
                    f"b3_fail_{idx}_{cat}",
                    specs[idx][1],
                    {"idx": idx, "cat": cat, "c99": c_o.line, "rust": r_o.line},
                )
                failures.append({"idx": idx, "cat": cat, "c99": c_o.line, "rust": r_o.line, "repro": str(rp)})

    for p in b3_dir.glob("slot_*.slab"):
        try:
            p.unlink()
        except OSError:
            pass

    return {
        "total_cases": len(specs),
        "exit2_both_pass": exit2_both,
        "exact_code_parity_pass": exact_code_parity,
        "code_counts_c99": code_counts_c99,
        "code_counts_rust": code_counts_rust,
        "failures": failures[:20],
        "failure_count": len(failures),
    }


# ---------------------------------------------------------------------------
# Main Entrypoint & Receipt Writer
# ---------------------------------------------------------------------------

def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description="SLIR v3.3 Step 1C Meta-Property & SilVM-0 Confluence Harness")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--quick", action="store_true", help="Small smoke-test counts")
    ap.add_argument("--no-receipt", action="store_true")
    args = ap.parse_args(list(argv[1:]))

    t0_ns = time.monotonic_ns()
    if sys.getrecursionlimit() < 24576:
        sys.setrecursionlimit(24576)
    SCRATCH_ROOT.mkdir(parents=True, exist_ok=True)
    rng = SplitMix64(args.seed)

    n_b1 = 120 if args.quick else 2000
    n_b1_3way = 30 if args.quick else 250
    n_b2 = 80 if args.quick else 1500
    n_b3 = 60 if args.quick else 1500

    print(f"[meta_props] Running Part A (All 21 Opcodes x Traps/Aliasing/Edges/Exec)...")
    res_a = run_part_a(args.workers)
    print(
        f"[meta_props] Part A: total={res_a['total_cases']} opcodes={res_a['opcodes_covered_count']}/21 "
        f"rn_parity={res_a['rn_parity_pass']}/{res_a['total_cases']} "
        f"vm_exact={res_a['vm_steps_exact_pass']}/{res_a['total_cases']} "
        f"rust_g053_deltas={res_a['vm_steps_rust_known_g053_pattern_count']} "
        f"failures={len(res_a['failures'])}"
    )

    print(f"[meta_props] Running Part B1 (Subject Reduction up to <=, N={n_b1}, 3-way sample={n_b1_3way})...")
    res_b1 = run_part_b1(rng, n_b1, n_b1_3way, args.workers)
    print(
        f"[meta_props] Part B1: passed={res_b1['passed']}/{res_b1['total_cases']} "
        f"strict_f_le_s={res_b1['strict_f_le_s_tightenings']} "
        f"3way_sample={res_b1['sample_3way_pass']}/{res_b1['sample_3way_total']} "
        f"failures={len(res_b1['failures'])}"
    )

    print(f"[meta_props] Running Part B2 (Lazy DEF & Eta Confluence, N={n_b2}, full 3-way)...")
    res_b2 = run_part_b2(rng, n_b2, args.workers)
    print(
        f"[meta_props] Part B2: 3way_pass={res_b2['parity_3way_pass']}/{res_b2['total_cases']} "
        f"(ok={res_b2['ok_cases']}, neg={res_b2['neg_cases']}) failures={res_b2['failure_count']}"
    )

    print(f"[meta_props] Running Part B3 (Deterministic Exit-2 BUDGET Termination, N={n_b3}, C99+Rust)...")
    res_b3 = run_part_b3(rng, n_b3, args.workers)
    print(
        f"[meta_props] Part B3: exit2_both={res_b3['exit2_both_pass']}/{res_b3['total_cases']} "
        f"exact_code_parity={res_b3['exact_code_parity_pass']}/{res_b3['total_cases']} "
        f"c99_codes={res_b3['code_counts_c99']} rust_codes={res_b3['code_counts_rust']} "
        f"failures={res_b3['failure_count']}"
    )

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    part_b_total = res_b1["total_cases"] + res_b2["total_cases"] + res_b3["total_cases"]
    total_failures = len(res_a["failures"]) + len(res_b1["failures"]) + res_b2["failure_count"] + res_b3["failure_count"]
    overall_pass = (
        total_failures == 0
        and res_a["all_21_opcodes_covered"]
        and res_a["rn_parity_pass"] == res_a["total_cases"]
        and res_b1["passed"] == res_b1["total_cases"]
        and res_b1["sample_3way_pass"] == res_b1["sample_3way_total"]
        and res_b2["parity_3way_pass"] == res_b2["total_cases"]
        and res_b3["exit2_both_pass"] == res_b3["total_cases"]
        and res_b3["exact_code_parity_pass"] == res_b3["total_cases"]
    )

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "1c",
        "suite": "step1c_meta_props",
        "status": "PASS" if overall_pass else "FAIL",
        "seed_hex": f"0x{args.seed:016x}",
        "nonce_hex": NONCE_HEX,
        "elapsed_ms": elapsed_ms,
        "part_a_silvm_confluence": res_a,
        "part_b_total_cases": part_b_total,
        "part_b1_subject_reduction": res_b1,
        "part_b2_def_eta_confluence": res_b2,
        "part_b3_budget_termination": res_b3,
        "total_failures": total_failures,
        "artifacts": [
            {
                "name": "meta_props_harness",
                "src_path": "tools/meta_props.py",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("tools", "meta_props.py")),
                "flags": ["PYTHONDONTWRITEBYTECODE=1"],
            },
            {
                "name": "checker_a_c99_gcc_o2",
                "src_path": "check/siv3_check.c",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("check", "siv3_check.c")),
                "bin_path": str(C99_BIN),
                "bin_blake3": _blake3_file(C99_BIN),
                "flags": ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
            },
            {
                "name": "checker_b_rust_release",
                "src_path": "crates/siv3-kernel/src/lib.rs",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("crates", "siv3-kernel", "src", "lib.rs")),
                "bin_path": str(RUST_BIN),
                "bin_blake3": _blake3_file(RUST_BIN),
                "flags": ["cargo", "build", "--release", "--workspace"],
            },
            {
                "name": "ref_oracle",
                "src_path": "units/ref_oracle.py",
                "src_blake3": _blake3_file(REPO_ROOT.joinpath("units", "ref_oracle.py")),
                "flags": ["PYTHONDONTWRITEBYTECODE=1"],
            },
        ],
        "scope_disclaimer": (
            "Finite seeded meta-property testing and SilVM-0 opcode confluence checks verify engineering "
            "correctness and cross-checker parity on bounded finite instances only; they prove nothing about "
            "open mathematical conjectures or zeros of L-functions."
        ),
        "paper_inputs": [
            "Annenkov, Capriotti, Kraus, Sattler (2017/2023), Two-Level Type Theory and Applications (2LTT)",
            "Paulin-Mohring (1993), Inductive Definitions in the System Coq (1-endpoint J eliminator)",
            "BLAKE3 cryptographic hash specification (2020-01-09)",
        ],
    }

    if not args.no_receipt:
        RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"[meta_props] Wrote receipt to {RECEIPT_PATH}")

    print(f"[meta_props] OVERALL={'PASS' if overall_pass else 'FAIL'} part_b_total={part_b_total} elapsed_ms={elapsed_ms}")
    return 0 if overall_pass else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
