"""Pure-integer SilVM-0 structured assembler, disassembler, WordSlice marshaler, and reference VM.

Clean-Sheet Master Plan v3.3 (2LTT-Silicon x SILICON-GENESIS).
Zero floating-point operations anywhere in this module.

Frozen 64-bit instruction layout:
  [63:58] = op  (6 bits, valid opcodes 0..20)
  [57:54] = rd1 (4 bits, r0..r15)
  [53:50] = rd2 (4 bits, r0..r15)
  [49:46] = rs1 (4 bits, r0..r15)
  [45:42] = rs2 (4 bits, r0..r15)
  [41:38] = rs3 (4 bits, r0..r15)
  [37:0]  = imm (38 bits, unsigned zero-extended)
"""

from __future__ import annotations

import sys
from typing import Dict, Iterable, List, NamedTuple, Optional, Sequence, Set, Tuple, Union

MASK64: int = (1 << 64) - 1
MASK38: int = (1 << 38) - 1
MAX_SLICE_WORDS: int = 1 << 21       # 2,097,152 u64 words (16 MiB per slice)
MAX_LIVE_SLICE_WORDS: int = 1 << 23  # 8,388,608 u64 words (64 MiB cumulative)
MAX_SLAB_VM_STEPS: int = 1 << 30

STATUS_RUNNING: int = 0
STATUS_HALT_OK: int = 1
STATUS_TRAP: int = 2

OP_ADD_CARRY: int = 0
OP_SUB_BORROW: int = 1
OP_MUL_WIDE: int = 2
OP_CLMUL_WIDE: int = 3
OP_CLZ64: int = 4
OP_SHL: int = 5
OP_SHR: int = 6
OP_AND: int = 7
OP_OR: int = 8
OP_XOR: int = 9
OP_CMOV: int = 10
OP_EQ: int = 11
OP_LT: int = 12
OP_LOAD_IN: int = 13
OP_LOAD_MEM: int = 14
OP_STORE_MEM: int = 15
OP_LEN_IN: int = 16
OP_LEN_MEM: int = 17
OP_MOVI: int = 18
OP_BR_IF: int = 19
OP_HALT: int = 20

OP_COUNT: int = 21

OP_NAMES: Dict[int, str] = {
    OP_ADD_CARRY: "ADD_CARRY",
    OP_SUB_BORROW: "SUB_BORROW",
    OP_MUL_WIDE: "MUL_WIDE",
    OP_CLMUL_WIDE: "CLMUL_WIDE",
    OP_CLZ64: "CLZ64",
    OP_SHL: "SHL",
    OP_SHR: "SHR",
    OP_AND: "AND",
    OP_OR: "OR",
    OP_XOR: "XOR",
    OP_CMOV: "CMOV",
    OP_EQ: "EQ",
    OP_LT: "LT",
    OP_LOAD_IN: "LOAD_IN",
    OP_LOAD_MEM: "LOAD_MEM",
    OP_STORE_MEM: "STORE_MEM",
    OP_LEN_IN: "LEN_IN",
    OP_LEN_MEM: "LEN_MEM",
    OP_MOVI: "MOVI",
    OP_BR_IF: "BR_IF",
    OP_HALT: "HALT",
}

NAME_TO_OP: Dict[str, int] = {name: code for code, name in OP_NAMES.items()}

# Exact used-field bitmask per opcode: bit positions (rd1, rd2, rs1, rs2, rs3, imm).
# Any unused field MUST be 0 on the wire, else silvm_step transitions to TRAP(2).
F_RD1: int = 1 << 0
F_RD2: int = 1 << 1
F_RS1: int = 1 << 2
F_RS2: int = 1 << 3
F_RS3: int = 1 << 4
F_IMM: int = 1 << 5

OP_USED_FIELDS: Dict[int, int] = {
    OP_ADD_CARRY: F_RD1 | F_RD2 | F_RS1 | F_RS2 | F_RS3,
    OP_SUB_BORROW: F_RD1 | F_RD2 | F_RS1 | F_RS2 | F_RS3,
    OP_MUL_WIDE: F_RD1 | F_RD2 | F_RS1 | F_RS2,
    OP_CLMUL_WIDE: F_RD1 | F_RD2 | F_RS1 | F_RS2,
    OP_CLZ64: F_RD1 | F_RS1,
    OP_SHL: F_RD1 | F_RS1 | F_RS2,
    OP_SHR: F_RD1 | F_RS1 | F_RS2,
    OP_AND: F_RD1 | F_RS1 | F_RS2,
    OP_OR: F_RD1 | F_RS1 | F_RS2,
    OP_XOR: F_RD1 | F_RS1 | F_RS2,
    OP_CMOV: F_RD1 | F_RS1 | F_RS2 | F_RS3,
    OP_EQ: F_RD1 | F_RS1 | F_RS2,
    OP_LT: F_RD1 | F_RS1 | F_RS2,
    OP_LOAD_IN: F_RD1 | F_RS1,
    OP_LOAD_MEM: F_RD1 | F_RS1,
    OP_STORE_MEM: F_RS1 | F_RS2,
    OP_LEN_IN: F_RD1,
    OP_LEN_MEM: F_RD1,
    OP_MOVI: F_RD1 | F_IMM,
    OP_BR_IF: F_RS1 | F_IMM,
    OP_HALT: 0,
}

# Exact unused-bit hex masks locked in `spec/2LTT-SILICON-A.md` §8.3.
OP_UNUSED_MASKS: Dict[int, int] = {
    OP_ADD_CARRY: 0x0000_003F_FFFF_FFFF,
    OP_SUB_BORROW: 0x0000_003F_FFFF_FFFF,
    OP_MUL_WIDE: 0x0000_03FF_FFFF_FFFF,
    OP_CLMUL_WIDE: 0x0000_03FF_FFFF_FFFF,
    OP_CLZ64: 0x003C_3FFF_FFFF_FFFF,
    OP_SHL: 0x003C_03FF_FFFF_FFFF,
    OP_SHR: 0x003C_03FF_FFFF_FFFF,
    OP_AND: 0x003C_03FF_FFFF_FFFF,
    OP_OR: 0x003C_03FF_FFFF_FFFF,
    OP_XOR: 0x003C_03FF_FFFF_FFFF,
    OP_CMOV: 0x003C_003F_FFFF_FFFF,
    OP_EQ: 0x003C_03FF_FFFF_FFFF,
    OP_LT: 0x003C_03FF_FFFF_FFFF,
    OP_LOAD_IN: 0x003C_3FFF_FFFF_FFFF,
    OP_LOAD_MEM: 0x003C_3FFF_FFFF_FFFF,
    OP_STORE_MEM: 0x03FC_03FF_FFFF_FFFF,
    OP_LEN_IN: 0x003F_FFFF_FFFF_FFFF,
    OP_LEN_MEM: 0x003F_FFFF_FFFF_FFFF,
    OP_MOVI: 0x003F_FFC0_0000_0000,
    OP_BR_IF: 0x03FC_3FC0_0000_0000,
    OP_HALT: 0x03FF_FFFF_FFFF_FFFF,
}


class DecodedInst(NamedTuple):
    op: int
    rd1: int
    rd2: int
    rs1: int
    rs2: int
    rs3: int
    imm: int


class VMState(NamedTuple):
    pc: int
    status: int
    regs: Tuple[int, ...]
    mem: Tuple[int, ...]


# ---------------------------------------------------------------------------
# Pure-Integer Word64 ALU Primitives (Exact Reference Semantics)
# ---------------------------------------------------------------------------

def _u64(x: int) -> int:
    return x & MASK64


def alu_add_carry(a: int, b: int, cin_raw: int) -> Tuple[int, int]:
    """Return (lo, cout) for a + b + (cin_raw & 1)."""
    a = _u64(a)
    b = _u64(b)
    cin = cin_raw & 1
    total = a + b + cin
    return (total & MASK64, (total >> 64) & 1)


def alu_sub_borrow(a: int, b: int, bin_raw: int) -> Tuple[int, int]:
    """Return (lo, bout) for a - b - (bin_raw & 1); bout = 1 on underflow.

    Handles b = 2^64 - 1, bin = 1 without 64-bit wraparound in (b + bin).
    """
    a = _u64(a)
    b = _u64(b)
    bin_bit = bin_raw & 1
    subtrahend = b + bin_bit
    if a < subtrahend:
        lo = ((1 << 64) + a - subtrahend) & MASK64
        return (lo, 1)
    return ((a - subtrahend) & MASK64, 0)


def alu_mul_wide(a: int, b: int) -> Tuple[int, int]:
    """Return (lo, hi) of 64x64 -> 128 unsigned multiplication."""
    prod = _u64(a) * _u64(b)
    return (prod & MASK64, (prod >> 64) & MASK64)


def alu_clmul_wide(a: int, b: int) -> Tuple[int, int]:
    """Return (lo, hi) of 64x64 -> 128 carry-less multiplication over GF(2)[x]."""
    a = _u64(a)
    b = _u64(b)
    acc = 0
    for i in range(64):
        if (b >> i) & 1:
            acc ^= a << i
    return (acc & MASK64, (acc >> 64) & MASK64)


def alu_clz64(a: int) -> int:
    """Count leading zeros in 64-bit unsigned integer; clz64(0) == 64."""
    a = _u64(a)
    if a == 0:
        return 64
    return 64 - a.bit_length()


def alu_shl(a: int, s: int) -> int:
    """Guarded left shift: s >= 64 => 0."""
    a = _u64(a)
    s = _u64(s)
    if s >= 64:
        return 0
    return (a << s) & MASK64


def alu_shr(a: int, s: int) -> int:
    """Guarded logical right shift: s >= 64 => 0."""
    a = _u64(a)
    s = _u64(s)
    if s >= 64:
        return 0
    return a >> s


def alu_and(a: int, b: int) -> int:
    return _u64(a) & _u64(b)


def alu_or(a: int, b: int) -> int:
    return _u64(a) | _u64(b)


def alu_xor(a: int, b: int) -> int:
    return _u64(a) ^ _u64(b)


def alu_cmov(cond: int, when_nonzero: int, when_zero: int) -> int:
    """Conditional move: when_nonzero if cond != 0 else when_zero."""
    return _u64(when_nonzero) if _u64(cond) != 0 else _u64(when_zero)


def alu_eq(a: int, b: int) -> int:
    return 1 if _u64(a) == _u64(b) else 0


def alu_lt(a: int, b: int) -> int:
    return 1 if _u64(a) < _u64(b) else 0


# ---------------------------------------------------------------------------
# Total WordSlice Helpers & Marshaling
# ---------------------------------------------------------------------------

def slice_zero(n: int) -> Tuple[int, ...]:
    """Total zero slice clamped to MAX_SLICE_WORDS = 2^21."""
    n_u64 = _u64(n)
    clamped = n_u64 if n_u64 <= MAX_SLICE_WORDS else MAX_SLICE_WORDS
    return (0,) * clamped


def slice_len(s: Sequence[int]) -> int:
    return len(s)


def slice_get(s: Sequence[int], idx: int) -> int:
    idx_u64 = _u64(idx)
    if idx_u64 < len(s):
        return _u64(s[idx_u64])
    return 0


def slice_set(s: Sequence[int], idx: int, val: int) -> Tuple[int, ...]:
    idx_u64 = _u64(idx)
    out = list(_u64(w) for w in s)
    if idx_u64 < len(out):
        out[idx_u64] = _u64(val)
    return tuple(out)


def words_to_bytes_le(words: Sequence[int]) -> bytes:
    """Serialize u64 words to little-endian byte stream."""
    chunks = [_u64(w).to_bytes(8, "little") for w in words]
    return b"".join(chunks)


def bytes_le_to_words(data: bytes) -> Tuple[int, ...]:
    """Deserialize little-endian byte stream (length multiple of 8) into u64 words."""
    if len(data) % 8 != 0:
        raise ValueError(f"WordSlice byte length must be a multiple of 8, got {len(data)}")
    n = len(data) // 8
    if n > MAX_SLICE_WORDS:
        raise ValueError(f"WordSlice word count {n} exceeds MAX_SLICE_WORDS ({MAX_SLICE_WORDS})")
    return tuple(int.from_bytes(data[i * 8 : (i + 1) * 8], "little") for i in range(n))


def bytes_to_padded_words_le(data: bytes) -> Tuple[int, ...]:
    """Pack arbitrary bytes as [byte_len:u64, little-endian 8-byte zero-padded words...]."""
    byte_len = len(data)
    rem = byte_len % 8
    padded = data if rem == 0 else data + (b"\x00" * (8 - rem))
    body = bytes_le_to_words(padded)
    if 1 + len(body) > MAX_SLICE_WORDS:
        raise ValueError("Packed byte slice exceeds MAX_SLICE_WORDS")
    return (byte_len,) + body


def padded_words_to_bytes_le(words: Sequence[int]) -> bytes:
    """Unpack [byte_len:u64, little-endian 8-byte words...] back to exact bytes."""
    if not words:
        raise ValueError("Empty padded word slice")
    byte_len = _u64(words[0])
    raw = words_to_bytes_le(words[1:])
    if byte_len > len(raw):
        raise ValueError(f"Declared byte_len {byte_len} exceeds payload capacity {len(raw)}")
    return raw[:byte_len]


def pack_record_slice(tag: int, fields: Sequence[int]) -> Tuple[int, ...]:
    """Marshal a tagged header record [tag, len(fields), fields...] into a WordSlice."""
    if 2 + len(fields) > MAX_SLICE_WORDS:
        raise ValueError("Record slice exceeds MAX_SLICE_WORDS")
    return (_u64(tag), len(fields)) + tuple(_u64(x) for x in fields)


def unpack_record_slice(words: Sequence[int]) -> Tuple[int, Tuple[int, ...]]:
    """Unmarshal [tag, count, fields...] from a WordSlice."""
    if len(words) < 2:
        raise ValueError("Record slice shorter than 2-word header")
    tag = _u64(words[0])
    count = _u64(words[1])
    if len(words) != 2 + count:
        raise ValueError(f"Record slice count mismatch: header={count}, actual={len(words) - 2}")
    return (tag, tuple(_u64(x) for x in words[2:]))


# ---------------------------------------------------------------------------
# Instruction Packing, Unpacking, Validation & Disassembly
# ---------------------------------------------------------------------------

def has_nonzero_unused_bits(inst: DecodedInst) -> bool:
    """Return True if op is invalid OR any unused field for op is nonzero."""
    used = OP_USED_FIELDS.get(inst.op)
    if used is None:
        return True
    if not (used & F_RD1) and inst.rd1 != 0:
        return True
    if not (used & F_RD2) and inst.rd2 != 0:
        return True
    if not (used & F_RS1) and inst.rs1 != 0:
        return True
    if not (used & F_RS2) and inst.rs2 != 0:
        return True
    if not (used & F_RS3) and inst.rs3 != 0:
        return True
    if not (used & F_IMM) and inst.imm != 0:
        return True
    return False


def pack_inst(
    op: int,
    rd1: int = 0,
    rd2: int = 0,
    rs1: int = 0,
    rs2: int = 0,
    rs3: int = 0,
    imm: int = 0,
    *,
    allow_raw: bool = False,
) -> int:
    """Encode SilVM-0 instruction into a 64-bit unsigned integer."""
    if not (0 <= op <= 63):
        raise ValueError(f"op out of 6-bit range: {op}")
    for label, reg in (("rd1", rd1), ("rd2", rd2), ("rs1", rs1), ("rs2", rs2), ("rs3", rs3)):
        if not (0 <= reg <= 15):
            raise ValueError(f"{label} out of 4-bit range (0..15): {reg}")
    if not (0 <= imm <= MASK38):
        raise ValueError(f"imm out of 38-bit range: {imm}")

    decoded = DecodedInst(op, rd1, rd2, rs1, rs2, rs3, imm)
    if not allow_raw and has_nonzero_unused_bits(decoded):
        raise ValueError(f"Invalid opcode or nonzero unused fields: {decoded}")

    return (
        ((op & 0x3F) << 58)
        | ((rd1 & 0xF) << 54)
        | ((rd2 & 0xF) << 50)
        | ((rs1 & 0xF) << 46)
        | ((rs2 & 0xF) << 42)
        | ((rs3 & 0xF) << 38)
        | (imm & MASK38)
    )


def unpack_inst(word: int) -> DecodedInst:
    """Decode 64-bit SilVM-0 instruction word into its 7 bitfields."""
    w = _u64(word)
    return DecodedInst(
        op=(w >> 58) & 0x3F,
        rd1=(w >> 54) & 0xF,
        rd2=(w >> 50) & 0xF,
        rs1=(w >> 46) & 0xF,
        rs2=(w >> 42) & 0xF,
        rs3=(w >> 38) & 0xF,
        imm=w & MASK38,
    )


def disasm_inst(word: int) -> str:
    """Format a single 64-bit SilVM-0 instruction as human-readable assembly."""
    d = unpack_inst(word)
    name = OP_NAMES.get(d.op)
    if name is None or has_nonzero_unused_bits(d):
        return (
            f"INVALID(op={d.op}, rd1=r{d.rd1}, rd2=r{d.rd2}, "
            f"rs1=r{d.rs1}, rs2=r{d.rs2}, rs3=r{d.rs3}, imm=0x{d.imm:x})"
        )
    used = OP_USED_FIELDS[d.op]
    parts: List[str] = []
    if used & F_RD1:
        parts.append(f"r{d.rd1}")
    if used & F_RD2:
        parts.append(f"r{d.rd2}")
    if used & F_RS1:
        parts.append(f"r{d.rs1}")
    if used & F_RS2:
        parts.append(f"r{d.rs2}")
    if used & F_RS3:
        parts.append(f"r{d.rs3}")
    if used & F_IMM:
        parts.append(f"0x{d.imm:x}")
    return name if not parts else f"{name} " + ", ".join(parts)


def disasm_prog(prog: Sequence[int]) -> List[str]:
    """Disassemble a program WordSlice with PC prefixes."""
    return [f"{pc:04d}: {disasm_inst(word)}" for pc, word in enumerate(prog)]


# ---------------------------------------------------------------------------
# Exact Pure-Integer Reference SilVM-0 Step & Binary-Gas Execution
# ---------------------------------------------------------------------------

def make_initial_state(
    mem_words: Sequence[int] = (),
    regs: Optional[Sequence[int]] = None,
    pc: int = 0,
    status: int = STATUS_RUNNING,
) -> VMState:
    """Create a canonical VMState with 16 registers and bounded memory WordSlice."""
    if len(mem_words) > MAX_SLICE_WORDS:
        raise ValueError(f"mem_words length {len(mem_words)} exceeds MAX_SLICE_WORDS")
    if regs is None:
        reg_tuple = (0,) * 16
    else:
        if len(regs) != 16:
            raise ValueError(f"regs must have length 16, got {len(regs)}")
        reg_tuple = tuple(_u64(r) for r in regs)
    return VMState(
        pc=_u64(pc),
        status=_u64(status),
        regs=reg_tuple,
        mem=tuple(_u64(w) for w in mem_words),
    )


def _trap_state(state: VMState) -> VMState:
    """Transition to TRAP(2), leaving pc, regs, and mem completely unchanged."""
    return VMState(pc=state.pc, status=STATUS_TRAP, regs=state.regs, mem=state.mem)


def silvm_step(prog: Sequence[int], inp: Sequence[int], state: VMState) -> VMState:
    """Execute exactly one SilVM-0 step with frozen Plan v3.3 semantics."""
    if state.status != STATUS_RUNNING:
        return state

    if state.pc >= len(prog):
        return _trap_state(state)

    inst = unpack_inst(prog[state.pc])
    if has_nonzero_unused_bits(inst):
        return _trap_state(state)

    # Read all source registers BEFORE any destination write.
    a = state.regs[inst.rs1]
    b = state.regs[inst.rs2]
    c = state.regs[inst.rs3]

    op = inst.op
    next_pc = _u64(state.pc + 1)

    if op == OP_HALT:
        return VMState(pc=state.pc, status=STATUS_HALT_OK, regs=state.regs, mem=state.mem)

    if op == OP_BR_IF:
        target_pc = inst.imm if a != 0 else next_pc
        return VMState(pc=target_pc, status=STATUS_RUNNING, regs=state.regs, mem=state.mem)

    if op == OP_STORE_MEM:
        if a >= len(state.mem):
            return _trap_state(state)
        new_mem = slice_set(state.mem, a, b)
        return VMState(pc=next_pc, status=STATUS_RUNNING, regs=state.regs, mem=new_mem)

    new_regs = list(state.regs)

    if op == OP_ADD_CARRY:
        lo, hi = alu_add_carry(a, b, c)
        new_regs[inst.rd1] = lo
        new_regs[inst.rd2] = hi
    elif op == OP_SUB_BORROW:
        lo, hi = alu_sub_borrow(a, b, c)
        new_regs[inst.rd1] = lo
        new_regs[inst.rd2] = hi
    elif op == OP_MUL_WIDE:
        lo, hi = alu_mul_wide(a, b)
        new_regs[inst.rd1] = lo
        new_regs[inst.rd2] = hi
    elif op == OP_CLMUL_WIDE:
        lo, hi = alu_clmul_wide(a, b)
        new_regs[inst.rd1] = lo
        new_regs[inst.rd2] = hi
    elif op == OP_CLZ64:
        new_regs[inst.rd1] = alu_clz64(a)
    elif op == OP_SHL:
        new_regs[inst.rd1] = alu_shl(a, b)
    elif op == OP_SHR:
        new_regs[inst.rd1] = alu_shr(a, b)
    elif op == OP_AND:
        new_regs[inst.rd1] = alu_and(a, b)
    elif op == OP_OR:
        new_regs[inst.rd1] = alu_or(a, b)
    elif op == OP_XOR:
        new_regs[inst.rd1] = alu_xor(a, b)
    elif op == OP_CMOV:
        new_regs[inst.rd1] = alu_cmov(a, b, c)
    elif op == OP_EQ:
        new_regs[inst.rd1] = alu_eq(a, b)
    elif op == OP_LT:
        new_regs[inst.rd1] = alu_lt(a, b)
    elif op == OP_LOAD_IN:
        if a >= len(inp):
            return _trap_state(state)
        new_regs[inst.rd1] = _u64(inp[a])
    elif op == OP_LOAD_MEM:
        if a >= len(state.mem):
            return _trap_state(state)
        new_regs[inst.rd1] = state.mem[a]
    elif op == OP_LEN_IN:
        new_regs[inst.rd1] = len(inp)
    elif op == OP_LEN_MEM:
        new_regs[inst.rd1] = len(state.mem)
    elif op == OP_MOVI:
        new_regs[inst.rd1] = inst.imm
    else:
        return _trap_state(state)

    return VMState(pc=next_pc, status=STATUS_RUNNING, regs=tuple(new_regs), mem=state.mem)


def silvm_exec_bin_rec(prog: Sequence[int], inp: Sequence[int], state: VMState, gas: int) -> VMState:
    """Exact binary-gas recursive specification:
       exec(s, 0) = s
       exec(s, g) = let s2 = exec(exec(s, g >> 1), g >> 1) in
                    if g & 1 then step(s2) else s2
    """
    gas = _u64(gas)
    if gas == 0 or state.status != STATUS_RUNNING:
        return state
    half = gas >> 1
    s1 = silvm_exec_bin_rec(prog, inp, state, half)
    s2 = silvm_exec_bin_rec(prog, inp, s1, half)
    if gas & 1:
        return silvm_step(prog, inp, s2)
    return s2


def silvm_exec(
    prog: Sequence[int],
    inp: Sequence[int],
    state: VMState,
    gas: int,
    *,
    step_budget: int = MAX_SLAB_VM_STEPS,
) -> Tuple[VMState, int]:
    """Execute SilVM-0 up to `gas` steps, charging only actual RUNNING steps.

    Returns (final_state, running_steps_executed).
    Raises RuntimeError if running steps exceed `step_budget`.
    """
    gas = _u64(gas)
    cur = state
    executed = 0
    while executed < gas and cur.status == STATUS_RUNNING:
        if executed >= step_budget:
            raise RuntimeError(f"SilVM-0 step budget exceeded ({step_budget})")
        cur = silvm_step(prog, inp, cur)
        executed += 1
    return (cur, executed)


# ---------------------------------------------------------------------------
# Structured SilVM-0 Assembler (Named Registers + Named Labels)
# ---------------------------------------------------------------------------

RegSpec = Union[int, str]
TargetSpec = Union[int, str]


class _PendingInst(NamedTuple):
    op: int
    rd1: int
    rd2: int
    rs1: int
    rs2: int
    rs3: int
    imm: Optional[int]
    label_ref: Optional[str]
    raw_word: Optional[int]


class SilVMAssembler:
    """Structured assembler with named register allocation and forward/backward labels."""

    def __init__(self) -> None:
        self._named_regs: Dict[str, int] = {}
        self._allocated: Set[int] = set()
        self._labels: Dict[str, int] = {}
        self._insts: List[_PendingInst] = []

    def bind(self, name: str, reg: int) -> int:
        """Bind a symbolic register name to a specific physical register r0..r15."""
        if not (0 <= reg <= 15):
            raise ValueError(f"Physical register out of range: {reg}")
        if name in self._named_regs:
            raise ValueError(f"Register alias already defined: {name}")
        self._named_regs[name] = reg
        self._allocated.add(reg)
        return reg

    def alloc(self, name: str) -> int:
        """Allocate the lowest unused physical register r0..r15 to `name`."""
        if name in self._named_regs:
            raise ValueError(f"Register alias already defined: {name}")
        for r in range(16):
            if r not in self._allocated:
                self._named_regs[name] = r
                self._allocated.add(r)
                return r
        raise ValueError(f"Out of physical registers (r0..r15) while allocating {name}")

    def free(self, name: str) -> None:
        """Release a previously allocated register name."""
        if name not in self._named_regs:
            raise KeyError(f"Unknown register alias: {name}")
        reg = self._named_regs.pop(name)
        if reg not in self._named_regs.values():
            self._allocated.discard(reg)

    def resolve_reg(self, spec: RegSpec) -> int:
        if isinstance(spec, int):
            if not (0 <= spec <= 15):
                raise ValueError(f"Register index out of range: {spec}")
            return spec
        if spec in self._named_regs:
            return self._named_regs[spec]
        if spec.startswith("r") and spec[1:].isdigit():
            idx = int(spec[1:])
            if 0 <= idx <= 15:
                return idx
        raise KeyError(f"Unknown register specifier: {spec!r}")

    def pc(self) -> int:
        return len(self._insts)

    def label(self, name: str) -> int:
        """Place a named label at the current PC."""
        if name in self._labels:
            raise ValueError(f"Duplicate label: {name!r}")
        pos = len(self._insts)
        self._labels[name] = pos
        return pos

    def _emit(
        self,
        op: int,
        rd1: RegSpec = 0,
        rd2: RegSpec = 0,
        rs1: RegSpec = 0,
        rs2: RegSpec = 0,
        rs3: RegSpec = 0,
        imm: Optional[int] = 0,
        label_ref: Optional[str] = None,
    ) -> int:
        pos = len(self._insts)
        self._insts.append(
            _PendingInst(
                op=op,
                rd1=self.resolve_reg(rd1),
                rd2=self.resolve_reg(rd2),
                rs1=self.resolve_reg(rs1),
                rs2=self.resolve_reg(rs2),
                rs3=self.resolve_reg(rs3),
                imm=imm,
                label_ref=label_ref,
                raw_word=None,
            )
        )
        return pos

    def raw(self, word: int) -> int:
        """Emit an unvalidated 64-bit raw instruction word (for TRAP testing)."""
        pos = len(self._insts)
        self._insts.append(_PendingInst(0, 0, 0, 0, 0, 0, None, None, _u64(word)))
        return pos

    def add_carry(self, rd_lo: RegSpec, rd_hi: RegSpec, rs1: RegSpec, rs2: RegSpec, rs3: RegSpec) -> int:
        return self._emit(OP_ADD_CARRY, rd1=rd_lo, rd2=rd_hi, rs1=rs1, rs2=rs2, rs3=rs3)

    def sub_borrow(self, rd_lo: RegSpec, rd_hi: RegSpec, rs1: RegSpec, rs2: RegSpec, rs3: RegSpec) -> int:
        return self._emit(OP_SUB_BORROW, rd1=rd_lo, rd2=rd_hi, rs1=rs1, rs2=rs2, rs3=rs3)

    def mul_wide(self, rd_lo: RegSpec, rd_hi: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_MUL_WIDE, rd1=rd_lo, rd2=rd_hi, rs1=rs1, rs2=rs2)

    def clmul_wide(self, rd_lo: RegSpec, rd_hi: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_CLMUL_WIDE, rd1=rd_lo, rd2=rd_hi, rs1=rs1, rs2=rs2)

    def clz64(self, rd: RegSpec, rs1: RegSpec) -> int:
        return self._emit(OP_CLZ64, rd1=rd, rs1=rs1)

    def shl(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_SHL, rd1=rd, rs1=rs1, rs2=rs2)

    def shr(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_SHR, rd1=rd, rs1=rs1, rs2=rs2)

    def bit_and(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_AND, rd1=rd, rs1=rs1, rs2=rs2)

    def bit_or(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_OR, rd1=rd, rs1=rs1, rs2=rs2)

    def bit_xor(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_XOR, rd1=rd, rs1=rs1, rs2=rs2)

    def cmov(self, rd: RegSpec, cond: RegSpec, when_nonzero: RegSpec, when_zero: RegSpec) -> int:
        return self._emit(OP_CMOV, rd1=rd, rs1=cond, rs2=when_nonzero, rs3=when_zero)

    def eq(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_EQ, rd1=rd, rs1=rs1, rs2=rs2)

    def lt(self, rd: RegSpec, rs1: RegSpec, rs2: RegSpec) -> int:
        return self._emit(OP_LT, rd1=rd, rs1=rs1, rs2=rs2)

    def load_in(self, rd: RegSpec, addr: RegSpec) -> int:
        return self._emit(OP_LOAD_IN, rd1=rd, rs1=addr)

    def load_mem(self, rd: RegSpec, addr: RegSpec) -> int:
        return self._emit(OP_LOAD_MEM, rd1=rd, rs1=addr)

    def store_mem(self, addr: RegSpec, val: RegSpec) -> int:
        return self._emit(OP_STORE_MEM, rs1=addr, rs2=val)

    def len_in(self, rd: RegSpec) -> int:
        return self._emit(OP_LEN_IN, rd1=rd)

    def len_mem(self, rd: RegSpec) -> int:
        return self._emit(OP_LEN_MEM, rd1=rd)

    def movi(self, rd: RegSpec, imm: TargetSpec) -> int:
        if isinstance(imm, str):
            return self._emit(OP_MOVI, rd1=rd, imm=None, label_ref=imm)
        return self._emit(OP_MOVI, rd1=rd, imm=imm)

    def br_if(self, cond: RegSpec, target: TargetSpec) -> int:
        if isinstance(target, str):
            return self._emit(OP_BR_IF, rs1=cond, imm=None, label_ref=target)
        return self._emit(OP_BR_IF, rs1=cond, imm=target)

    def halt(self) -> int:
        return self._emit(OP_HALT)

    def mov64(self, rd: RegSpec, value: int, tmp: RegSpec) -> None:
        """Load an arbitrary 64-bit unsigned constant into `rd` using `tmp` (tmp != rd)."""
        val = _u64(value)
        if val <= MASK38:
            self.movi(rd, val)
            return
        r_dst = self.resolve_reg(rd)
        r_tmp = self.resolve_reg(tmp)
        if r_dst == r_tmp:
            raise ValueError("mov64 requires distinct rd and tmp registers for values > 2^38 - 1")
        lo = val & MASK38
        hi = val >> 38
        self.movi(r_dst, hi)
        self.movi(r_tmp, 38)
        self.shl(r_dst, r_dst, r_tmp)
        if lo != 0:
            self.movi(r_tmp, lo)
            self.bit_or(r_dst, r_dst, r_tmp)

    def assemble(self) -> Tuple[int, ...]:
        """Resolve all labels and emit the final immutable program WordSlice."""
        if len(self._insts) > MAX_SLICE_WORDS:
            raise ValueError(f"Program length {len(self._insts)} exceeds MAX_SLICE_WORDS")
        out: List[int] = []
        for idx, pending in enumerate(self._insts):
            if pending.raw_word is not None:
                out.append(pending.raw_word)
                continue
            if pending.label_ref is not None:
                if pending.label_ref not in self._labels:
                    raise KeyError(f"Undefined label {pending.label_ref!r} referenced at PC {idx}")
                imm_val = self._labels[pending.label_ref]
            else:
                imm_val = 0 if pending.imm is None else pending.imm
            out.append(
                pack_inst(
                    pending.op,
                    rd1=pending.rd1,
                    rd2=pending.rd2,
                    rs1=pending.rs1,
                    rs2=pending.rs2,
                    rs3=pending.rs3,
                    imm=imm_val,
                )
            )
        return tuple(out)


# ---------------------------------------------------------------------------
# Comprehensive Self-Test (All 21 Opcodes, All 4 TRAP Triggers, Edge Cases)
# ---------------------------------------------------------------------------

def _run_self_test() -> None:
    # 0. Verify OP_USED_FIELDS bitmasks match spec/2LTT-SILICON-A.md §8.3 hex masks 100%
    field_bits = (
        (F_RD1, 0x03C0_0000_0000_0000),
        (F_RD2, 0x003C_0000_0000_0000),
        (F_RS1, 0x0003_C000_0000_0000),
        (F_RS2, 0x0000_3C00_0000_0000),
        (F_RS3, 0x0000_03C0_0000_0000),
        (F_IMM, 0x0000_003F_FFFF_FFFF),
    )
    for op_code in range(OP_COUNT):
        used = OP_USED_FIELDS[op_code]
        computed_unused = 0
        for fbit, mask in field_bits:
            if not (used & fbit):
                computed_unused |= mask
        assert computed_unused == OP_UNUSED_MASKS[op_code], (op_code, hex(computed_unused), hex(OP_UNUSED_MASKS[op_code]))

    # 1. Pure ALU edge cases
    assert alu_add_carry(MASK64, 0, 1) == (0, 1)
    assert alu_add_carry(MASK64, MASK64, 1) == (MASK64, 1)
    assert alu_add_carry(MASK64, MASK64, 2) == (MASK64 - 1, 1)  # cin = rs3 & 1 == 0
    assert alu_sub_borrow(0, MASK64, 1) == (0, 1)               # critical B1/QA2 edge case!
    assert alu_sub_borrow(0, MASK64, 0) == (1, 1)
    assert alu_sub_borrow(MASK64, MASK64, 1) == (MASK64, 1)
    assert alu_sub_borrow(5, 5, 0) == (0, 0)
    assert alu_sub_borrow(5, 5, 2) == (0, 0)                    # bin = rs3 & 1 == 0
    assert alu_mul_wide(MASK64, MASK64) == (1, MASK64 - 1)
    assert alu_mul_wide(1 << 32, 1 << 32) == (0, 1)
    assert alu_clmul_wide(0x3, 0x3) == (0x5, 0)                 # (x+1)^2 = x^2 + 1
    assert alu_clmul_wide(1 << 63, 1 << 63) == (0, 1 << 62)
    assert alu_clmul_wide(MASK64, MASK64) == (0x5555555555555555, 0x5555555555555555)
    assert alu_clz64(0) == 64
    assert alu_clz64(1) == 63
    assert alu_clz64(1 << 63) == 0
    assert alu_shl(1, 63) == (1 << 63)
    assert alu_shl(MASK64, 64) == 0
    assert alu_shl(MASK64, MASK64) == 0
    assert alu_shr(1 << 63, 63) == 1
    assert alu_shr(MASK64, 64) == 0
    assert alu_shr(MASK64, 128) == 0
    assert alu_cmov(0, 111, 222) == 222
    assert alu_cmov(1, 111, 222) == 111
    assert alu_cmov(1 << 63, 111, 222) == 111
    assert alu_eq(42, 42) == 1 and alu_eq(42, 43) == 0
    assert alu_lt(0, MASK64) == 1 and alu_lt(MASK64, 0) == 0

    # 2. WordSlice total laws & marshaling
    assert slice_len(slice_zero(0)) == 0
    assert slice_len(slice_zero(5)) == 5
    assert slice_len(slice_zero(MAX_SLICE_WORDS + 999)) == MAX_SLICE_WORDS
    s0 = slice_zero(3)
    assert slice_get(s0, 99) == 0
    s1 = slice_set(s0, 1, 0xDEADBEEF)
    assert slice_get(s1, 1) == 0xDEADBEEF
    assert slice_set(s1, 3, 777) == s1
    raw_bytes = b"SilVM-0 pure silicon!"
    assert padded_words_to_bytes_le(bytes_to_padded_words_le(raw_bytes)) == raw_bytes
    assert unpack_record_slice(pack_record_slice(0xCAFE, (1, 2, MASK64))) == (0xCAFE, (1, 2, MASK64))

    # 3. Execute all 21 opcodes in one structured assembled program + disassembly roundtrip
    asm = SilVMAssembler()
    r_a = asm.alloc("a")
    r_b = asm.alloc("b")
    r_c = asm.alloc("c")
    r_lo = asm.alloc("lo")
    r_hi = asm.alloc("hi")
    r_tmp = asm.alloc("tmp")
    r_idx = asm.alloc("idx")
    r_cnt = asm.alloc("cnt")

    asm.len_in(r_cnt)                           # OP_LEN_IN (16) -> 4
    asm.len_mem(r_tmp)                          # OP_LEN_MEM (17) -> 8
    asm.movi(r_idx, 0)                          # OP_MOVI (18)
    asm.load_in(r_a, r_idx)                     # OP_LOAD_IN (13) -> MASK64
    asm.movi(r_idx, 1)
    asm.load_in(r_b, r_idx)                     # -> 1
    asm.movi(r_idx, 2)
    asm.load_in(r_c, r_idx)                     # -> 1
    asm.add_carry(r_lo, r_hi, r_a, r_b, r_c)    # OP_ADD_CARRY (0): (MASK64 + 1 + 1) = (1, 1)
    asm.movi(r_idx, 0)
    asm.store_mem(r_idx, r_lo)                  # OP_STORE_MEM (15): mem[0] = 1
    asm.movi(r_idx, 1)
    asm.store_mem(r_idx, r_hi)                  # mem[1] = 1

    # sub_borrow(0, MASK64, 1) -> (0, 1)
    asm.movi(r_idx, 0)
    asm.sub_borrow(r_lo, r_hi, r_idx, r_a, r_c) # OP_SUB_BORROW (1)
    asm.movi(r_idx, 2)
    asm.store_mem(r_idx, r_lo)                  # mem[2] = 0
    asm.movi(r_idx, 3)
    asm.store_mem(r_idx, r_hi)                  # mem[3] = 1

    # mul_wide & clmul_wide
    asm.mul_wide(r_lo, r_hi, r_a, r_a)          # OP_MUL_WIDE (2): (1, MASK64-1)
    asm.movi(r_idx, 4)
    asm.store_mem(r_idx, r_hi)                  # mem[4] = MASK64 - 1
    asm.movi(r_b, 3)
    asm.clmul_wide(r_lo, r_hi, r_b, r_b)        # OP_CLMUL_WIDE (3): (5, 0)
    asm.movi(r_idx, 5)
    asm.store_mem(r_idx, r_lo)                  # mem[5] = 5

    # clz64, shl, shr, and, or, xor, cmov, eq, lt, load_mem
    asm.movi(r_tmp, 0)
    asm.clz64(r_lo, r_tmp)                      # OP_CLZ64 (4): 64
    asm.shl(r_hi, r_b, r_lo)                    # OP_SHL (5): shl(3, 64) == 0
    asm.shr(r_tmp, r_a, r_lo)                   # OP_SHR (6): shr(MASK64, 64) == 0
    asm.bit_and(r_tmp, r_a, r_b)                # OP_AND (7): 3
    asm.bit_or(r_tmp, r_tmp, r_lo)              # OP_OR (8): 67
    asm.bit_xor(r_tmp, r_tmp, r_b)              # OP_XOR (9): 64
    asm.eq(r_c, r_tmp, r_lo)                    # OP_EQ (11): 1
    asm.lt(r_hi, r_b, r_lo)                     # OP_LT (12): 1 (3 < 64)
    asm.cmov(r_tmp, r_c, r_lo, r_b)             # OP_CMOV (10): 64
    asm.movi(r_idx, 5)
    asm.load_mem(r_b, r_idx)                    # OP_LOAD_MEM (14): 5
    asm.movi(r_idx, 6)
    asm.store_mem(r_idx, r_tmp)                 # mem[6] = 64

    # Loop using named backward label & forward jump
    asm.movi(r_tmp, 3)
    asm.movi(r_lo, 0)
    asm.label("loop_start")
    asm.movi(r_c, 0)
    asm.add_carry(r_lo, r_hi, r_lo, r_b, r_c)   # r_lo += 5
    asm.movi(r_idx, 1)
    asm.sub_borrow(r_tmp, r_hi, r_tmp, r_idx, r_c)
    asm.br_if(r_tmp, "loop_start")              # OP_BR_IF (19) backward label
    asm.movi(r_idx, 7)
    asm.store_mem(r_idx, r_lo)                  # mem[7] = 15
    asm.movi(r_c, 1)
    asm.br_if(r_c, "done")                      # OP_BR_IF forward label
    asm.movi(r_lo, 999)                         # skipped!
    asm.label("done")
    asm.halt()                                  # OP_HALT (20)

    prog = asm.assemble()
    lines = disasm_prog(prog)
    assert len(lines) == len(prog)
    assert all("INVALID" not in ln for ln in lines)

    inp = (MASK64, 1, 1, 0)
    init = make_initial_state(mem_words=(0,) * 8)
    final_s, steps = silvm_exec(prog, inp, init, 1000)
    assert final_s.status == STATUS_HALT_OK
    assert final_s.mem == (1, 1, 0, 1, MASK64 - 1, 5, 64, 15)
    assert final_s.regs[r_lo] == 15
    assert final_s.regs[r_cnt] == 4
    # Verify exact equivalence with recursive binary-gas execution
    rec_s = silvm_exec_bin_rec(prog, inp, init, 1000)
    assert rec_s == final_s
    # Verify idempotence after HALT_OK
    assert silvm_step(prog, inp, final_s) == final_s

    # 4. rd1 == rd2 tie-break (rd2 = hi wins) + read-all-rs-before-write (rd1 == rs1 == rs2)
    asm_alias = SilVMAssembler()
    asm_alias.mov64("r1", MASK64, "r2")
    asm_alias.movi("r3", 1)
    asm_alias.add_carry("r1", "r1", "r1", "r3", "r3")  # lo=1, hi=1 -> r1=1 (hi wins)
    asm_alias.movi("r4", 1 << 32)
    asm_alias.mul_wide("r4", "r4", "r4", "r4")         # lo=0, hi=1 -> r4=1 (hi wins)
    asm_alias.halt()
    p_alias = asm_alias.assemble()
    s_alias, _ = silvm_exec(p_alias, (), make_initial_state(), 64)
    assert s_alias.status == STATUS_HALT_OK
    assert s_alias.regs[1] == 1
    assert s_alias.regs[4] == 1

    # 5. All 4 TRAP(2) triggers leave (pc, regs, mem) completely unchanged
    base_state = make_initial_state(mem_words=(77, 88), regs=[i + 10 for i in range(16)], pc=0)

    # Trigger 1: op >= 21
    bad_op = pack_inst(21, allow_raw=True)
    t1 = silvm_step((bad_op,), (), base_state)
    assert t1 == VMState(pc=0, status=STATUS_TRAP, regs=base_state.regs, mem=base_state.mem)
    assert silvm_step((bad_op,), (), t1) == t1  # TRAP idempotent

    # Trigger 2: nonzero unused bits (HALT with imm=1; MOVI with rd2=1)
    bad_halt = pack_inst(OP_HALT, imm=1, allow_raw=True)
    t2a = silvm_step((bad_halt,), (), base_state)
    assert t2a == VMState(pc=0, status=STATUS_TRAP, regs=base_state.regs, mem=base_state.mem)
    bad_movi = pack_inst(OP_MOVI, rd1=1, rd2=1, imm=5, allow_raw=True)
    t2b = silvm_step((bad_movi,), (), base_state)
    assert t2b == VMState(pc=0, status=STATUS_TRAP, regs=base_state.regs, mem=base_state.mem)

    # Trigger 3: pc >= len(prog)
    st_oob_pc = make_initial_state(mem_words=(77,), pc=1)
    t3 = silvm_step((pack_inst(OP_HALT),), (), st_oob_pc)
    assert t3 == VMState(pc=1, status=STATUS_TRAP, regs=st_oob_pc.regs, mem=st_oob_pc.mem)

    # Trigger 4: OOB LOAD_IN / LOAD_MEM / STORE_MEM
    inst_load_in = pack_inst(OP_LOAD_IN, rd1=0, rs1=0)      # r0 = 10 >= len(inp)=2
    t4a = silvm_step((inst_load_in,), (1, 2), base_state)
    assert t4a == VMState(pc=0, status=STATUS_TRAP, regs=base_state.regs, mem=base_state.mem)
    inst_load_mem = pack_inst(OP_LOAD_MEM, rd1=0, rs1=0)    # r0 = 10 >= len(mem)=2
    t4b = silvm_step((inst_load_mem,), (), base_state)
    assert t4b == VMState(pc=0, status=STATUS_TRAP, regs=base_state.regs, mem=base_state.mem)
    inst_store_mem = pack_inst(OP_STORE_MEM, rs1=0, rs2=1)  # r0 = 10 >= len(mem)=2
    t4c = silvm_step((inst_store_mem,), (), base_state)
    assert t4c == VMState(pc=0, status=STATUS_TRAP, regs=base_state.regs, mem=base_state.mem)

    print(
        f"silvm_asm self-test PASS: 21/21 opcodes, 4/4 TRAP triggers, "
        f"rd1==rd2, binary-gas confluence, {steps} steps executed."
    )


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        _run_self_test()
    else:
        print("Usage: python units/silvm_asm.py --self-test")
