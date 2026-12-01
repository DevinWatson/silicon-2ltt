"""Multi-Chunk `SilVM-0` Snapshot-Chaining `.slab` Emitter (Upgrade 5).

Splits a long `SilVM-0` execution `(prog, inp, s_0, total_gas)` into `k` Module-A
(`caps = 0`, `axiom_mask = 0x0000`) `.slab` chunks, each certifying:
  `IdF VmState (SilVMExec prog inp s_i g_i) s_{i+1}`
with `ReflF VmState s_{i+1}` (plus on the final chunk: `IdF Word64 (VmStatus s_k) 1`
and `IdF Word64 (VmReg 0 s_k) 1`).

Paired with the constructive Lean 4.36.0 composition theorem
`Silicon2LTT.ChunkedSilVM.chunk_chain_accept` (`0` `Classical.choice`, `0` `sorry`).

100% pure-integer, zero-float compliant (`verify_v3.py` Tier-1 clean).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from units import builder_v3 as B  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units import slir_v3 as M  # noqa: E402


def _vm_state_expr(st: S.VMState) -> B.Expr:
    return B.mk_vm_state(
        B.w64_lit(int(st.pc)),
        B.w64_lit(int(st.status)),
        [B.w64_lit(int(r)) for r in st.regs],
        B.word_slice_lit([int(w) for w in st.mem]),
    )


def build_chunk_slab(
    prog: Sequence[int],
    inp: Sequence[int],
    st_in: S.VMState,
    gas: int,
    st_out: S.VMState,
    is_final: bool = False,
) -> bytes:
    """Build a single Module-A (`caps = 0`, `axiom_mask = 0`) chunk `.slab`."""
    sb = B.SlabBuilder(slab_caps=0)
    prog_e = B.word_slice_lit([int(w) for w in prog])
    inp_e = B.word_slice_lit([int(w) for w in inp])
    sin_e = _vm_state_expr(st_in)
    sout_e = _vm_state_expr(st_out)
    res_e = B.silvm_exec(prog_e, inp_e, sin_e, B.w64_lit(int(gas)))

    eq_state_ty = B.idf(B.vm_state(), res_e, sout_e)
    eq_state_pf = B.refl_f(B.vm_state(), sout_e)

    if not is_final:
        sb.add_thm(eq_state_ty, eq_state_pf, caps=0, axiom_mask=0)
    else:
        one = B.w64_lit(1)
        eq_st = B.idf(B.w64(), B.vm_status(res_e), one)
        eq_r0 = B.idf(B.w64(), B.vm_reg(0, res_e), one)
        ctx = B.Ctx()
        acc_ty = B.sigma(ctx, eq_st, lambda _: eq_r0)
        acc_pf = B.pair(acc_ty, B.refl_f(B.w64(), one), B.refl_f(B.w64(), one))
        full_ty = B.sigma(ctx, eq_state_ty, lambda _: acc_ty)
        full_pf = B.pair(full_ty, eq_state_pf, acc_pf)
        sb.add_thm(full_ty, full_pf, caps=0, axiom_mask=0)

    return sb.build().slab_bytes


def emit_chunked_execution(
    prog: Sequence[int],
    inp: Sequence[int],
    mem_len: int,
    chunk_gas: int,
    max_chunks: int,
    out_dir: Path,
    prefix: str = "chunk",
) -> Dict[str, object]:
    """Simulate `(prog, inp)` in chunks of `chunk_gas` and emit chained `.slab` files."""
    if chunk_gas <= 0:
        raise ValueError("chunk_gas must be positive")
    out_dir.mkdir(parents=True, exist_ok=True)

    st = S.make_initial_state(mem_words=[0] * mem_len)
    chunks_meta: List[Dict[str, object]] = []
    total_gas = 0

    for idx in range(max_chunks):
        st_next, _ = S.silvm_exec(prog, inp, st, chunk_gas)
        halted = int(st_next.status) != 0
        is_final = halted or (idx + 1 == max_chunks)
        slab_bytes = build_chunk_slab(
            prog, inp, st, chunk_gas, st_next, is_final=(is_final and int(st_next.status) == 1 and int(st_next.regs[0]) == 1)
        )
        slab_name = f"{prefix}_{idx:03d}.slab"
        slab_path = out_dir / slab_name
        slab_path.write_bytes(slab_bytes)
        total_gas += chunk_gas
        chunks_meta.append(
            {
                "index": idx,
                "file": slab_name,
                "bytes": len(slab_bytes),
                "gas": chunk_gas,
                "in_pc": int(st.pc),
                "in_status": int(st.status),
                "out_pc": int(st_next.pc),
                "out_status": int(st_next.status),
                "out_reg0": int(st_next.regs[0]),
            }
        )
        st = st_next
        if halted:
            break

    manifest: Dict[str, object] = {
        "prefix": prefix,
        "chunk_gas": chunk_gas,
        "num_chunks": len(chunks_meta),
        "total_gas": total_gas,
        "final_status": int(st.status),
        "final_reg0": int(st.regs[0]),
        "chunks": chunks_meta,
    }
    (out_dir / f"{prefix}_manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    return manifest


def _self_test() -> None:
    """Emit a multi-chunk SilVM-0 countdown program in-memory and verify exact composition."""
    # pc=0: r1 = 5 (loop counter)
    # pc=1: r2 = 1 (decrement)
    # pc=2: r0 = 0 (zero borrow / accumulator)
    # pc=3: r1, r3 = r1 - r2 - r0
    # pc=4: if r1 != 0 jump to pc=3
    # pc=5: r0 = 1
    # pc=6: halt
    prog = [
        S.pack_inst(S.OP_MOVI, rd1=1, imm=5),
        S.pack_inst(S.OP_MOVI, rd1=2, imm=1),
        S.pack_inst(S.OP_MOVI, rd1=0, imm=0),
        S.pack_inst(S.OP_SUB_BORROW, rd1=1, rd2=3, rs1=1, rs2=2, rs3=0),
        S.pack_inst(S.OP_BR_IF, rs1=1, imm=3),
        S.pack_inst(S.OP_MOVI, rd1=0, imm=1),
        S.pack_inst(S.OP_HALT),
    ]
    inp: List[int] = []
    st0 = S.make_initial_state(mem_words=[0] * 4)

    # Split into chunks of gas = 6 steps each
    st = st0
    total_gas = 0
    chunk_count = 0
    for _ in range(10):
        st_next, _ = S.silvm_exec(prog, inp, st, 6)
        is_final = int(st_next.status) == 1 and int(st_next.regs[0]) == 1
        raw = build_chunk_slab(prog, inp, st, 6, st_next, is_final=is_final)
        dec = M.decode_slab(raw)
        assert dec.slab_caps == 0 and len(dec.items) == 1
        assert len(raw) < 65536
        total_gas += 6
        chunk_count += 1
        st = st_next
        if int(st.status) != 0:
            break

    mono, _ = S.silvm_exec(prog, inp, st0, total_gas)
    assert st == mono
    assert int(st.status) == 1 and int(st.regs[0]) == 1
    assert chunk_count >= 2
    print(
        f"[emit_chunked_silvm --self-test] PASS: chunks={chunk_count} "
        f"total_gas={total_gas} status={st.status} reg0={st.regs[0]}"
    )


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Emit chunked SilVM-0 snapshot-chaining .slab files.")
    ap.add_argument("--self-test", action="store_true", help="Run in-memory multi-chunk self-test.")
    args = ap.parse_args(argv)
    if args.self_test:
        _self_test()
        return 0
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
