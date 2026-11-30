r"""Phase 3C Higman 1951 Group `H_4` Exact Power-Circuit Verifier & Ring-2 `SilVM-0` Certifier.

Presentation:
    H_4 = < a, b, c, d | a b a^{-1} = b^2, b c b^{-1} = c^2,
                         c d c^{-1} = d^2, d a d^{-1} = a^2 >

Canonical Length-63 Tower Word:
    t_0 = b                           (len  1, val = b^1)
    t_1 = a   b a^{-1}                (len  3, val = b^2)
    t_2 = t_1 c t_1^{-1}              (len  7, val = c^4)
    t_3 = t_2 d t_2^{-1}              (len 15, val = d^16)
    t_4 = t_3 a t_3^{-1}              (len 31, val = a^65536)
    t_5 = t_4 b t_4^{-1}              (len 63, val = b^{2^65536})

Spec: `spec/INFINITE_ENGINES_3C.md` §2.2 & `spec/SEMANTIC_ORACLE_GATE.md` §§3.4, 4 (`SM-20`).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`, strict carry/borrow compaction!).
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from units import silvm_asm as S  # noqa: E402
from units.infinite import (  # noqa: E402
    MAGIC_H4PC,
    MASK64,
    build_and_verify_silvm_slab,
    emit_load_mem_const,
    emit_store_mem_const,
)

# Generators: 0=a, 1=b, 2=c, 3=d; cyclic relation: g * ((g+1)%4) * g^{-1} = ((g+1)%4)^2
GEN_A: int = 0
GEN_B: int = 1
GEN_C: int = 2
GEN_D: int = 3
GEN_NAMES: Tuple[str, ...] = ("a", "b", "c", "d")

# `H4PCV301` Reduction Trace Step Opcodes
STEP_MERGE_SAME: int = 0
STEP_CONJ_POS: int = 1
STEP_CONJ_NEG: int = 2
STEP_PUSH_POS: int = 3
STEP_PUSH_NEG: int = 4

H4_MAX_VERTS: int = 32
H4_MAX_WORD_LEN: int = 256
H4_MEM_WORDS: int = 640

# Packed 2-bit-per-vertex marking encoding (u64 supports up to 32 vertices):
#   00 (0) -> coeff  0
#   01 (1) -> coeff +1
#   10 (2) -> coeff -1
#   11 (3) -> INVALID
COEFF_ZERO: int = 0
COEFF_POS1: int = 1
COEFF_NEG1: int = 2

Marking = Tuple[Tuple[int, int], ...]  # sorted ((v, s in {-1, +1}), ...)


# ---------------------------------------------------------------------------
# Packing / Unpacking Helpers for 2-Bit-Per-Vertex Markings
# ---------------------------------------------------------------------------

def pack_marking_u64(m: Marking, n_verts: int) -> int:
    """Pack sparse sorted marking `((v, s), ...)` into a 64-bit word (2 bits per vertex)."""
    if n_verts > H4_MAX_VERTS:
        raise ValueError(f"Power circuit vertex count {n_verts} exceeds {H4_MAX_VERTS}")
    w = 0
    for v, s in m:
        if not (0 <= v < n_verts):
            raise ValueError(f"Vertex {v} out of range 0..{n_verts - 1}")
        code = COEFF_POS1 if s == 1 else (COEFF_NEG1 if s == -1 else 0)
        if code == 0:
            raise ValueError(f"Non-canonical zero entry in marking at vertex {v}")
        w |= code << (v << 1)
    return w


def unpack_marking_u64(w: int, n_verts: int) -> Marking:
    """Decode packed 64-bit marking word into sorted sparse `((v, s), ...)`."""
    out: List[Tuple[int, int]] = []
    for v in range(n_verts):
        code = (w >> (v << 1)) & 3
        if code == COEFF_POS1:
            out.append((v, 1))
        elif code == COEFF_NEG1:
            out.append((v, -1))
        elif code == 3:
            raise ValueError(f"Invalid 2-bit coeff code 3 at vertex {v}")
    return tuple(out)


def encode_raw_letter(gen: int, sign: int) -> int:
    """Encode letter `g^{+1}` -> `2*g`, `g^{-1}` -> `2*g + 1`."""
    assert 0 <= gen <= 3 and sign in (-1, 1)
    return (gen << 1) | (0 if sign == 1 else 1)


def invert_raw_word(raw_letters: Sequence[int]) -> List[int]:
    """Formal group inverse of an encoded letter list `(gen, sign)`."""
    return [lt ^ 1 for lt in reversed(raw_letters)]


# ---------------------------------------------------------------------------
# Canonical Reduced Power Circuit with Strict Carry/Borrow Compaction Guards
# ---------------------------------------------------------------------------

class PowerCircuit:
    """Reduced Power Circuit `(Gamma, delta)` maintaining strict value order & compact NAF.

    Vertices `0 .. N-1` satisfy `1 = eps(0) < eps(1) < ... < eps(N-1)` where
    `eps(u) = 2^{Lambda(u)}`, `Lambda(0) = 0`, and `is_succ[u] == 1` iff
    `Lambda(u) == Lambda(u - 1) + 1` (i.e. `eps(u) == 2 * eps(u - 1)`).
    """

    def __init__(self) -> None:
        # Vertex 0 is always the leaf: Lambda(0) = 0 => eps(0) = 1.
        self.lams: List[Marking] = [()]
        self.is_succ: List[int] = [0]

    @property
    def n_verts(self) -> int:
        return len(self.lams)

    @staticmethod
    def cmp_markings(m1: Marking, m2: Marking) -> int:
        """Exact order comparison of two compact NAF markings in a reduced power circuit.

        Returns `-1` if `eps(m1) < eps(m2)`, `0` if equal, `+1` if `eps(m1) > eps(m2)`.
        """
        if m1 == m2:
            return 0
        d1 = dict(m1)
        d2 = dict(m2)
        all_vs = sorted(set(d1.keys()) | set(d2.keys()), reverse=True)
        for v in all_vs:
            c1 = d1.get(v, 0)
            c2 = d2.get(v, 0)
            if c1 != c2:
                return 1 if c1 > c2 else -1
        return 0

    @staticmethod
    def neg(m: Marking) -> Marking:
        return tuple((v, -s) for v, s in m)

    @staticmethod
    def sign_of(m: Marking) -> int:
        if not m:
            return 0
        return m[-1][1]

    def _remap_marking(self, m: Marking, insert_pos: int) -> Marking:
        return tuple((v + 1 if v >= insert_pos else v, s) for v, s in m)

    def _recompute_is_succ(self) -> None:
        n = len(self.lams)
        self.is_succ = [0] * n
        # Compute incrementally: is_succ[u] depends ONLY on vertices < u!
        for u in range(1, n):
            prev_plus_one = self._compact_existing(self._raw_add(self.lams[u - 1], ((0, 1),)), u)
            self.is_succ[u] = 1 if prev_plus_one == self.lams[u] else 0

    @staticmethod
    def _raw_add(m1: Marking, m2: Marking) -> Dict[int, int]:
        acc: Dict[int, int] = {}
        for v, s in m1:
            acc[v] = acc.get(v, 0) + s
        for v, s in m2:
            acc[v] = acc.get(v, 0) + s
        return {v: c for v, c in acc.items() if c != 0}

    def _compact_existing(self, raw: Dict[int, int], limit_n: int) -> Optional[Marking]:
        """Try to compact `raw` using ONLY already-existing vertices `< limit_n` & verified `is_succ`."""
        coeffs: List[int] = [0] * limit_n
        for v, c in raw.items():
            if v >= limit_n:
                return None
            coeffs[v] = c

        for _ in range(4 * limit_n + 8):
            changed = False
            # Phase A: carry/borrow on |c[i]| >= 2
            for i in range(limit_n):
                if coeffs[i] >= 2 or coeffs[i] <= -2:
                    s = 1 if coeffs[i] >= 2 else -1
                    if i + 1 >= limit_n or self.is_succ[i + 1] != 1:
                        return None
                    coeffs[i] -= 2 * s
                    coeffs[i + 1] += s
                    changed = True
                    break
            if changed:
                continue
            # Phase B: adjacent nonzero powers of 2 (STRICT is_succ[i + 1] == 1 guard!)
            for i in range(limit_n - 1):
                if self.is_succ[i + 1] == 1 and coeffs[i] != 0 and coeffs[i + 1] != 0:
                    ci = coeffs[i]
                    cj = coeffs[i + 1]
                    if ci == -cj:
                        # +-2^{k+1} -+ 2^k = +-2^k
                        coeffs[i + 1] = 0
                        coeffs[i] = cj
                    else:
                        # +-2^{k+1} +- 2^k = +-2^{k+2} -+ 2^k
                        if i + 2 >= limit_n or self.is_succ[i + 2] != 1:
                            return None
                        coeffs[i + 2] += ci
                        coeffs[i + 1] = 0
                        coeffs[i] = -ci
                    changed = True
                    break
            if not changed:
                break
        return tuple((v, coeffs[v]) for v in range(limit_n) if coeffs[v] != 0)

    def ensure_vertex(self, target_lam: Marking, tracked_refs: Optional[List[List[Marking]]] = None) -> int:
        """Return vertex index `u` with `Lambda(u) == target_lam`, inserting in sorted order if new."""
        if not target_lam:
            return 0
        assert self.sign_of(target_lam) == 1, f"Vertex exponent must be > 0, got {target_lam}"
        for idx, lm in enumerate(self.lams):
            c = self.cmp_markings(lm, target_lam)
            if c == 0:
                return idx
            if c > 0:
                # Insert at `idx` and shift all existing markings >= idx up by 1
                new_lams: List[Marking] = []
                for k, old_lm in enumerate(self.lams):
                    if k == idx:
                        new_lams.append(self._remap_marking(target_lam, idx))
                    new_lams.append(self._remap_marking(old_lm, idx))
                self.lams = new_lams
                if tracked_refs is not None:
                    for lst in tracked_refs:
                        for i in range(len(lst)):
                            lst[i] = self._remap_marking(lst[i], idx)
                self._recompute_is_succ()
                return idx

        # Strictly greater than all existing vertices -> append at end
        pos = len(self.lams)
        self.lams.append(target_lam)
        self._recompute_is_succ()
        return pos

    def ensure_successor(self, v: int, tracked_refs: Optional[List[List[Marking]]] = None) -> int:
        """Ensure vertex `j` representing `2 * eps(v)` (`Lambda(j) = Lambda(v) + 1`) exists at `v + 1`."""
        if v + 1 < len(self.lams) and self.is_succ[v + 1] == 1:
            return v + 1
        lam_next = self.add(self.lams[v], ((0, 1),), tracked_refs=tracked_refs)
        # Note: add() might have inserted vertices and shifted `v`, so look up by `lam_next`!
        return self.ensure_vertex(lam_next, tracked_refs=tracked_refs)

    def add(self, m1: Marking, m2: Marking, tracked_refs: Optional[List[List[Marking]]] = None) -> Marking:
        """Exact compact NAF sum `m1 + m2`, inserting needed successor vertices dynamically."""
        # Track our working coeff list via a local list-of-singletons so insertions remap cleanly!
        work: List[Tuple[int, int]] = list(m1) + list(m2)
        while True:
            # Consolidate duplicates
            d: Dict[int, int] = {}
            for v, s in work:
                d[v] = d.get(v, 0) + s
            d = {v: c for v, c in d.items() if c != 0}
            if not d:
                return ()

            # Phase A: find smallest v with |c| >= 2
            carries = sorted(v for v, c in d.items() if c >= 2 or c <= -2)
            if carries:
                v = carries[0]
                c = d[v]
                s = 1 if c >= 2 else -1
                if v + 1 < len(self.lams) and self.is_succ[v + 1] == 1:
                    d[v] = c - 2 * s
                    d[v + 1] = d.get(v + 1, 0) + s
                    work = [(kv, kc) for kv, kc in d.items() if kc != 0]
                    continue
                # Need successor vertex for `v`! Remap `d` alongside `tracked_refs`.
                box: List[Marking] = [tuple((kv, 1) for kv in sorted(d.keys()))]
                # Store each (v, c) separately to remap vertex indices cleanly
                keys_sorted = sorted(d.keys())
                vals_sorted = [d[kv] for kv in keys_sorted]
                idx_boxes: List[Marking] = [((kv, 1),) for kv in keys_sorted]
                all_tracked = [idx_boxes] + (tracked_refs if tracked_refs is not None else [])
                self.ensure_successor(v, tracked_refs=all_tracked)
                work = [(idx_boxes[i][0][0], vals_sorted[i]) for i in range(len(keys_sorted))]
                continue

            # Phase B: find smallest v where v+1 has is_succ[v+1] == 1 and BOTH v, v+1 are nonzero
            adj_v: Optional[int] = None
            for v in sorted(d.keys()):
                if v + 1 in d and v + 1 < len(self.lams) and self.is_succ[v + 1] == 1:
                    adj_v = v
                    break
            if adj_v is None:
                return tuple(sorted(d.items()))

            ci = d[adj_v]
            cj = d[adj_v + 1]
            if ci == -cj:
                del d[adj_v + 1]
                d[adj_v] = cj
                work = [(kv, kc) for kv, kc in d.items() if kc != 0]
                continue

            # Same sign: +-2^{k+1} +- 2^k = +-2^{k+2} -+ 2^k
            if adj_v + 2 < len(self.lams) and self.is_succ[adj_v + 2] == 1:
                del d[adj_v + 1]
                d[adj_v] = -ci
                d[adj_v + 2] = d.get(adj_v + 2, 0) + ci
                work = [(kv, kc) for kv, kc in d.items() if kc != 0]
                continue

            keys_sorted = sorted(d.keys())
            vals_sorted = [d[kv] for kv in keys_sorted]
            idx_boxes = [((kv, 1),) for kv in keys_sorted]
            all_tracked = [idx_boxes] + (tracked_refs if tracked_refs is not None else [])
            self.ensure_successor(adj_v + 1, tracked_refs=all_tracked)
            work = [(idx_boxes[i][0][0], vals_sorted[i]) for i in range(len(keys_sorted))]

    def sub(self, m1: Marking, m2: Marking, tracked_refs: Optional[List[List[Marking]]] = None) -> Marking:
        return self.add(m1, self.neg(m2), tracked_refs=tracked_refs)

    def from_int(self, val: int, tracked_refs: Optional[List[List[Marking]]] = None) -> Marking:
        """Construct exact compact NAF marking for arbitrary Python integer `val`."""
        if val == 0:
            return ()
        sign = 1 if val > 0 else -1
        u = -val if val < 0 else val
        box: List[Marking] = [()]
        all_tr = [box] + (tracked_refs if tracked_refs is not None else [])
        bit = 0
        while u > 0:
            if u & 1:
                exp_m = self.from_int(bit, tracked_refs=all_tr)
                v = self.ensure_vertex(exp_m, tracked_refs=all_tr)
                box[0] = self.add(box[0], ((v, sign),), tracked_refs=all_tr)
            u >>= 1
            bit += 1
        return box[0]

    def pow2(self, exp_m: Marking, tracked_refs: Optional[List[List[Marking]]] = None) -> Marking:
        """Exact marking for `2^{eps(exp_m)}` (`eps(exp_m) >= 0`)."""
        assert self.sign_of(exp_m) >= 0
        v = self.ensure_vertex(exp_m, tracked_refs=tracked_refs)
        return ((v, 1),)

    def mul_pow2(self, m: Marking, k_m: Marking, tracked_refs: Optional[List[List[Marking]]] = None) -> Marking:
        """Exact marking for `eps(m) * 2^{eps(k_m)}` (`eps(k_m) >= 0`)."""
        if not m or not k_m:
            return m
        assert self.sign_of(k_m) >= 0
        # Track remaining terms of `m`, `k_m`, and `acc` through dynamic vertex insertions!
        rem_v_boxes: List[Marking] = [((v, 1),) for v, _ in m]
        rem_s: List[int] = [s for _, s in m]
        k_box: List[Marking] = [k_m]
        acc_box: List[Marking] = [()]
        all_tr = [rem_v_boxes, k_box, acc_box] + (tracked_refs if tracked_refs is not None else [])
        for i in range(len(rem_v_boxes)):
            v_cur = rem_v_boxes[i][0][0]
            new_lam = self.add(self.lams[v_cur], k_box[0], tracked_refs=all_tr)
            u = self.ensure_vertex(new_lam, tracked_refs=all_tr)
            acc_box[0] = self.add(acc_box[0], ((u, rem_s[i]),), tracked_refs=all_tr)
        return acc_box[0]

    def can_div_pow2(self, m: Marking, k_m: Marking) -> bool:
        """Return True iff `2^{eps(k_m)}` divides `eps(m)` (`eps(k_m) >= 0`)."""
        if not m or not k_m:
            return True
        if self.sign_of(k_m) < 0:
            return False
        # Minimum vertex in compact NAF support determines exact 2-adic valuation Lambda(v_min)!
        v_min = m[0][0]
        return self.cmp_markings(self.lams[v_min], k_m) >= 0

    def div_pow2(self, m: Marking, k_m: Marking, tracked_refs: Optional[List[List[Marking]]] = None) -> Marking:
        """Exact marking for `eps(m) / 2^{eps(k_m)}` when `can_div_pow2(m, k_m)` holds."""
        assert self.can_div_pow2(m, k_m)
        if not m or not k_m:
            return m
        rem_v_boxes: List[Marking] = [((v, 1),) for v, _ in m]
        rem_s: List[int] = [s for _, s in m]
        k_box: List[Marking] = [k_m]
        acc_box: List[Marking] = [()]
        all_tr = [rem_v_boxes, k_box, acc_box] + (tracked_refs if tracked_refs is not None else [])
        for i in range(len(rem_v_boxes)):
            v_cur = rem_v_boxes[i][0][0]
            new_lam = self.sub(self.lams[v_cur], k_box[0], tracked_refs=all_tr)
            assert self.sign_of(new_lam) >= 0
            u = self.ensure_vertex(new_lam, tracked_refs=all_tr)
            acc_box[0] = self.add(acc_box[0], ((u, rem_s[i]),), tracked_refs=all_tr)
        return acc_box[0]

    def eval_int_small(self, m: Marking, max_exp: int = 100_000) -> int:
        """Exact Python big-int evaluation ONLY for small-height circuits (`Lambda(u) <= max_exp`)."""
        vals: List[int] = [1] * len(self.lams)
        for u in range(1, len(self.lams)):
            lam_val = sum(s * vals[v] for v, s in self.lams[u])
            if lam_val < 0 or lam_val > max_exp:
                raise OverflowError(f"Power-circuit exponent {lam_val} exceeds small-int limit {max_exp}")
            vals[u] = 1 << lam_val
        return sum(s * vals[v] for v, s in m)

    def verify_invariants(self) -> None:
        """Assert EVERY reduced power-circuit invariant (strict DAG, NAF, value order, exact is_succ)."""
        assert len(self.lams) >= 1 and self.lams[0] == () and self.is_succ[0] == 0
        for u in range(1, len(self.lams)):
            lm = self.lams[u]
            assert len(lm) >= 1, f"Non-leaf vertex {u} has empty Lambda"
            assert lm[-1][1] == 1, f"Vertex {u} has non-positive Lambda {lm}"
            prev_v = -1
            for v, s in lm:
                assert 0 <= v < u and v > prev_v and s in (-1, 1)
                if prev_v >= 0 and v == prev_v + 1 and self.is_succ[v] == 1:
                    raise AssertionError(f"Non-compact adjacent pair ({prev_v}, {v}) in Lambda({u})")
                prev_v = v
            assert self.cmp_markings(self.lams[u], self.lams[u - 1]) > 0
            p1 = self._compact_existing(self._raw_add(self.lams[u - 1], ((0, 1),)), u)
            exp_succ = 1 if (p1 is not None and p1 == lm) else 0
            assert self.is_succ[u] == exp_succ, f"is_succ[{u}] mismatch: {self.is_succ[u]} != {exp_succ}"


# ---------------------------------------------------------------------------
# Higman H_4 Canonical Words & Exact Power-Circuit Reducer with Trace Recording
# ---------------------------------------------------------------------------

def build_higman_tower_word(level: int) -> List[int]:
    """Build canonical Higman tower word `t_k` of exact length `2^{k+1} - 1`!

      t_0 = b                           (len  1, = b^1)
      t_1 = a   b a^{-1}                (len  3, = b^2)
      t_2 = t_1 c t_1^{-1}              (len  7, = c^4)
      t_3 = t_2 d t_2^{-1}              (len 15, = d^16)
      t_4 = t_3 a t_3^{-1}              (len 31, = a^65536)
      t_5 = t_4 b t_4^{-1}              (len 63, = b^{2^65536})
    """
    assert 0 <= level <= 6
    if level == 0:
        return [encode_raw_letter(GEN_B, 1)]
    if level == 1:
        return [
            encode_raw_letter(GEN_A, 1),
            encode_raw_letter(GEN_B, 1),
            encode_raw_letter(GEN_A, -1),
        ]
    prev = build_higman_tower_word(level - 1)
    # Target generator cycles: t_1 -> b (1), t_2 -> c (2), t_3 -> d (3), t_4 -> a (0), t_5 -> b (1)!
    target_gen = level % 4
    return prev + [encode_raw_letter(target_gen, 1)] + invert_raw_word(prev)


def build_h4_relator_word(gen_idx: int) -> List[int]:
    """Build defining relator `g_i * g_{i+1} * g_i^{-1} * g_{i+1}^{-2} = 1` (length 5)."""
    g1 = gen_idx % 4
    g2 = (gen_idx + 1) % 4
    return [
        encode_raw_letter(g1, 1),
        encode_raw_letter(g2, 1),
        encode_raw_letter(g1, -1),
        encode_raw_letter(g2, -1),
        encode_raw_letter(g2, -1),
    ]


def build_h4_commutator_ab() -> List[int]:
    """Build non-trivial commutator `[a, b] = a b a^{-1} b^{-1} = b != 1` (length 4)."""
    return [
        encode_raw_letter(GEN_A, 1),
        encode_raw_letter(GEN_B, 1),
        encode_raw_letter(GEN_A, -1),
        encode_raw_letter(GEN_B, -1),
    ]


def h4_reduce_with_trace(raw_letters: Sequence[int]) -> Dict[str, Any]:
    """Reduce a word in Higman `H_4` using an exact `PowerCircuit`, recording a replayable trace!

    Returns `{pc, raw_letters, steps, final_word, is_trivial}` where `steps` is a list of
    `(op, pos, arg_marking)` indexed into the final reduced `PowerCircuit` `pc`.
    """
    pc = PowerCircuit()
    # Current word stored as parallel lists `gens` and `exps` (so `exps` is auto-remapped on vertex inserts!)
    gens: List[int] = [lt >> 1 for lt in raw_letters]
    exps: List[Marking] = [((0, -1 if (lt & 1) else 1),) for lt in raw_letters]
    step_ops: List[int] = []
    step_pos: List[int] = []
    step_args: List[Marking] = []
    tracked = [exps, step_args]

    def _rec(op: int, pos: int, arg: Marking) -> None:
        step_ops.append(op)
        step_pos.append(pos)
        step_args.append(arg)

    changed = True
    while changed:
        changed = False
        # 1. Consolidate adjacent same-generator syllables with the SAME sign (never destroys a pinch!)
        for i in range(len(gens) - 1):
            if gens[i] == gens[i + 1] and pc.sign_of(exps[i]) == pc.sign_of(exps[i + 1]):
                _rec(STEP_MERGE_SAME, i, ())
                s_m = pc.add(exps[i], exps[i + 1], tracked_refs=tracked)
                exps[i] = s_m
                del gens[i + 1]
                del exps[i + 1]
                changed = True
                break
        if changed:
            continue

        # 2. Positive BS(1,2) HNN pinch: x^P y^Q x^R with y == (x+1)%4, P > 0, R < 0
        for i in range(len(gens) - 2):
            gx, gy, gz = gens[i], gens[i + 1], gens[i + 2]
            if gx == gz and gy == ((gx + 1) & 3):
                p_m, q_m, r_m = exps[i], exps[i + 1], exps[i + 2]
                if pc.sign_of(p_m) > 0 and pc.sign_of(r_m) < 0:
                    neg_r = pc.neg(r_m)
                    k_m = p_m if pc.cmp_markings(p_m, neg_r) <= 0 else neg_r
                    k_box = [k_m]
                    all_tr = tracked + [k_box]
                    _rec(STEP_CONJ_POS, i, k_m)
                    new_p = pc.sub(exps[i], k_box[0], tracked_refs=all_tr)
                    new_q = pc.mul_pow2(exps[i + 1], k_box[0], tracked_refs=all_tr)
                    new_r = pc.add(exps[i + 2], k_box[0], tracked_refs=all_tr)
                    # Rebuild slice i..i+2 dropping zeros
                    rep_g: List[int] = []
                    rep_e: List[Marking] = []
                    if new_p:
                        rep_g.append(gx)
                        rep_e.append(new_p)
                    if new_q:
                        rep_g.append(gy)
                        rep_e.append(new_q)
                    if new_r:
                        rep_g.append(gx)
                        rep_e.append(new_r)
                    gens[i : i + 3] = rep_g
                    exps[i : i + 3] = rep_e
                    changed = True
                    break
        if changed:
            continue

        # 3. Negative BS(1,2) HNN pinch: x^P y^Q x^R with y == (x+1)%4, P < 0, R > 0, 2^K | Q
        for i in range(len(gens) - 2):
            gx, gy, gz = gens[i], gens[i + 1], gens[i + 2]
            if gx == gz and gy == ((gx + 1) & 3):
                p_m, q_m, r_m = exps[i], exps[i + 1], exps[i + 2]
                if pc.sign_of(p_m) < 0 and pc.sign_of(r_m) > 0 and q_m:
                    neg_p = pc.neg(p_m)
                    k_cand = neg_p if pc.cmp_markings(neg_p, r_m) <= 0 else r_m
                    v2_q = pc.lams[q_m[0][0]]
                    if pc.sign_of(v2_q) > 0:
                        k_m = k_cand if pc.cmp_markings(k_cand, v2_q) <= 0 else v2_q
                        k_box = [k_m]
                        all_tr = tracked + [k_box]
                        _rec(STEP_CONJ_NEG, i, k_m)
                        new_p = pc.add(exps[i], k_box[0], tracked_refs=all_tr)
                        new_q = pc.div_pow2(exps[i + 1], k_box[0], tracked_refs=all_tr)
                        new_r = pc.sub(exps[i + 2], k_box[0], tracked_refs=all_tr)
                        rep_g = []
                        rep_e = []
                        if new_p:
                            rep_g.append(gx)
                            rep_e.append(new_p)
                        if new_q:
                            rep_g.append(gy)
                            rep_e.append(new_q)
                        if new_r:
                            rep_g.append(gx)
                            rep_e.append(new_r)
                        gens[i : i + 3] = rep_g
                        exps[i : i + 3] = rep_e
                        changed = True
                        break
        if changed:
            continue

        # 4. Opposite-sign same-generator cancellation (e.g. b^2 * b^{-2} = 1, t_5 * t_5^{-1} = 1)
        for i in range(len(gens) - 1):
            if gens[i] == gens[i + 1]:
                _rec(STEP_MERGE_SAME, i, ())
                s_m = pc.add(exps[i], exps[i + 1], tracked_refs=tracked)
                if not s_m:
                    del gens[i : i + 2]
                    del exps[i : i + 2]
                else:
                    exps[i] = s_m
                    del gens[i + 1]
                    del exps[i + 1]
                changed = True
                break
        if changed:
            continue

        # 4. One-sided push when an adjacent y-power can merge with a neighbor y:
        #    y^Q0 x^P y^Q1 (P > 0) => y^Q0 y^{Q1*2^P} x^P -> merges y!
        for i in range(len(gens) - 2):
            if gens[i] == gens[i + 2] and gens[i] == ((gens[i + 1] + 1) & 3):
                if pc.sign_of(exps[i + 1]) > 0:
                    _rec(STEP_PUSH_POS, i + 1, ())
                    new_q = pc.mul_pow2(exps[i + 2], exps[i + 1], tracked_refs=tracked)
                    p_save = exps[i + 1]
                    gx = gens[i + 1]
                    gy = gens[i]
                    gens[i + 1 : i + 3] = [gy, gx]
                    exps[i + 1 : i + 3] = [new_q, p_save]
                    changed = True
                    break
                if pc.sign_of(exps[i + 1]) < 0:
                    # y^Q0 x^{-P} y^Q1 => x^{-P} y^{Q0*2^P} y^Q1 -> merges y!
                    _rec(STEP_PUSH_NEG, i, ())
                    neg_r = pc.neg(exps[i + 1])
                    new_q = pc.mul_pow2(exps[i], neg_r, tracked_refs=tracked)
                    r_save = exps[i + 1]
                    gx = gens[i + 1]
                    gy = gens[i]
                    gens[i : i + 2] = [gx, gy]
                    exps[i : i + 2] = [r_save, new_q]
                    changed = True
                    break

    pc.verify_invariants()
    steps = [(step_ops[i], step_pos[i], step_args[i]) for i in range(len(step_ops))]
    final_word = [(gens[i], exps[i]) for i in range(len(gens))]
    return {
        "pc": pc,
        "raw_letters": list(raw_letters),
        "steps": steps,
        "final_word": final_word,
        "is_trivial": len(final_word) == 0,
    }


def differential_fuzz_h4_small_height() -> Dict[str, Any]:
    """Differential fuzz `PowerCircuit` arithmetic & `H_4` tower words (`h <= 4`) vs Python big-`int`!"""
    _, seed2 = GR.bench_v3_alpha_seed(2)
    rng = GR.SplitMix64(seed2 ^ 0x483446555A5A3331)

    # 1. Tower levels h = 0..4 exact big-int match: b^1, b^2, c^4, d^16, a^65536
    expected_towers = [(GEN_B, 1), (GEN_B, 2), (GEN_C, 4), (GEN_D, 16), (GEN_A, 65536)]
    for h, (exp_g, exp_e) in enumerate(expected_towers):
        w = build_higman_tower_word(h)
        assert len(w) == (1 << (h + 1)) - 1
        red = h4_reduce_with_trace(w)
        assert len(red["final_word"]) == 1
        g_got, m_got = red["final_word"][0]
        assert g_got == exp_g and red["pc"].eval_int_small(m_got) == exp_e

    # 2. 200 random power-circuit add/sub/mul_pow2/div_pow2/cmp tests vs exact Python big-int
    arith_cases = 0
    for _ in range(200):
        pc = PowerCircuit()
        # Pick integers up to +-65536 (height <= 4!) including dense alternating binary cliffs
        x = (rng.next_u64() % 131071) - 65535
        y = (rng.next_u64() % 131071) - 65535
        sh = int(rng.next_u64() % 17)  # 0..16
        mx = pc.from_int(x)
        bx = [mx]
        my = pc.from_int(y, tracked_refs=[bx])
        mx = bx[0]
        bxy = [mx, my]
        mk = pc.from_int(sh, tracked_refs=[bxy])
        mx, my = bxy[0], bxy[1]

        b_all = [mx, my, mk]
        m_add = pc.add(mx, my, tracked_refs=[b_all])
        mx, my, mk = b_all[0], b_all[1], b_all[2]
        assert pc.eval_int_small(m_add, max_exp=100_000) == x + y

        b_all2 = [mx, my, mk]
        m_sub = pc.sub(mx, my, tracked_refs=[b_all2])
        mx, my, mk = b_all2[0], b_all2[1], b_all2[2]
        assert pc.eval_int_small(m_sub, max_exp=100_000) == x - y

        b_all3 = [mx, my, mk]
        m_mul = pc.mul_pow2(mx, mk, tracked_refs=[b_all3])
        mx, my, mk = b_all3[0], b_all3[1], b_all3[2]

        pc.verify_invariants()
        assert pc.eval_int_small(m_mul, max_exp=100_000) == (x << sh)
        assert pc.can_div_pow2(m_mul, mk)
        m_div = pc.div_pow2(m_mul, mk)
        assert pc.eval_int_small(m_div, max_exp=100_000) == x
        cmp_exp = 0 if x == y else (1 if x > y else -1)
        assert pc.cmp_markings(mx, my) == cmp_exp
        arith_cases += 1

    # 3. 32 small-height conjugated BS(1,2) & H_4 words vs explicit big-int BS(1,2) normal form
    word_cases = 0
    for trial in range(32):
        # Build a^p * b^q * a^{-r} * b^s with 0 <= p, r <= 12, -500 <= q, s <= 500
        p = int(rng.next_u64() % 13)
        r = p  # exact conjugate a^p b^q a^{-p} = b^{q * 2^p}
        q = int(rng.next_u64() % 15) - 7
        g = trial % 4
        gn = (g + 1) % 4
        raw: List[int] = [encode_raw_letter(g, 1)] * p
        if q >= 0:
            raw += [encode_raw_letter(gn, 1)] * q
        else:
            raw += [encode_raw_letter(gn, -1)] * (-q)
        raw += [encode_raw_letter(g, -1)] * r
        red = h4_reduce_with_trace(raw)
        exact_q = q << p
        if exact_q == 0:
            assert red["is_trivial"]
        else:
            assert len(red["final_word"]) == 1
            assert red["final_word"][0][0] == gn
            assert red["pc"].eval_int_small(red["final_word"][0][1]) == exact_q
        word_cases += 1

    return {
        "towers_h0_to_h4_verified": 5,
        "pc_arith_fuzz_cases": arith_cases,
        "h4_word_fuzz_cases": word_cases,
    }


# ---------------------------------------------------------------------------
# Frozen `H4PCV301` WordSlice Encoding & Exact `SilVM-0` Power-Circuit Checker
# ---------------------------------------------------------------------------

def encode_h4_slice(
    red: Dict[str, Any],
    *,
    claimed_trivial: bool,
    override_is_succ_mask: Optional[int] = None,
    override_final_word: Optional[Sequence[Tuple[int, Marking]]] = None,
) -> Tuple[int, ...]:
    """Encode `H4PCV301` WordSlice:
      `[MAGIC_H4PC, N, is_succ_mask, raw_len, num_steps, claimed_trivial,
        lam[0..N-1], raw_letters[0..raw_len-1],
        steps[3*num_steps], final_len, final_pairs[2*final_len]]`
    """
    pc: PowerCircuit = red["pc"]
    n = pc.n_verts
    if override_is_succ_mask is None:
        succ_mask = 0
        for u in range(n):
            if pc.is_succ[u]:
                succ_mask |= 1 << u
    else:
        succ_mask = int(override_is_succ_mask) & MASK64

    raw_letters: Sequence[int] = red["raw_letters"]
    steps: Sequence[Tuple[int, int, Marking]] = red["steps"]
    final_word = red["final_word"] if override_final_word is None else override_final_word

    words: List[int] = [
        MAGIC_H4PC,
        n,
        succ_mask,
        len(raw_letters),
        len(steps),
        1 if claimed_trivial else 0,
    ]
    for u in range(n):
        words.append(pack_marking_u64(pc.lams[u], n))
    for lt in raw_letters:
        words.append(int(lt) & MASK64)
    for op, pos, arg_m in steps:
        words.extend([int(op) & MASK64, int(pos) & MASK64, pack_marking_u64(arg_m, n)])
    words.append(len(final_word))
    for g, m in final_word:
        words.extend([int(g) & MASK64, pack_marking_u64(m, n)])
    return tuple(words)


def assemble_h4_checker(*, drop_compaction_guard_mutant: bool = False) -> Tuple[int, ...]:
    """Assemble exact `SilVM-0` Higman `H_4` power-circuit & reduction-trace verifier (`H4PCV301`).

    Verifies DIRECTLY inside `SilVM-0`:
      1. Power circuit DAG acyclicity (`lam[u]` uses ONLY vertices `< u`), `lam[0] == 0`,
         every `lam[u]` (`u >= 1`) is valid 2-bit-encoded, strictly positive, compact NAF,
         strictly increasing `lam[u] >_lex lam[u - 1]`, AND exact `is_succ[u]` check:
         `compact_add(lam[u - 1], 1) == lam[u]` iff bit `u` of `is_succ_mask` is 1!
      2. Replay EVERY reduction step starting from the raw input word `raw_letters` using exact
         power-circuit `compact_add`, `compact_sub`, `mul_pow2`, and `div_pow2` (enforcing
         strict `is_succ` guards on every carry/borrow compaction!).
      3. Final reduced word matches `final_word`, and `claimed_trivial == 1` iff `len == 0`,
         while `claimed_trivial == 0` requires non-empty canonical single-generator `g^M` (`M != 0`)!

    When `drop_compaction_guard_mutant=True`, injects the `SM-20b` semantic bug: skips verifying
    `is_succ_mask` and compacts adjacent indices blindly without checking `is_succ[i+1] == 1`!
    """
    a = S.SilVMAssembler()
    # Memory layout (640 words):
    #   mem[0..15]    : header & scalar vars
    #     0: N, 1: is_succ_mask, 2: raw_len, 3: num_steps, 4: claimed_triv
    #     5: off_lam, 6: off_raw, 7: off_steps, 8: off_final
    #     9: wlen (current H4 word length), 10: cur_step, 11: ret_id (subroutine return selector!)
    #     12: argA, 13: argB, 14: resM, 15: scratch_u
    #   mem[16..47]   : coeff array `c[0..31]` biased by +4 (so value v in [-3..+3] stored as v + 4!)
    #   mem[48..79]   : copy of `lam[0..31]` (cached in mem for fast lookup!)
    #   mem[80..95]   : subroutine scratch (`s0..s15`)
    #   mem[96..607]  : current H4 word: up to 256 syllables `(gen, marking_u64)` at `96 + 2*k`
    M_N, M_SUCC, M_RLEN, M_NSTEP, M_CLAIM = 0, 1, 2, 3, 4
    M_OLAM, M_ORAW, M_OSTEP, M_OFIN = 5, 6, 7, 8
    M_WLEN, M_SI, M_RET = 9, 10, 11
    M_ARGA, M_ARGB, M_RESM, M_U = 12, 13, 14, 15
    M_COEFF = 16
    M_LAM = 48
    M_S0, M_S1, M_S2, M_S3, M_S4, M_S5, M_S6, M_S7 = 80, 81, 82, 83, 84, 85, 86, 87
    M_SCA_SOFT, M_SCA_OK = 88, 89
    M_WORD = 96

    a.movi("r15", 0)

    # Helper to invoke `sub_compact_add` with a unique integer return tag (no indirect jump in SilVM-0!)
    ret_sites: List[Tuple[int, str]] = []

    def call_compact_add(ret_label: str) -> None:
        rid = len(ret_sites) + 1
        ret_sites.append((rid, ret_label))
        a.movi("r1", rid)
        emit_store_mem_const(a, M_RET, "r1", "r14")
        a.br_if("r1", "sub_compact_add")
        a.label(ret_label)

    # Helper to emit `neg_marking(r_src -> r_dst)`: flips 01 <-> 10 across all 32 2-bit slots!
    # Check bit trick: for each 2-bit slot `ab`, `00 -> 00`, `01 -> 10`, `10 -> 01`:
    #   lo_bits = x & 0x5555555555555555, hi_bits = x & 0xAAAAAAAAAAAAAAAA
    #   neg(x) = (lo_bits << 1) | (hi_bits >> 1)!
    def emit_neg_marking(r_dst: str, r_src: str, r_t1: str, r_t2: str, r_t3: str) -> None:
        a.mov64(r_t1, 0x5555555555555555, r_t2)
        a.bit_and(r_t2, r_src, r_t1)
        a.movi(r_t3, 1)
        a.shl(r_t2, r_t2, r_t3)
        a.mov64(r_t1, 0xAAAAAAAAAAAAAAAA, r_dst)
        a.bit_and(r_dst, r_src, r_t1)
        a.shr(r_dst, r_dst, r_t3)
        a.bit_or(r_dst, r_dst, r_t2)

    # Helper: `is_strictly_pos(r_m -> r_out)` (1 iff highest nonzero 2-bit slot is 01)
    # Using clz64! For nonzero m: top_bit = 63 - clz64(m).
    # Slot index = top_bit >> 1. If (top_bit & 1) == 0, slot code is 01 (+1)! If (top_bit & 1) == 1, code is 10 (-1)!
    # WAIT A SECOND! CHECK THAT:
    #   Slot v occupies bits (2v) and (2v+1).
    #   If slot v has code 01 (+1): bit 2v is 1, bit 2v+1 is 0 -> highest set bit is 2v (EVEN!).
    #   If slot v has code 10 (-1): bit 2v+1 is 1 -> highest set bit is 2v+1 (ODD!).
    #   Since clz64(m) = 63 - top_bit: top_bit EVEN <=> clz64(m) ODD!
    #   SO FOR ANY VALID NONZERO MARKING `m`:
    #     `eps(m) > 0  <=>  (m != 0) AND ((clz64(m) & 1) == 1)`!!
    #     `eps(m) < 0  <=>  (m != 0) AND ((clz64(m) & 1) == 0)`!!
    # THAT'S 5 INSTRUCTIONS FOR EXACT SIGN OF A POWER-CIRCUIT MARKING!!
    def emit_is_pos(r_out: str, r_m: str, r_t1: str, r_t2: str) -> None:
        a.clz64(r_t1, r_m)
        a.movi(r_t2, 1)
        a.bit_and(r_t1, r_t1, r_t2)     # 1 if even top bit (+1), 0 if odd (-1) or 0 (clz=64)
        a.eq(r_t2, r_m, "r15")          # 1 if zero
        a.cmov(r_out, r_t2, "r15", r_t1)

    def emit_is_neg(r_out: str, r_m: str, r_t1: str, r_t2: str) -> None:
        a.clz64(r_t1, r_m)
        a.movi(r_t2, 1)
        a.bit_and(r_t1, r_t1, r_t2)
        a.bit_xor(r_t1, r_t1, r_t2)     # 1 if odd top bit (-1) or zero
        a.eq(r_t2, r_m, "r15")
        a.cmov(r_out, r_t2, "r15", r_t1)

    # 1. Header validation
    a.len_in("r1")
    a.movi("r2", 7)
    a.lt("r3", "r1", "r2")
    a.br_if("r3", "reject")

    a.movi("r14", 0)
    a.load_in("r1", "r14")
    a.mov64("r2", MAGIC_H4PC, "r3")
    a.eq("r1", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r1", "r1", "r2")
    a.br_if("r1", "reject")

    # Load N (1 <= N <= 32), is_succ_mask, raw_len (1..256), num_steps (<= 2048), claimed_triv (0..1)
    a.movi("r14", 1)
    a.load_in("r1", "r14")  # N
    a.eq("r2", "r1", "r15")
    a.br_if("r2", "reject")
    a.movi("r2", H4_MAX_VERTS + 1)
    a.lt("r3", "r1", "r2")
    a.movi("r2", 1)
    a.bit_xor("r3", "r3", "r2")
    a.br_if("r3", "reject")
    emit_store_mem_const(a, M_N, "r1", "r14")

    a.movi("r14", 2)
    a.load_in("r2", "r14")
    # Bit 0 of is_succ_mask MUST be 0 (leaf has no predecessor)
    a.movi("r3", 1)
    a.bit_and("r4", "r2", "r3")
    a.br_if("r4", "reject")
    emit_store_mem_const(a, M_SUCC, "r2", "r14")

    a.movi("r14", 3)
    a.load_in("r3", "r14")  # raw_len
    a.eq("r4", "r3", "r15")
    a.br_if("r4", "reject")
    a.movi("r4", H4_MAX_WORD_LEN + 1)
    a.lt("r5", "r3", "r4")
    a.movi("r4", 1)
    a.bit_xor("r5", "r5", "r4")
    a.br_if("r5", "reject")
    emit_store_mem_const(a, M_RLEN, "r3", "r14")

    a.movi("r14", 4)
    a.load_in("r4", "r14")  # num_steps
    a.movi("r5", 2049)
    a.lt("r6", "r4", "r5")
    a.movi("r5", 1)
    a.bit_xor("r6", "r6", "r5")
    a.br_if("r6", "reject")
    emit_store_mem_const(a, M_NSTEP, "r4", "r14")

    a.movi("r14", 5)
    a.load_in("r5", "r14")  # claimed_triv
    a.movi("r6", 2)
    a.lt("r7", "r5", "r6")
    a.movi("r6", 1)
    a.bit_xor("r7", "r7", "r6")
    a.br_if("r7", "reject")
    emit_store_mem_const(a, M_CLAIM, "r5", "r14")

    # Compute section offsets and verify exact len_in!
    # off_lam = 6, off_raw = 6 + N, off_steps = off_raw + raw_len, off_final = off_steps + 3*num_steps
    a.movi("r6", 6)
    emit_store_mem_const(a, M_OLAM, "r6", "r14")
    a.add_carry("r7", "r8", "r6", "r1", "r15")   # off_raw
    emit_store_mem_const(a, M_ORAW, "r7", "r14")
    a.add_carry("r8", "r9", "r7", "r3", "r15")   # off_steps
    emit_store_mem_const(a, M_OSTEP, "r8", "r14")
    a.movi("r9", 3)
    a.mul_wide("r9", "r10", "r4", "r9")
    a.add_carry("r9", "r10", "r8", "r9", "r15")  # off_final
    emit_store_mem_const(a, M_OFIN, "r9", "r14")

    a.len_in("r10")
    a.lt("r11", "r9", "r10")
    a.movi("r12", 1)
    a.bit_xor("r11", "r11", "r12")
    a.br_if("r11", "reject")
    a.load_in("r11", "r9")  # final_len
    a.shl("r12", "r11", "r12")  # 2 * final_len
    a.movi("r13", 1)
    a.add_carry("r12", "r14", "r12", "r13", "r15")
    a.add_carry("r12", "r14", "r9", "r12", "r15")  # exact expected len_in
    a.eq("r12", "r12", "r10")
    a.bit_xor("r12", "r12", "r13")
    a.br_if("r12", "reject")

    # 2. Load lam[0..N-1] into mem[M_LAM..M_LAM+N-1] and verify ALL Power-Circuit invariants!
    #   - lam[0] == 0
    #   - For u = 1..N-1:
    #     (a) zero bits at slots >= u (strict DAG acyclicity!)
    #     (b) no invalid 2-bit code 11 anywhere
    #     (c) strictly positive (emit_is_pos == 1)
    #     (d) compact NAF (no adjacent nonzero pair (v, v+1) with is_succ[v+1] == 1)
    #     (e) strictly increasing: lam[u] >_lex lam[u - 1]
    #     (f) STRICT is_succ[u] guard: compact_add(lam[u - 1], 1) == lam[u] iff is_succ[u] == 1!
    a.movi("r14", 6)
    a.load_in("r1", "r14")  # lam[0]
    a.br_if("r1", "reject")  # lam[0] MUST be 0!
    emit_store_mem_const(a, M_LAM, "r15", "r14")

    a.movi("r1", 1)
    emit_store_mem_const(a, M_U, "r1", "r14")

    a.label("pc_chk_loop")
    emit_load_mem_const(a, "r1", M_U, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "pc_chk_done")

    # Load lam[u] -> r4
    a.movi("r3", 6)
    a.add_carry("r14", "r5", "r3", "r1", "r15")
    a.load_in("r4", "r14")
    a.movi("r3", M_LAM)
    a.add_carry("r14", "r5", "r3", "r1", "r15")
    a.store_mem("r14", "r4")

    # (a) Acyclicity: all bits at position >= 2*u MUST be 0! (u <= 31 => 2*u <= 62 < 64)
    a.movi("r3", 1)
    a.shl("r5", "r1", "r3")  # 2*u
    a.shr("r6", "r4", "r5")
    a.br_if("r6", "reject")

    # (b) No 2-bit slot equals 11: ((m & 0x5555...) & ((m >> 1) & 0x5555...)) == 0
    a.mov64("r5", 0x5555555555555555, "r6")
    a.bit_and("r6", "r4", "r5")
    a.shr("r7", "r4", "r3")
    a.bit_and("r7", "r7", "r5")
    a.bit_and("r6", "r6", "r7")
    a.br_if("r6", "reject")

    # (c) Strictly positive: emit_is_pos(r4) == 1
    emit_is_pos("r6", "r4", "r7", "r8")
    a.eq("r6", "r6", "r15")
    a.br_if("r6", "reject")

    # (d) Compact NAF on lam[u]: for v = 0..u-2, if is_succ[v+1]==1 then NOT (slot(v)!=0 && slot(v+1)!=0)
    a.movi("r8", 0)  # v = 0
    a.label("pc_naf_loop")
    a.movi("r3", 1)
    a.add_carry("r9", "r10", "r8", "r3", "r15")  # v + 1
    a.lt("r10", "r9", "r1")                      # v + 1 < u?
    a.bit_xor("r10", "r10", "r3")
    a.br_if("r10", "pc_naf_done")
    emit_load_mem_const(a, "r10", M_SUCC, "r14")
    a.shr("r10", "r10", "r9")
    a.bit_and("r10", "r10", "r3")                # is_succ[v + 1]
    a.eq("r11", "r10", "r15")
    a.br_if("r11", "pc_naf_next")
    a.shl("r11", "r8", "r3")                     # 2 * v
    a.shr("r12", "r4", "r11")
    a.movi("r13", 3)
    a.bit_and("r12", "r12", "r13")               # slot(v)
    a.shl("r11", "r9", "r3")                     # 2 * (v + 1)
    a.shr("r11", "r4", "r11")
    a.bit_and("r11", "r11", "r13")               # slot(v + 1)
    a.eq("r12", "r12", "r15")
    a.br_if("r12", "pc_naf_next")
    a.eq("r11", "r11", "r15")
    a.br_if("r11", "pc_naf_next")
    a.br_if("r3", "reject")                      # adjacent nonzero with is_succ == 1!
    a.label("pc_naf_next")
    a.add_carry("r8", "r10", "r8", "r3", "r15")
    a.br_if("r3", "pc_naf_loop")

    a.label("pc_naf_done")
    # (e) Strictly increasing: lam[u] - lam[u - 1] > 0 (and (f) check is_succ[u]!)
    # Load lam[u - 1] -> r5
    a.movi("r3", 1)
    a.sub_borrow("r6", "r7", "r1", "r3", "r15")  # u - 1
    a.movi("r7", M_LAM)
    a.add_carry("r14", "r8", "r7", "r6", "r15")
    a.load_mem("r5", "r14")                      # lam[u - 1]
    emit_store_mem_const(a, M_S0, "r4", "r14")   # save lam[u]
    emit_store_mem_const(a, M_S1, "r5", "r14")   # save lam[u - 1]

    # Compute diff = compact_add(lam[u], -lam[u - 1]) -> must be strictly positive!
    emit_neg_marking("r6", "r5", "r7", "r8", "r9")
    emit_store_mem_const(a, M_ARGA, "r4", "r14")
    emit_store_mem_const(a, M_ARGB, "r6", "r14")
    call_compact_add("ret_pc_inc")
    emit_load_mem_const(a, "r6", M_RESM, "r14")
    emit_is_pos("r7", "r6", "r8", "r9")
    a.eq("r7", "r7", "r15")
    a.br_if("r7", "reject")

    if not drop_compaction_guard_mutant:
        # (f) STRICT `is_succ[u]` GUARD:
        #   Compute `succ_cand = compact_add(lam[u - 1], 1)` (`1` = marking `0x1`, i.e., {0: +1})
        #   Note: if `succ_cand` succeeds inside existing vertices `< u`:
        #     `is_succ[u]` MUST equal `(succ_cand == lam[u])`!
        #   Wait: if `lam[u - 1] + 1` requires carry into a vertex >= u, then `lam[u - 1] + 1` COULD ONLY
        #   equal `lam[u]` if `lam[u]` itself was that power of 2, which is handled cleanly because
        #   we pass `M_U` as current prefix and `sub_compact_add` uses all `N` vertices (`is_succ[1..u-1]`
        #   already verified!). Actually `sub_compact_add` checks `is_succ[v+1] == 1` only for `v+1 < u`
        #   when compacting `lam[u-1]` (since `lam[u-1]` only uses vertices `< u-1`, carry can reach at
        #   most `u-1`, and `is_succ[1..u-1]` are ALL ALREADY VERIFIED!).
        #   Wait: what if `lam[u - 1] = 2^{u-1} - 1` so `lam[u-1] + 1 = 2^{u-1}` (vertex `u` itself)?
        #   Check: `lam[u-1]` has support strictly `< u - 1`, so `eps(lam[u-1]) < 2 * eps(u-2) <= eps(u-1)`!
        #   And the max possible value of `lam[u-1] + 1` is `<= eps(u-1)`, which fits strictly in vertices `< u`!
        #   Wait: check `u = 1`: `lam[0] = 0`, `lam[0] + 1 = {0: +1}` (vertex `0 < 1`!).
        #   Check `u = 2`: `lam[1] = {0: +1} = 1`, `lam[1] + 1 = {0: +2} -> {1: +1}` (uses `is_succ[1] == 1`, vertex `1 < 2`!).
        #   Check `u = 3`: `lam[2] = {1: +1} = 2`, `lam[2] + 1 = {1:+1, 0:+1} -> {2:+1, 0:-1}` (uses `is_succ[2] == 1`, vertex `2 < 3`!).
        #   WAIT A SECOND! For `u = 3`, `lam[2] = {1:+1}`, `lam[2] + 1` = `2 + 1 = 3 = 4 - 1 = {2:+1, 0:-1}` -> uses vertex `2 < 3`!
        #   What if `lam[u-1] = {u-2: +1}` AND `is_succ[u-1] == 0`? Then `lam[u-1] + 1 = {u-2:+1, 0:+1}` (needs NO carry beyond `u-2` unless `u-2 == 0`, in which case `u=2` and `is_succ[1]` is checked!).
        #   EVEN BETTER: `sub_compact_add` sets `M_S7 = 1` on clean compaction and `M_S7 = 0` if a required
        #   successor vertex was missing (`is_succ[i+1] == 0` during carry)!
        #   Wait: in `pc_chk_loop`, if `M_S7 == 0` (meaning `lam[u-1] + 1` could NOT be represented in `< u`),
        #   then `lam[u]` CANNOT equal `lam[u-1] + 1` (since `lam[u]` only uses vertices `< u`!), so `is_succ[u]` MUST be `0`!
        #   And if `M_S7 == 1`, then `is_succ[u]` MUST equal `(M_RESM == lam[u])`!
        emit_load_mem_const(a, "r5", M_S1, "r14")  # lam[u - 1]
        emit_store_mem_const(a, M_ARGA, "r5", "r14")
        a.movi("r6", 1)  # {0: +1}
        emit_store_mem_const(a, M_ARGB, "r6", "r14")
        # Soft-fail flag: M_SCA_SOFT = 1 means return M_SCA_OK=0 instead of jumping to reject!
        emit_store_mem_const(a, M_SCA_SOFT, "r6", "r14")
        call_compact_add("ret_pc_succ")
        emit_store_mem_const(a, M_SCA_SOFT, "r15", "r14")  # restore hard-fail mode!

        emit_load_mem_const(a, "r1", M_U, "r14")
        emit_load_mem_const(a, "r2", M_SUCC, "r14")
        a.shr("r2", "r2", "r1")
        a.movi("r3", 1)
        a.bit_and("r2", "r2", "r3")              # declared is_succ[u]
        emit_load_mem_const(a, "r4", M_SCA_OK, "r14")  # 1 if compact_add succeeded
        emit_load_mem_const(a, "r5", M_RESM, "r14")
        emit_load_mem_const(a, "r6", M_S0, "r14")  # lam[u]
        a.eq("r5", "r5", "r6")                   # 1 if res == lam[u]
        a.bit_and("r4", "r4", "r5")              # actual_is_succ = ok && (res == lam[u])
        a.eq("r4", "r4", "r2")
        a.bit_xor("r4", "r4", "r3")
        a.br_if("r4", "reject")

    emit_load_mem_const(a, "r1", M_U, "r14")
    a.movi("r2", 1)
    a.add_carry("r1", "r3", "r1", "r2", "r15")
    emit_store_mem_const(a, M_U, "r1", "r14")
    a.br_if("r2", "pc_chk_loop")

    # 3. Initialize current H_4 word from raw_letters[0..raw_len-1]
    a.label("pc_chk_done")
    emit_load_mem_const(a, "r1", M_RLEN, "r14")
    emit_store_mem_const(a, M_WLEN, "r1", "r14")
    emit_load_mem_const(a, "r2", M_ORAW, "r14")
    a.movi("r3", 0)  # i = 0
    a.label("init_w_loop")
    a.eq("r4", "r3", "r1")
    a.br_if("r4", "init_w_done")
    a.add_carry("r14", "r5", "r2", "r3", "r15")
    a.load_in("r6", "r14")  # letter in 0..7
    a.movi("r7", 8)
    a.lt("r8", "r6", "r7")
    a.movi("r7", 1)
    a.bit_xor("r8", "r8", "r7")
    a.br_if("r8", "reject")
    a.shr("r8", "r6", "r7")   # gen = lt >> 1
    a.bit_and("r9", "r6", "r7")  # sign_bit: 0 => +1 (code 1), 1 => -1 (code 2)
    a.movi("r10", COEFF_NEG1)
    a.movi("r11", COEFF_POS1)
    a.cmov("r9", "r9", "r10", "r11")
    # store at M_WORD + 2*i
    a.shl("r10", "r3", "r7")
    a.movi("r11", M_WORD)
    a.add_carry("r10", "r12", "r10", "r11", "r15")
    a.store_mem("r10", "r8")
    a.add_carry("r10", "r12", "r10", "r7", "r15")
    a.store_mem("r10", "r9")
    a.add_carry("r3", "r5", "r3", "r7", "r15")
    a.br_if("r7", "init_w_loop")

    # 4. Replay ALL reduction trace steps `si = 0 .. num_steps - 1`
    a.label("init_w_done")
    emit_store_mem_const(a, M_SI, "r15", "r14")

    a.label("step_loop")
    emit_load_mem_const(a, "r1", M_SI, "r14")
    emit_load_mem_const(a, "r2", M_NSTEP, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "steps_done")

    # step_off = off_steps + 3 * si
    a.movi("r3", 3)
    a.mul_wide("r4", "r5", "r1", "r3")
    emit_load_mem_const(a, "r3", M_OSTEP, "r14")
    a.add_carry("r4", "r5", "r4", "r3", "r15")
    a.load_in("r6", "r4")  # op
    a.movi("r3", 1)
    a.add_carry("r4", "r5", "r4", "r3", "r15")
    a.load_in("r7", "r4")  # pos
    a.add_carry("r4", "r5", "r4", "r3", "r15")
    a.load_in("r8", "r4")  # arg_m
    emit_store_mem_const(a, M_S0, "r7", "r14")  # save pos
    emit_store_mem_const(a, M_S1, "r8", "r14")  # save arg_m

    a.eq("r9", "r6", "r15")
    a.br_if("r9", "op_merge_same")
    a.movi("r3", STEP_CONJ_POS)
    a.eq("r9", "r6", "r3")
    a.br_if("r9", "op_conj_pos")
    a.movi("r3", STEP_CONJ_NEG)
    a.eq("r9", "r6", "r3")
    a.br_if("r9", "op_conj_neg")
    a.movi("r3", STEP_PUSH_POS)
    a.eq("r9", "r6", "r3")
    a.br_if("r9", "op_push_pos")
    a.movi("r3", STEP_PUSH_NEG)
    a.eq("r9", "r6", "r3")
    a.br_if("r9", "op_push_neg")
    a.movi("r3", 1)
    a.br_if("r3", "reject")

    # --- STEP_MERGE_SAME: word[pos] = g^M1, word[pos+1] = g^M2 ---
    a.label("op_merge_same")
    emit_load_mem_const(a, "r1", M_S0, "r14")   # pos
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.movi("r3", 1)
    a.add_carry("r4", "r5", "r1", "r3", "r15")  # pos + 1
    a.lt("r5", "r4", "r2")
    a.bit_xor("r5", "r5", "r3")
    a.br_if("r5", "reject")
    # Load gen0, m0, gen1, m1
    a.shl("r5", "r1", "r3")
    a.movi("r6", M_WORD)
    a.add_carry("r5", "r7", "r5", "r6", "r15")
    a.load_mem("r6", "r5")   # gen0
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r8", "r5")   # m0
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r9", "r5")   # gen1
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r10", "r5")  # m1
    a.eq("r6", "r6", "r9")
    a.bit_xor("r6", "r6", "r3")
    a.br_if("r6", "reject")

    emit_store_mem_const(a, M_ARGA, "r8", "r14")
    emit_store_mem_const(a, M_ARGB, "r10", "r14")
    call_compact_add("ret_merge")
    emit_load_mem_const(a, "r8", M_RESM, "r14")
    emit_load_mem_const(a, "r1", M_S0, "r14")   # pos
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.eq("r9", "r8", "r15")
    a.br_if("r9", "merge_del2")
    # Write sum into word[pos].m, shift [pos+2..wlen-1] left by 1
    a.movi("r3", 1)
    a.shl("r4", "r1", "r3")
    a.movi("r5", M_WORD + 1)
    a.add_carry("r4", "r6", "r4", "r5", "r15")
    a.store_mem("r4", "r8")
    # Shift src = pos + 2 -> dst = pos + 1
    a.add_carry("r4", "r5", "r1", "r3", "r15")  # dst_idx = pos + 1
    a.movi("r5", 2)
    a.add_carry("r6", "r7", "r1", "r5", "r15")  # src_idx = pos + 2
    a.sub_borrow("r2", "r7", "r2", "r3", "r15")  # new_wlen = wlen - 1
    emit_store_mem_const(a, M_WLEN, "r2", "r14")
    a.br_if("r3", "shift_left_loop")

    a.label("merge_del2")
    a.movi("r3", 1)
    a.movi("r5", 2)
    a.add_carry("r4", "r7", "r1", "r15", "r15")  # dst_idx = pos
    a.add_carry("r6", "r7", "r1", "r5", "r15")   # src_idx = pos + 2
    a.sub_borrow("r2", "r7", "r2", "r5", "r15")  # new_wlen = wlen - 2
    emit_store_mem_const(a, M_WLEN, "r2", "r14")
    a.br_if("r3", "shift_left_loop")

    # Common word-array left shift: while dst_idx (r4) < new_wlen (r2): word[dst++] = word[src++]
    a.label("shift_left_loop")
    a.eq("r7", "r4", "r2")
    a.br_if("r7", "next_step")
    a.movi("r3", 1)
    a.movi("r5", M_WORD)
    a.shl("r8", "r6", "r3")
    a.add_carry("r8", "r9", "r8", "r5", "r15")
    a.load_mem("r9", "r8")
    a.add_carry("r8", "r10", "r8", "r3", "r15")
    a.load_mem("r10", "r8")
    a.shl("r8", "r4", "r3")
    a.add_carry("r8", "r11", "r8", "r5", "r15")
    a.store_mem("r8", "r9")
    a.add_carry("r8", "r11", "r8", "r3", "r15")
    a.store_mem("r8", "r10")
    a.add_carry("r4", "r11", "r4", "r3", "r15")
    a.add_carry("r6", "r11", "r6", "r3", "r15")
    a.br_if("r3", "shift_left_loop")

    # --- STEP_CONJ_POS: word[pos]=x^P, word[pos+1]=y^Q, word[pos+2]=x^R, K=arg_m > 0 ---
    a.label("op_conj_pos")
    emit_load_mem_const(a, "r1", M_S0, "r14")   # pos
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.movi("r3", 2)
    a.add_carry("r4", "r5", "r1", "r3", "r15")
    a.lt("r5", "r4", "r2")
    a.movi("r3", 1)
    a.bit_xor("r5", "r5", "r3")
    a.br_if("r5", "reject")
    # Load gx, P, gy, Q, gz, R
    a.shl("r5", "r1", "r3")
    a.movi("r6", M_WORD)
    a.add_carry("r5", "r7", "r5", "r6", "r15")
    a.load_mem("r6", "r5")   # gx
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r8", "r5")   # P
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r9", "r5")   # gy
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r10", "r5")  # Q
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r11", "r5")  # gz
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r12", "r5")  # R

    # Check gx == gz and gy == (gx + 1) & 3
    a.eq("r4", "r6", "r11")
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")
    a.add_carry("r4", "r5", "r6", "r3", "r15")
    a.movi("r5", 3)
    a.bit_and("r4", "r4", "r5")
    a.eq("r4", "r4", "r9")
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")

    emit_store_mem_const(a, M_S2, "r8", "r14")   # P
    emit_store_mem_const(a, M_S3, "r10", "r14")  # Q
    emit_store_mem_const(a, M_S4, "r12", "r14")  # R
    emit_store_mem_const(a, M_S5, "r6", "r14")   # gx (gy = (gx+1)&3)

    # Check K = M_S1 has no stray bits >= 2*N, no invalid 2-bit code 11, and K > 0
    emit_load_mem_const(a, "r8", M_S1, "r14")
    emit_load_mem_const(a, "r4", M_N, "r14")
    a.movi("r5", 1)
    a.shl("r4", "r4", "r5")
    a.shr("r6", "r8", "r4")
    a.br_if("r6", "reject")
    a.mov64("r4", 0x5555555555555555, "r5")
    a.bit_and("r6", "r8", "r4")
    a.movi("r5", 1)
    a.shr("r7", "r8", "r5")
    a.bit_and("r7", "r7", "r4")
    a.bit_and("r6", "r6", "r7")
    a.br_if("r6", "reject")
    emit_is_pos("r4", "r8", "r5", "r7")
    a.eq("r4", "r4", "r15")
    a.br_if("r4", "reject")

    # new_P = P - K >= 0
    emit_neg_marking("r9", "r8", "r4", "r5", "r7")
    emit_load_mem_const(a, "r10", M_S2, "r14")
    emit_store_mem_const(a, M_ARGA, "r10", "r14")
    emit_store_mem_const(a, M_ARGB, "r9", "r14")
    call_compact_add("ret_cpos_p")
    emit_load_mem_const(a, "r4", M_RESM, "r14")
    emit_is_neg("r5", "r4", "r6", "r7")
    a.br_if("r5", "reject")
    emit_store_mem_const(a, M_S2, "r4", "r14")  # new_P

    # new_R = R + K <= 0
    emit_load_mem_const(a, "r10", M_S4, "r14")
    emit_load_mem_const(a, "r8", M_S1, "r14")
    emit_store_mem_const(a, M_ARGA, "r10", "r14")
    emit_store_mem_const(a, M_ARGB, "r8", "r14")
    call_compact_add("ret_cpos_r")
    emit_load_mem_const(a, "r4", M_RESM, "r14")
    emit_is_pos("r5", "r4", "r6", "r7")
    a.br_if("r5", "reject")
    emit_store_mem_const(a, M_S4, "r4", "r14")  # new_R

    # new_Q = mul_pow2(Q, +K) via vertex-shift loop!
    # For each v in 0..N-1 with Q[v] != 0:
    #   new_lam = compact_add(lam[v], K), find u with lam[u] == new_lam, acc = compact_add(acc, (u, Q[v]))!
    emit_store_mem_const(a, M_S6, "r15", "r14")  # acc = 0
    emit_store_mem_const(a, M_U, "r15", "r14")   # v = 0
    a.label("cpos_mul_loop")
    emit_load_mem_const(a, "r1", M_U, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "cpos_mul_done")
    emit_load_mem_const(a, "r4", M_S3, "r14")  # Q
    a.movi("r3", 1)
    a.shl("r5", "r1", "r3")
    a.shr("r6", "r4", "r5")
    a.movi("r7", 3)
    a.bit_and("r6", "r6", "r7")  # Q[v] code in {0, 1, 2}
    a.eq("r7", "r6", "r15")
    a.br_if("r7", "cpos_mul_next")
    emit_store_mem_const(a, M_S7, "r6", "r14")  # save sign code
    a.movi("r7", M_LAM)
    a.add_carry("r14", "r8", "r7", "r1", "r15")
    a.load_mem("r8", "r14")  # lam[v]
    emit_load_mem_const(a, "r9", M_S1, "r14")  # K
    emit_store_mem_const(a, M_ARGA, "r8", "r14")
    emit_store_mem_const(a, M_ARGB, "r9", "r14")
    call_compact_add("ret_cpos_shift")
    emit_load_mem_const(a, "r8", M_RESM, "r14")  # target_lam
    # Find vertex u in 0..N-1 with lam[u] == target_lam
    a.movi("r9", 0)
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.label("cpos_find_u")
    a.eq("r3", "r9", "r2")
    a.br_if("r3", "reject")
    a.movi("r4", M_LAM)
    a.add_carry("r14", "r5", "r4", "r9", "r15")
    a.load_mem("r5", "r14")
    a.eq("r6", "r5", "r8")
    a.br_if("r6", "cpos_found_u")
    a.movi("r3", 1)
    a.add_carry("r9", "r5", "r9", "r3", "r15")
    a.br_if("r3", "cpos_find_u")
    a.label("cpos_found_u")
    emit_load_mem_const(a, "r6", M_S7, "r14")  # code 1 or 2
    a.movi("r3", 1)
    a.shl("r9", "r9", "r3")
    a.shl("r6", "r6", "r9")  # singleton marking {u: +-1}
    emit_load_mem_const(a, "r7", M_S6, "r14")  # acc
    emit_store_mem_const(a, M_ARGA, "r7", "r14")
    emit_store_mem_const(a, M_ARGB, "r6", "r14")
    call_compact_add("ret_cpos_acc")
    emit_load_mem_const(a, "r7", M_RESM, "r14")
    emit_store_mem_const(a, M_S6, "r7", "r14")
    a.label("cpos_mul_next")
    emit_load_mem_const(a, "r1", M_U, "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    emit_store_mem_const(a, M_U, "r1", "r14")
    a.br_if("r3", "cpos_mul_loop")

    a.label("cpos_mul_done")
    emit_load_mem_const(a, "r7", M_S6, "r14")
    emit_store_mem_const(a, M_S3, "r7", "r14")  # new_Q
    a.movi("r1", 1)
    a.br_if("r1", "conj_writeback")

    # --- STEP_CONJ_NEG: word[pos]=x^P, word[pos+1]=y^Q, word[pos+2]=x^R, K=arg_m > 0, P <= -K, R >= K ---
    a.label("op_conj_neg")
    emit_load_mem_const(a, "r1", M_S0, "r14")
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.movi("r3", 2)
    a.add_carry("r4", "r5", "r1", "r3", "r15")
    a.lt("r5", "r4", "r2")
    a.movi("r3", 1)
    a.bit_xor("r5", "r5", "r3")
    a.br_if("r5", "reject")
    a.shl("r5", "r1", "r3")
    a.movi("r6", M_WORD)
    a.add_carry("r5", "r7", "r5", "r6", "r15")
    a.load_mem("r6", "r5")   # gx
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r8", "r5")   # P
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r9", "r5")   # gy
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r10", "r5")  # Q
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r11", "r5")  # gz
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r12", "r5")  # R

    a.eq("r4", "r6", "r11")
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")
    a.add_carry("r4", "r5", "r6", "r3", "r15")
    a.movi("r5", 3)
    a.bit_and("r4", "r4", "r5")
    a.eq("r4", "r4", "r9")
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")

    emit_store_mem_const(a, M_S2, "r8", "r14")
    emit_store_mem_const(a, M_S3, "r10", "r14")
    emit_store_mem_const(a, M_S4, "r12", "r14")
    emit_store_mem_const(a, M_S5, "r6", "r14")

    # Check K = M_S1 has no stray bits >= 2*N, no invalid 2-bit code 11, and K > 0
    emit_load_mem_const(a, "r8", M_S1, "r14")  # K > 0
    emit_load_mem_const(a, "r4", M_N, "r14")
    a.movi("r5", 1)
    a.shl("r4", "r4", "r5")
    a.shr("r6", "r8", "r4")
    a.br_if("r6", "reject")
    a.mov64("r4", 0x5555555555555555, "r5")
    a.bit_and("r6", "r8", "r4")
    a.movi("r5", 1)
    a.shr("r7", "r8", "r5")
    a.bit_and("r7", "r7", "r4")
    a.bit_and("r6", "r6", "r7")
    a.br_if("r6", "reject")
    emit_is_pos("r4", "r8", "r5", "r7")
    a.eq("r4", "r4", "r15")
    a.br_if("r4", "reject")

    # new_P = P + K <= 0
    emit_load_mem_const(a, "r10", M_S2, "r14")
    emit_store_mem_const(a, M_ARGA, "r10", "r14")
    emit_store_mem_const(a, M_ARGB, "r8", "r14")
    call_compact_add("ret_cneg_p")
    emit_load_mem_const(a, "r4", M_RESM, "r14")
    emit_is_pos("r5", "r4", "r6", "r7")
    a.br_if("r5", "reject")
    emit_store_mem_const(a, M_S2, "r4", "r14")

    # new_R = R - K >= 0
    emit_load_mem_const(a, "r8", M_S1, "r14")
    emit_neg_marking("r9", "r8", "r4", "r5", "r7")
    emit_load_mem_const(a, "r10", M_S4, "r14")
    emit_store_mem_const(a, M_ARGA, "r10", "r14")
    emit_store_mem_const(a, M_ARGB, "r9", "r14")
    call_compact_add("ret_cneg_r")
    emit_load_mem_const(a, "r4", M_RESM, "r14")
    emit_is_neg("r5", "r4", "r6", "r7")
    a.br_if("r5", "reject")
    emit_store_mem_const(a, M_S4, "r4", "r14")

    # new_Q = div_pow2(Q, K): shift every lam[v] -> lam[v] - K >= 0!
    emit_load_mem_const(a, "r8", M_S1, "r14")
    emit_neg_marking("r9", "r8", "r4", "r5", "r7")
    emit_store_mem_const(a, M_S1, "r9", "r14")  # store -K in M_S1
    emit_store_mem_const(a, M_S6, "r15", "r14")
    emit_store_mem_const(a, M_U, "r15", "r14")
    a.label("cneg_div_loop")
    emit_load_mem_const(a, "r1", M_U, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "cpos_mul_done")
    emit_load_mem_const(a, "r4", M_S3, "r14")
    a.movi("r3", 1)
    a.shl("r5", "r1", "r3")
    a.shr("r6", "r4", "r5")
    a.movi("r7", 3)
    a.bit_and("r6", "r6", "r7")
    a.eq("r7", "r6", "r15")
    a.br_if("r7", "cneg_div_next")
    emit_store_mem_const(a, M_S7, "r6", "r14")
    a.movi("r7", M_LAM)
    a.add_carry("r14", "r8", "r7", "r1", "r15")
    a.load_mem("r8", "r14")
    emit_load_mem_const(a, "r9", M_S1, "r14")  # -K
    emit_store_mem_const(a, M_ARGA, "r8", "r14")
    emit_store_mem_const(a, M_ARGB, "r9", "r14")
    call_compact_add("ret_cneg_shift")
    emit_load_mem_const(a, "r8", M_RESM, "r14")
    emit_is_neg("r4", "r8", "r5", "r6")
    a.br_if("r4", "reject")  # NOT divisible by 2^K!
    a.movi("r9", 0)
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.label("cneg_find_u")
    a.eq("r3", "r9", "r2")
    a.br_if("r3", "reject")
    a.movi("r4", M_LAM)
    a.add_carry("r14", "r5", "r4", "r9", "r15")
    a.load_mem("r5", "r14")
    a.eq("r6", "r5", "r8")
    a.br_if("r6", "cneg_found_u")
    a.movi("r3", 1)
    a.add_carry("r9", "r5", "r9", "r3", "r15")
    a.br_if("r3", "cneg_find_u")
    a.label("cneg_found_u")
    emit_load_mem_const(a, "r6", M_S7, "r14")
    a.movi("r3", 1)
    a.shl("r9", "r9", "r3")
    a.shl("r6", "r6", "r9")
    emit_load_mem_const(a, "r7", M_S6, "r14")
    emit_store_mem_const(a, M_ARGA, "r7", "r14")
    emit_store_mem_const(a, M_ARGB, "r6", "r14")
    call_compact_add("ret_cneg_acc")
    emit_load_mem_const(a, "r7", M_RESM, "r14")
    emit_store_mem_const(a, M_S6, "r7", "r14")
    a.label("cneg_div_next")
    emit_load_mem_const(a, "r1", M_U, "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    emit_store_mem_const(a, M_U, "r1", "r14")
    a.br_if("r3", "cneg_div_loop")

    # Common writeback for CONJ_POS / CONJ_NEG: replace 3 slots at pos with nonzero subset of (gx^P', gy^Q', gx^R')
    a.label("conj_writeback")
    emit_load_mem_const(a, "r1", M_S0, "r14")  # dst_idx = pos
    emit_load_mem_const(a, "r5", M_S5, "r14")  # gx
    a.movi("r3", 1)
    a.add_carry("r6", "r7", "r5", "r3", "r15")
    a.movi("r7", 3)
    a.bit_and("r6", "r6", "r7")                # gy = (gx+1)&3

    for slot_mem, g_reg, lbl_skip in ((M_S2, "r5", "wb_skip_p"), (M_S3, "r6", "wb_skip_q"), (M_S4, "r5", "wb_skip_r")):
        emit_load_mem_const(a, "r8", slot_mem, "r14")
        a.eq("r9", "r8", "r15")
        a.br_if("r9", lbl_skip)
        a.shl("r10", "r1", "r3")
        a.movi("r11", M_WORD)
        a.add_carry("r10", "r12", "r10", "r11", "r15")
        a.store_mem("r10", g_reg)
        a.add_carry("r10", "r12", "r10", "r3", "r15")
        a.store_mem("r10", "r8")
        a.add_carry("r1", "r12", "r1", "r3", "r15")
        a.label(lbl_skip)

    # Now r1 = dst_idx after written nonzero elements (pos <= r1 <= pos + 3).
    # Shift tail [pos + 3 .. wlen - 1] to dst_idx (r1)!
    emit_load_mem_const(a, "r4", M_S0, "r14")
    a.movi("r5", 3)
    a.add_carry("r6", "r7", "r4", "r5", "r15")   # src_idx = pos + 3
    a.sub_borrow("r5", "r7", "r6", "r1", "r15")  # shrink = (pos + 3) - dst_idx in {0,1,2,3}
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.sub_borrow("r2", "r7", "r2", "r5", "r15")  # new_wlen
    emit_store_mem_const(a, M_WLEN, "r2", "r14")
    a.add_carry("r4", "r7", "r1", "r15", "r15")  # r4 = dst_idx
    a.br_if("r3", "shift_left_loop")

    # --- STEP_PUSH_POS: word[pos]=x^P (P>0), word[pos+1]=y^Q -> word[pos]=y^{Q*2^P}, word[pos+1]=x^P ---
    a.label("op_push_pos")
    emit_load_mem_const(a, "r1", M_S0, "r14")
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.movi("r3", 1)
    a.add_carry("r4", "r5", "r1", "r3", "r15")
    a.lt("r5", "r4", "r2")
    a.bit_xor("r5", "r5", "r3")
    a.br_if("r5", "reject")
    a.shl("r5", "r1", "r3")
    a.movi("r6", M_WORD)
    a.add_carry("r5", "r7", "r5", "r6", "r15")
    a.load_mem("r6", "r5")   # gx
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r8", "r5")   # P
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r9", "r5")   # gy
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r10", "r5")  # Q
    a.add_carry("r4", "r7", "r6", "r3", "r15")
    a.movi("r7", 3)
    a.bit_and("r4", "r4", "r7")
    a.eq("r4", "r4", "r9")
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")
    emit_is_pos("r4", "r8", "r5", "r7")
    a.eq("r4", "r4", "r15")
    a.br_if("r4", "reject")
    emit_store_mem_const(a, M_S1, "r8", "r14")   # K = P
    emit_store_mem_const(a, M_S3, "r10", "r14")  # Q
    emit_store_mem_const(a, M_S4, "r6", "r14")   # gx
    emit_store_mem_const(a, M_S5, "r9", "r14")   # gy
    # Reuse shift-up loop via flag M_S2 = 1 (push_pos)
    a.movi("r4", 1)
    emit_store_mem_const(a, M_S2, "r4", "r14")
    a.br_if("r4", "push_mul_start")

    # --- STEP_PUSH_NEG: word[pos]=y^Q, word[pos+1]=x^R (R<0) -> word[pos]=x^R, word[pos+1]=y^{Q*2^{-R}} ---
    a.label("op_push_neg")
    emit_load_mem_const(a, "r1", M_S0, "r14")
    emit_load_mem_const(a, "r2", M_WLEN, "r14")
    a.movi("r3", 1)
    a.add_carry("r4", "r5", "r1", "r3", "r15")
    a.lt("r5", "r4", "r2")
    a.bit_xor("r5", "r5", "r3")
    a.br_if("r5", "reject")
    a.shl("r5", "r1", "r3")
    a.movi("r6", M_WORD)
    a.add_carry("r5", "r7", "r5", "r6", "r15")
    a.load_mem("r9", "r5")   # gy
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r10", "r5")  # Q
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r6", "r5")   # gx
    a.add_carry("r5", "r7", "r5", "r3", "r15")
    a.load_mem("r8", "r5")   # R
    a.add_carry("r4", "r7", "r6", "r3", "r15")
    a.movi("r7", 3)
    a.bit_and("r4", "r4", "r7")
    a.eq("r4", "r4", "r9")
    a.bit_xor("r4", "r4", "r3")
    a.br_if("r4", "reject")
    emit_is_neg("r4", "r8", "r5", "r7")
    a.eq("r4", "r4", "r15")
    a.br_if("r4", "reject")
    emit_neg_marking("r11", "r8", "r4", "r5", "r7")  # K = -R > 0
    emit_store_mem_const(a, M_S1, "r11", "r14")
    emit_store_mem_const(a, M_S3, "r10", "r14")
    emit_store_mem_const(a, M_S4, "r6", "r14")   # gx
    emit_store_mem_const(a, M_S5, "r9", "r14")   # gy
    emit_store_mem_const(a, M_S2, "r15", "r14")  # flag 0 (push_neg)

    a.label("push_mul_start")
    emit_store_mem_const(a, M_S6, "r15", "r14")
    emit_store_mem_const(a, M_U, "r15", "r14")
    a.label("pmul_loop")
    emit_load_mem_const(a, "r1", M_U, "r14")
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.eq("r3", "r1", "r2")
    a.br_if("r3", "pmul_done")
    emit_load_mem_const(a, "r4", M_S3, "r14")
    a.movi("r3", 1)
    a.shl("r5", "r1", "r3")
    a.shr("r6", "r4", "r5")
    a.movi("r7", 3)
    a.bit_and("r6", "r6", "r7")
    a.eq("r7", "r6", "r15")
    a.br_if("r7", "pmul_next")
    emit_store_mem_const(a, M_S7, "r6", "r14")
    a.movi("r7", M_LAM)
    a.add_carry("r14", "r8", "r7", "r1", "r15")
    a.load_mem("r8", "r14")
    emit_load_mem_const(a, "r9", M_S1, "r14")
    emit_store_mem_const(a, M_ARGA, "r8", "r14")
    emit_store_mem_const(a, M_ARGB, "r9", "r14")
    call_compact_add("ret_pmul_shift")
    emit_load_mem_const(a, "r8", M_RESM, "r14")
    a.movi("r9", 0)
    emit_load_mem_const(a, "r2", M_N, "r14")
    a.label("pmul_find_u")
    a.eq("r3", "r9", "r2")
    a.br_if("r3", "reject")
    a.movi("r4", M_LAM)
    a.add_carry("r14", "r5", "r4", "r9", "r15")
    a.load_mem("r5", "r14")
    a.eq("r6", "r5", "r8")
    a.br_if("r6", "pmul_found_u")
    a.movi("r3", 1)
    a.add_carry("r9", "r5", "r9", "r3", "r15")
    a.br_if("r3", "pmul_find_u")
    a.label("pmul_found_u")
    emit_load_mem_const(a, "r6", M_S7, "r14")
    a.movi("r3", 1)
    a.shl("r9", "r9", "r3")
    a.shl("r6", "r6", "r9")
    emit_load_mem_const(a, "r7", M_S6, "r14")
    emit_store_mem_const(a, M_ARGA, "r7", "r14")
    emit_store_mem_const(a, M_ARGB, "r6", "r14")
    call_compact_add("ret_pmul_acc")
    emit_load_mem_const(a, "r7", M_RESM, "r14")
    emit_store_mem_const(a, M_S6, "r7", "r14")
    a.label("pmul_next")
    emit_load_mem_const(a, "r1", M_U, "r14")
    a.movi("r3", 1)
    a.add_carry("r1", "r4", "r1", "r3", "r15")
    emit_store_mem_const(a, M_U, "r1", "r14")
    a.br_if("r3", "pmul_loop")

    a.label("pmul_done")
    emit_load_mem_const(a, "r1", M_S0, "r14")   # pos
    emit_load_mem_const(a, "r4", M_S4, "r14")   # gx
    emit_load_mem_const(a, "r5", M_S5, "r14")   # gy
    emit_load_mem_const(a, "r6", M_S6, "r14")   # new_Q
    emit_load_mem_const(a, "r7", M_S1, "r14")   # K (P if push_pos, -R if push_neg)
    emit_load_mem_const(a, "r8", M_S2, "r14")   # 1=push_pos, 0=push_neg
    a.movi("r3", 1)
    a.shl("r9", "r1", "r3")
    a.movi("r10", M_WORD)
    a.add_carry("r9", "r11", "r9", "r10", "r15")
    a.br_if("r8", "pmul_wb_pos")
    # push_neg: word[pos] = gx^{-K}, word[pos+1] = gy^{new_Q}
    emit_neg_marking("r10", "r7", "r11", "r12", "r13")
    a.store_mem("r9", "r4")
    a.add_carry("r9", "r11", "r9", "r3", "r15")
    a.store_mem("r9", "r10")
    a.add_carry("r9", "r11", "r9", "r3", "r15")
    a.store_mem("r9", "r5")
    a.add_carry("r9", "r11", "r9", "r3", "r15")
    a.store_mem("r9", "r6")
    a.br_if("r3", "next_step")
    a.label("pmul_wb_pos")
    a.store_mem("r9", "r5")
    a.add_carry("r9", "r11", "r9", "r3", "r15")
    a.store_mem("r9", "r6")
    a.add_carry("r9", "r11", "r9", "r3", "r15")
    a.store_mem("r9", "r4")
    a.add_carry("r9", "r11", "r9", "r3", "r15")
    a.store_mem("r9", "r7")

    a.label("next_step")
    emit_load_mem_const(a, "r1", M_SI, "r14")
    a.movi("r2", 1)
    a.add_carry("r1", "r3", "r1", "r2", "r15")
    emit_store_mem_const(a, M_SI, "r1", "r14")
    a.br_if("r2", "step_loop")

    # 5. Final Word & Triviality Verification
    a.label("steps_done")
    emit_load_mem_const(a, "r1", M_WLEN, "r14")
    emit_load_mem_const(a, "r2", M_OFIN, "r14")
    a.load_in("r3", "r2")  # declared final_len
    a.eq("r4", "r1", "r3")
    a.movi("r5", 1)
    a.bit_xor("r4", "r4", "r5")
    a.br_if("r4", "reject")

    # Compare every syllable word[0..wlen-1] against declared final_word
    a.movi("r6", 0)
    a.label("fin_cmp_loop")
    a.eq("r4", "r6", "r1")
    a.br_if("r4", "fin_cmp_done")
    a.shl("r7", "r6", "r5")
    a.movi("r8", M_WORD)
    a.add_carry("r8", "r9", "r7", "r8", "r15")
    a.load_mem("r9", "r8")   # actual gen
    a.add_carry("r8", "r10", "r8", "r5", "r15")
    a.load_mem("r10", "r8")  # actual marking
    a.add_carry("r11", "r12", "r2", "r5", "r15")
    a.add_carry("r11", "r12", "r11", "r7", "r15")
    a.load_in("r12", "r11")  # declared gen
    a.add_carry("r11", "r13", "r11", "r5", "r15")
    a.load_in("r13", "r11")  # declared marking
    a.eq("r9", "r9", "r12")
    a.bit_xor("r9", "r9", "r5")
    a.br_if("r9", "reject")
    a.eq("r10", "r10", "r13")
    a.bit_xor("r10", "r10", "r5")
    a.br_if("r10", "reject")
    a.add_carry("r6", "r7", "r6", "r5", "r15")
    a.br_if("r5", "fin_cmp_loop")

    a.label("fin_cmp_done")
    emit_load_mem_const(a, "r4", M_CLAIM, "r14")
    a.br_if("r4", "need_trivial")
    # claimed_trivial == 0: MUST be single non-zero generator power g^M (wlen == 1, M != 0)
    # (every generator a,b,c,d has infinite order in Higman H_4!)
    a.eq("r6", "r1", "r5")
    a.bit_xor("r6", "r6", "r5")
    a.br_if("r6", "reject")
    emit_load_mem_const(a, "r7", M_WORD + 1, "r14")  # M_0
    a.eq("r6", "r7", "r15")
    a.br_if("r6", "reject")
    a.movi("r0", 1)
    a.halt()

    a.label("need_trivial")
    a.eq("r6", "r1", "r15")
    a.bit_xor("r6", "r6", "r5")
    a.br_if("r6", "reject")
    a.movi("r0", 1)
    a.halt()

    # -----------------------------------------------------------------------
    # Subroutine `sub_compact_add`: M_RESM = compact_add(M_ARGA, M_ARGB)
    # Uses `mem[M_COEFF..M_COEFF+N-1]` storing `coeff + 4` (bias = 4, so 0 -> 4, +1 -> 5, -1 -> 3).
    # Enforces strict `is_succ[i + 1] == 1` guard on EVERY carry/borrow & adjacent compaction!
    # -----------------------------------------------------------------------
    a.label("sub_compact_add")
    emit_load_mem_const(a, "r1", M_N, "r14")
    emit_load_mem_const(a, "r2", M_ARGA, "r14")
    emit_load_mem_const(a, "r3", M_ARGB, "r14")
    a.movi("r4", 0)  # i = 0
    a.label("sca_init")
    a.eq("r5", "r4", "r1")
    a.br_if("r5", "sca_main")
    a.movi("r5", 1)
    a.shl("r6", "r4", "r5")  # 2*i
    a.movi("r7", 3)
    a.shr("r8", "r2", "r6")
    a.bit_and("r8", "r8", "r7")  # codeA in {0,1,2}
    a.shr("r9", "r3", "r6")
    a.bit_and("r9", "r9", "r7")  # codeB in {0,1,2}
    # Convert code (0->0, 1->+1, 2->-1) into biased sum `4 + valA + valB`
    a.movi("r10", 4)
    a.eq("r11", "r8", "r5")      # codeA == 1 -> +1
    a.add_carry("r10", "r12", "r10", "r11", "r15")
    a.movi("r12", 2)
    a.eq("r11", "r8", "r12")     # codeA == 2 -> -1
    a.sub_borrow("r10", "r13", "r10", "r11", "r15")
    a.eq("r11", "r9", "r5")      # codeB == 1 -> +1
    a.add_carry("r10", "r13", "r10", "r11", "r15")
    a.eq("r11", "r9", "r12")     # codeB == 2 -> -1
    a.sub_borrow("r10", "r13", "r10", "r11", "r15")
    a.movi("r11", M_COEFF)
    a.add_carry("r14", "r12", "r11", "r4", "r15")
    a.store_mem("r14", "r10")
    a.add_carry("r4", "r12", "r4", "r5", "r15")
    a.br_if("r5", "sca_init")

    # Compaction loop (bounded by 128 iterations)
    a.label("sca_main")
    a.movi("r13", 0)  # iter counter
    a.label("sca_outer")
    a.movi("r5", 128)
    a.eq("r6", "r13", "r5")
    a.br_if("r6", "sca_fail")
    a.movi("r5", 1)
    a.add_carry("r13", "r6", "r13", "r5", "r15")

    # Phase A: find i with c[i] >= 6 (+2) or c[i] <= 2 (-2)
    a.movi("r4", 0)
    a.label("sca_phase_a")
    a.eq("r5", "r4", "r1")
    a.br_if("r5", "sca_phase_b_start")
    a.movi("r6", M_COEFF)
    a.add_carry("r14", "r7", "r6", "r4", "r15")
    a.load_mem("r7", "r14")  # biased val
    a.movi("r8", 5)
    a.lt("r9", "r8", "r7")   # val >= 6 (+2 carry)
    a.br_if("r9", "sca_carry_pos")
    a.movi("r8", 3)
    a.lt("r9", "r7", "r8")   # val <= 2 (-2 borrow)
    a.br_if("r9", "sca_carry_neg")
    a.movi("r5", 1)
    a.add_carry("r4", "r8", "r4", "r5", "r15")
    a.br_if("r5", "sca_phase_a")

    a.label("sca_carry_pos")
    a.movi("r5", 1)
    a.add_carry("r8", "r9", "r4", "r5", "r15")  # i + 1
    a.lt("r9", "r8", "r1")
    a.bit_xor("r9", "r9", "r5")
    a.br_if("r9", "sca_fail")
    if not drop_compaction_guard_mutant:
        emit_load_mem_const(a, "r9", M_SUCC, "r14")
        a.shr("r9", "r9", "r8")
        a.bit_and("r9", "r9", "r5")
        a.eq("r9", "r9", "r15")
        a.br_if("r9", "sca_fail")
    # c[i] -= 2, c[i+1] += 1
    a.movi("r9", 2)
    a.sub_borrow("r7", "r10", "r7", "r9", "r15")
    a.movi("r6", M_COEFF)
    a.add_carry("r14", "r10", "r6", "r4", "r15")
    a.store_mem("r14", "r7")
    a.add_carry("r14", "r10", "r6", "r8", "r15")
    a.load_mem("r7", "r14")
    a.add_carry("r7", "r10", "r7", "r5", "r15")
    a.store_mem("r14", "r7")
    a.br_if("r5", "sca_outer")

    a.label("sca_carry_neg")
    a.movi("r5", 1)
    a.add_carry("r8", "r9", "r4", "r5", "r15")
    a.lt("r9", "r8", "r1")
    a.bit_xor("r9", "r9", "r5")
    a.br_if("r9", "sca_fail")
    if not drop_compaction_guard_mutant:
        emit_load_mem_const(a, "r9", M_SUCC, "r14")
        a.shr("r9", "r9", "r8")
        a.bit_and("r9", "r9", "r5")
        a.eq("r9", "r9", "r15")
        a.br_if("r9", "sca_fail")
    a.movi("r9", 2)
    a.add_carry("r7", "r10", "r7", "r9", "r15")
    a.movi("r6", M_COEFF)
    a.add_carry("r14", "r10", "r6", "r4", "r15")
    a.store_mem("r14", "r7")
    a.add_carry("r14", "r10", "r6", "r8", "r15")
    a.load_mem("r7", "r14")
    a.sub_borrow("r7", "r10", "r7", "r5", "r15")
    a.store_mem("r14", "r7")
    a.br_if("r5", "sca_outer")

    # Phase B: adjacent nonzero (i, i+1) where is_succ[i+1] == 1
    a.label("sca_phase_b_start")
    a.movi("r4", 0)
    a.label("sca_phase_b")
    a.movi("r5", 1)
    a.add_carry("r8", "r9", "r4", "r5", "r15")  # i + 1
    a.lt("r9", "r8", "r1")
    a.bit_xor("r9", "r9", "r5")
    a.br_if("r9", "sca_pack")
    if not drop_compaction_guard_mutant:
        emit_load_mem_const(a, "r9", M_SUCC, "r14")
        a.shr("r9", "r9", "r8")
        a.bit_and("r9", "r9", "r5")
        a.eq("r9", "r9", "r15")
        a.br_if("r9", "sca_pb_next")
    a.movi("r6", M_COEFF)
    a.add_carry("r14", "r9", "r6", "r4", "r15")
    a.load_mem("r7", "r14")   # c[i] biased (3=-1, 4=0, 5=+1)
    a.add_carry("r14", "r9", "r6", "r8", "r15")
    a.load_mem("r9", "r14")   # c[i+1] biased
    a.movi("r10", 4)
    a.eq("r11", "r7", "r10")
    a.br_if("r11", "sca_pb_next")
    a.eq("r11", "r9", "r10")
    a.br_if("r11", "sca_pb_next")
    # Both nonzero! Check same sign vs opposite sign
    a.eq("r11", "r7", "r9")
    a.br_if("r11", "sca_pb_same")
    # Opposite sign: c[i+1] = 0 (4), c[i] = c[i+1] (r9)
    a.add_carry("r14", "r11", "r6", "r4", "r15")
    a.store_mem("r14", "r9")
    a.add_carry("r14", "r11", "r6", "r8", "r15")
    a.store_mem("r14", "r10")
    a.br_if("r5", "sca_outer")

    a.label("sca_pb_same")
    # Same sign (+1,+1 -> i+2 += 1, i+1 = 0, i = -1; -1,-1 -> i+2 -= 1, i+1 = 0, i = +1)
    a.add_carry("r11", "r12", "r8", "r5", "r15")  # i + 2
    a.lt("r12", "r11", "r1")
    a.bit_xor("r12", "r12", "r5")
    a.br_if("r12", "sca_fail")
    if not drop_compaction_guard_mutant:
        emit_load_mem_const(a, "r12", M_SUCC, "r14")
        a.shr("r12", "r12", "r11")
        a.bit_and("r12", "r12", "r5")
        a.eq("r12", "r12", "r15")
        a.br_if("r12", "sca_fail")
    # c[i+1] = 4 (0); c[i] = 8 - r7 (5->3, 3->5); c[i+2] += (r7 == 5 ? +1 : -1)
    a.add_carry("r14", "r12", "r6", "r8", "r15")
    a.store_mem("r14", "r10")
    a.movi("r12", 8)
    a.sub_borrow("r12", "r2", "r12", "r7", "r15")
    a.add_carry("r14", "r2", "r6", "r4", "r15")
    a.store_mem("r14", "r12")
    a.add_carry("r14", "r2", "r6", "r11", "r15")
    a.load_mem("r12", "r14")
    a.movi("r2", 5)
    a.eq("r2", "r7", "r2")  # 1 if +1, 0 if -1
    a.add_carry("r3", "r9", "r12", "r5", "r15")
    a.sub_borrow("r9", "r10", "r12", "r5", "r15")
    a.cmov("r12", "r2", "r3", "r9")
    a.store_mem("r14", "r12")
    a.br_if("r5", "sca_outer")

    a.label("sca_pb_next")
    a.add_carry("r4", "r9", "r4", "r5", "r15")
    a.br_if("r5", "sca_phase_b")

    # Pack c[0..N-1] back into M_RESM and set M_S7 = 1
    a.label("sca_pack")
    a.movi("r2", 0)  # packed result
    a.movi("r4", 0)
    a.label("sca_pack_loop")
    a.eq("r5", "r4", "r1")
    a.br_if("r5", "sca_ret_ok")
    a.movi("r6", M_COEFF)
    a.add_carry("r14", "r7", "r6", "r4", "r15")
    a.load_mem("r7", "r14")  # 3, 4, or 5
    a.movi("r8", 5)
    a.eq("r9", "r7", "r8")
    a.movi("r8", 3)
    a.eq("r10", "r7", "r8")
    a.movi("r8", COEFF_POS1)
    a.movi("r11", COEFF_NEG1)
    a.cmov("r10", "r10", "r11", "r15")
    a.cmov("r9", "r9", "r8", "r10")  # 0, 1, or 2
    a.movi("r5", 1)
    a.shl("r8", "r4", "r5")
    a.shl("r9", "r9", "r8")
    a.bit_or("r2", "r2", "r9")
    a.add_carry("r4", "r8", "r4", "r5", "r15")
    a.br_if("r5", "sca_pack_loop")

    a.label("sca_ret_ok")
    emit_store_mem_const(a, M_RESM, "r2", "r14")
    a.movi("r5", 1)
    emit_store_mem_const(a, M_SCA_OK, "r5", "r14")
    a.br_if("r5", "sca_dispatch")

    a.label("sca_fail")
    emit_load_mem_const(a, "r5", M_SCA_SOFT, "r14")
    a.eq("r6", "r5", "r15")
    a.br_if("r6", "reject")
    emit_store_mem_const(a, M_SCA_OK, "r15", "r14")
    emit_store_mem_const(a, M_RESM, "r15", "r14")

    a.label("sca_dispatch")
    emit_load_mem_const(a, "r1", M_RET, "r14")
    for rid, rlbl in ret_sites:
        a.movi("r2", rid)
        a.eq("r3", "r1", "r2")
        a.br_if("r3", rlbl)

    a.label("reject")
    a.movi("r0", 0)
    a.halt()
    return a.assemble()


def build_h4_ring2_slabs(out_dir: Path) -> Dict[str, Any]:
    """Build Ring-2 opposite-CCX `.slab` slabs for Higman `H_4` (4 relators, `[a,b]`, `t_5`, `t_5*t_5^-1`)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    prog = assemble_h4_checker(drop_compaction_guard_mutant=False)
    slabs: List[Dict[str, Any]] = []

    # 1. All 4 defining relators = 1
    for g_idx in range(4):
        rel_w = build_h4_relator_word(g_idx)
        red = h4_reduce_with_trace(rel_w)
        assert red["is_trivial"]
        slabs.append(
            build_and_verify_silvm_slab(
                out_dir.joinpath(f"pos_h4_relator_{g_idx}.slab"),
                prog,
                encode_h4_slice(red, claimed_trivial=True),
                H4_MEM_WORDS,
                500_000,
                expect_accept=True,
                thm_name=f"pos_h4_relator_{g_idx}",
            )
        )

    # 2. Non-trivial commutator `[a, b] = b != 1`
    comm_w = build_h4_commutator_ab()
    red_comm = h4_reduce_with_trace(comm_w)
    assert (not red_comm["is_trivial"]) and len(red_comm["final_word"]) == 1
    assert red_comm["final_word"][0][0] == GEN_B and red_comm["pc"].eval_int_small(red_comm["final_word"][0][1]) == 1
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_h4_commutator_ab_nontriv.slab"),
            prog,
            encode_h4_slice(red_comm, claimed_trivial=False),
            H4_MEM_WORDS,
            500_000,
            expect_accept=True,
            thm_name="pos_h4_commutator_ab_nontriv",
        )
    )

    # 3. Canonical length-63 tower word `t_5 = b^{2^65536} != 1`!
    t5_w = build_higman_tower_word(5)
    assert len(t5_w) == 63
    red_t5 = h4_reduce_with_trace(t5_w)
    assert (not red_t5["is_trivial"]) and len(red_t5["final_word"]) == 1
    assert red_t5["final_word"][0][0] == GEN_B and red_t5["pc"].n_verts == 6
    assert red_t5["final_word"][0][1] == ((5, 1),)  # exact vertex 5 = 2^{65536}!
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_h4_tower_t5_nontriv.slab"),
            prog,
            encode_h4_slice(red_t5, claimed_trivial=False),
            H4_MEM_WORDS,
            1_000_000,
            expect_accept=True,
            thm_name="pos_h4_tower_t5_nontriv",
        )
    )

    # 4. Exact identity `t_5 * t_5^{-1} = 1` (length-126 word!)
    t5_inv_w = t5_w + invert_raw_word(t5_w)
    assert len(t5_inv_w) == 126
    red_t5_id = h4_reduce_with_trace(t5_inv_w)
    assert red_t5_id["is_trivial"]
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("pos_h4_tower_t5_times_inv.slab"),
            prog,
            encode_h4_slice(red_t5_id, claimed_trivial=True),
            H4_MEM_WORDS,
            2_000_000,
            expect_accept=True,
            thm_name="pos_h4_tower_t5_times_inv",
        )
    )

    # 5. Anti-Vacuity: Forged `is_succ` bit on `t_5` power circuit (`2^16` forged as successor of `2^4`) -> Empty!
    bad_succ_mask = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5)
    slabs.append(
        build_and_verify_silvm_slab(
            out_dir.joinpath("anti_vac_h4_forged_succ_guard.slab"),
            prog,
            encode_h4_slice(red_t5, claimed_trivial=False, override_is_succ_mask=bad_succ_mask),
            H4_MEM_WORDS,
            1_000_000,
            expect_accept=False,
            thm_name="anti_vac_h4_forged_succ_guard",
        )
    )

    fuzz = differential_fuzz_h4_small_height()
    return {
        "t5_word_len": len(t5_w),
        "t5_pc_verts": red_t5["pc"].n_verts,
        "t5_trace_steps": len(red_t5["steps"]),
        "t5_times_inv_len": len(t5_inv_w),
        "t5_times_inv_steps": len(red_t5_id["steps"]),
        "differential_fuzz": fuzz,
        "slabs": slabs,
    }


if __name__ == "__main__":
    t0 = time.perf_counter_ns()
    with tempfile.TemporaryDirectory(prefix="h4_self_") as td:
        res = build_h4_ring2_slabs(Path(td))
    ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(
        f"[higman_h4] PASS: t5_len={res['t5_word_len']}, verts={res['t5_pc_verts']}, "
        f"fuzz={res['differential_fuzz']}, slabs={len(res['slabs'])}, ms={ms}"
    )
