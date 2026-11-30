"""Fail-closed 5-Tier CI & Anti-Evasion Verification Pyramid (`verify_v3.py`).

Clean-Sheet Master Plan v3.3 (2LTT-Silicon x SILICON-GENESIS).
100% Zero-Float Cert-Plane Compliant (lints itself under Tier 1).

Tiers:
  Tier 0 (--self-test): 15 embedded poisoned tempdir canaries (MUST reject 15/15) + clean repo PASS.
  Tier 1 (--phase *):   Default-deny repo-wide AST/JSON/C/Rust/HIP/MD static scan, import DAG,
                        proposers/train write-jail, 100-col SLOC gate, archive-v1 bijection,
                        zero __pycache__, < 1,000,000 B/file, live canonical tree BLAKE3.
  Tier 2 (--phase 1c+): Hermetic scratch clean-build, x86 .o/.rlib & AMDGCN .hsaco all-kernel
                        ISA/YAML verification, receipt (src, flags, bin) binding, live opposite-CCX
                        CSPRNG --nonce R_N parity.
  Tier 3 (--phase 1c+): siv3 CLI inspect/cas-check, fault injection, WAL crash, Atlas rollback gate.
  Tier 4 (--phase 1a+): Phase-specific non-empty target assertions, pre-registered bench corpus &
                        seeds, chunk-invariance, semantic oracle & .mweights schema checks.
"""

from __future__ import annotations

import argparse
import ast
import ctypes
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, NamedTuple, Optional, Sequence, Set, Tuple

# ---------------------------------------------------------------------------
# Pure-Integer Official BLAKE3-256 (hash, keyed_hash, derive_key)
# ---------------------------------------------------------------------------

_B3_MASK32: int = 0xFFFFFFFF
_B3_IV: Tuple[int, ...] = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)
_B3_MSG_PERM: Tuple[int, ...] = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_CHUNK_START: int = 1 << 0
_B3_CHUNK_END: int = 1 << 1
_B3_PARENT: int = 1 << 2
_B3_ROOT: int = 1 << 3
_B3_KEYED_HASH: int = 1 << 4
_B3_DERIVE_KEY_CONTEXT: int = 1 << 5
_B3_DERIVE_KEY_MATERIAL: int = 1 << 6
_B3_BLOCK_LEN: int = 64
_B3_CHUNK_LEN: int = 1024


def _b3_rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _B3_MASK32)) & _B3_MASK32


def _b3_words_from_le(data: bytes) -> List[int]:
    return [int.from_bytes(data[i : i + 4], "little") for i in range(0, len(data), 4)]


def _b3_words_to_le(words: Sequence[int]) -> bytes:
    return b"".join((w & _B3_MASK32).to_bytes(4, "little") for w in words)


def _b3_g(state: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    state[a] = (state[a] + state[b] + mx) & _B3_MASK32
    state[d] = _b3_rotr32(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & _B3_MASK32
    state[b] = _b3_rotr32(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + my) & _B3_MASK32
    state[d] = _b3_rotr32(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & _B3_MASK32
    state[b] = _b3_rotr32(state[b] ^ state[c], 7)


def _b3_round(state: List[int], m: Sequence[int]) -> None:
    _b3_g(state, 0, 4, 8, 12, m[0], m[1])
    _b3_g(state, 1, 5, 9, 13, m[2], m[3])
    _b3_g(state, 2, 6, 10, 14, m[4], m[5])
    _b3_g(state, 3, 7, 11, 15, m[6], m[7])
    _b3_g(state, 0, 5, 10, 15, m[8], m[9])
    _b3_g(state, 1, 6, 11, 12, m[10], m[11])
    _b3_g(state, 2, 7, 8, 13, m[12], m[13])
    _b3_g(state, 3, 4, 9, 14, m[14], m[15])


def _b3_compress(
    cv: Sequence[int],
    block_words: Sequence[int],
    counter: int,
    block_len: int,
    flags: int,
) -> List[int]:
    state = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _B3_IV[0], _B3_IV[1], _B3_IV[2], _B3_IV[3],
        counter & _B3_MASK32,
        (counter >> 32) & _B3_MASK32,
        block_len & _B3_MASK32,
        flags & _B3_MASK32,
    ]
    m = list(block_words)
    for r in range(7):
        _b3_round(state, m)
        if r < 6:
            m = [m[p] for p in _B3_MSG_PERM]
    for i in range(8):
        state[i] ^= state[i + 8]
        state[i + 8] ^= cv[i]
    return state


class _B3Output(NamedTuple):
    input_cv: Tuple[int, ...]
    block_words: Tuple[int, ...]
    counter: int
    block_len: int
    flags: int

    def chaining_value(self) -> Tuple[int, ...]:
        return tuple(_b3_compress(self.input_cv, self.block_words, self.counter, self.block_len, self.flags)[:8])

    def root_bytes_32(self) -> bytes:
        words = _b3_compress(
            self.input_cv, self.block_words, 0, self.block_len, self.flags | _B3_ROOT
        )[:8]
        return _b3_words_to_le(words)


def _b3_chunk_output(
    key_words: Tuple[int, ...],
    chunk_bytes: bytes,
    chunk_counter: int,
    base_flags: int,
) -> _B3Output:
    cv = list(key_words)
    n = len(chunk_bytes)
    if n == 0:
        return _B3Output(
            input_cv=tuple(cv),
            block_words=(0,) * 16,
            counter=chunk_counter,
            block_len=0,
            flags=base_flags | _B3_CHUNK_START | _B3_CHUNK_END,
        )
    off = 0
    blocks_compressed = 0
    while off + _B3_BLOCK_LEN < n:
        blk = chunk_bytes[off : off + _B3_BLOCK_LEN]
        bwords = _b3_words_from_le(blk)
        fl = base_flags | (_B3_CHUNK_START if blocks_compressed == 0 else 0)
        cv = _b3_compress(cv, bwords, chunk_counter, _B3_BLOCK_LEN, fl)[:8]
        blocks_compressed += 1
        off += _B3_BLOCK_LEN
    rem = chunk_bytes[off:]
    padded = rem + (b"\x00" * (_B3_BLOCK_LEN - len(rem)))
    bwords = tuple(_b3_words_from_le(padded))
    fl = base_flags | _B3_CHUNK_END | (_B3_CHUNK_START if blocks_compressed == 0 else 0)
    return _B3Output(
        input_cv=tuple(cv),
        block_words=bwords,
        counter=chunk_counter,
        block_len=len(rem),
        flags=fl,
    )


def _b3_parent_output(
    left_cv: Tuple[int, ...],
    right_cv: Tuple[int, ...],
    key_words: Tuple[int, ...],
    base_flags: int,
) -> _B3Output:
    return _B3Output(
        input_cv=key_words,
        block_words=left_cv + right_cv,
        counter=0,
        block_len=_B3_BLOCK_LEN,
        flags=base_flags | _B3_PARENT,
    )


def _b3_hash_internal(key_words: Tuple[int, ...], data: bytes, base_flags: int) -> bytes:
    n = len(data)
    if n <= _B3_CHUNK_LEN:
        return _b3_chunk_output(key_words, data, 0, base_flags).root_bytes_32()
    cv_stack: List[Tuple[int, ...]] = []
    chunk_counter = 0
    off = 0
    while off + _B3_CHUNK_LEN < n:
        chunk = data[off : off + _B3_CHUNK_LEN]
        new_cv = _b3_chunk_output(key_words, chunk, chunk_counter, base_flags).chaining_value()
        chunk_counter += 1
        total_chunks = chunk_counter
        while (total_chunks & 1) == 0:
            left_cv = cv_stack.pop()
            new_cv = _b3_parent_output(left_cv, new_cv, key_words, base_flags).chaining_value()
            total_chunks >>= 1
        cv_stack.append(new_cv)
        off += _B3_CHUNK_LEN
    output = _b3_chunk_output(key_words, data[off:], chunk_counter, base_flags)
    while cv_stack:
        left_cv = cv_stack.pop()
        output = _b3_parent_output(left_cv, output.chaining_value(), key_words, base_flags)
    return output.root_bytes_32()


def blake3_hash(data: bytes) -> bytes:
    return _b3_hash_internal(_B3_IV, data, 0)


def blake3_keyed_hash(key: bytes, data: bytes) -> bytes:
    if len(key) != 32:
        raise ValueError(f"BLAKE3 key must be exactly 32 bytes, got {len(key)}")
    kw = tuple(_b3_words_from_le(key))
    return _b3_hash_internal(kw, data, _B3_KEYED_HASH)


def blake3_derive_key(context: str, data: bytes) -> bytes:
    ctx_bytes = context.encode("utf-8")
    ctx_key = _b3_hash_internal(_B3_IV, ctx_bytes, _B3_DERIVE_KEY_CONTEXT)
    kw = tuple(_b3_words_from_le(ctx_key))
    return _b3_hash_internal(kw, data, _B3_DERIVE_KEY_MATERIAL)


# ---------------------------------------------------------------------------
# Violation / Report Data Structures
# ---------------------------------------------------------------------------

class Violation(NamedTuple):
    tier: str
    code: str
    path: str
    detail: str


MAX_REPO_FILE_BYTES: int = 1_000_000
MAX_CORE_SLOC: int = 1800
MAX_STANDALONE_SLOC: int = 3000

VALID_PHASES: Tuple[str, ...] = ("1a", "1c", "2a", "2b", "3a", "3b", "3c", "4")
PHASE_ORDER: Dict[str, int] = {p: i for i, p in enumerate(VALID_PHASES)}

# ---------------------------------------------------------------------------
# Tier 1: Strict Python AST Default-Deny Scanner & Import-DAG Checker
# ---------------------------------------------------------------------------

BANNED_CALL_NAMES: Set[str] = {
    "float",
    "complex",
    "eval",
    "exec",
    "compile",
    "__import__",
    "__builtins__",
    "getattr",
}

BANNED_DUNDER_ATTRS: Set[str] = {
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__float__",
    "__complex__",
    "__pow__",
    "__rpow__",
    "__ipow__",
}

BANNED_MODULES: Set[str] = {
    "math",
    "cmath",
    "scipy",
    "statistics",
    "importlib",
}

ORACLE_ONLY_MODULES: Set[str] = {
    "flint",
    "sympy",
}

BANNED_TIME_ATTRS: Set[str] = {
    "time",
    "monotonic",
    "process_time",
    "perf_counter",
    "thread_time",
    "clock_gettime",
}

BANNED_RANDOM_ATTRS: Set[str] = {
    "random",
    "uniform",
    "gauss",
    "normalvariate",
    "expovariate",
    "betavariate",
    "gammavariate",
    "lognormvariate",
    "vonmisesvariate",
    "paretovariate",
    "weibullvariate",
    "triangular",
}

BANNED_CTYPES_ATTRS: Set[str] = {
    "c_float",
    "c_double",
    "c_longdouble",
}

STRUCT_FORMAT_CALLS: Set[str] = {
    "unpack",
    "unpack_from",
    "iter_unpack",
    "pack",
    "pack_into",
    "calcsize",
    "Struct",
}

STRUCT_FLOAT_CHARS: Set[str] = set("fdeFDE")

NP_INT_ALLOWLIST: Set[str] = {
    "array",
    "zeros",
    "ones",
    "empty",
    "full",
    "frombuffer",
    "ascontiguousarray",
    "copy",
    "concatenate",
    "stack",
    "vstack",
    "hstack",
    "reshape",
    "transpose",
    "bitwise_and",
    "bitwise_or",
    "bitwise_xor",
    "invert",
    "left_shift",
    "right_shift",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "int8",
    "int16",
    "int32",
    "int64",
    "bool_",
    "iinfo",
    "dtype",
    "ndarray",
}

NP_DTYPE_REQUIRED_FUNCS: Set[str] = {
    "array",
    "zeros",
    "ones",
    "empty",
    "full",
    "frombuffer",
}

NP_ALLOWED_INT_DTYPES_STR: Set[str] = {
    "uint8", "uint16", "uint32", "uint64",
    "int8", "int16", "int32", "int64",
    "u1", "u2", "u4", "u8", "<u1", "<u2", "<u4", "<u8", ">u1", ">u2", ">u4", ">u8", "|u1",
    "i1", "i2", "i4", "i8", "<i1", "<i2", "<i4", "<i8", ">i1", ">i2", ">i4", ">i8", "|i1",
    "bool", "bool_", "?",
}

NP_ALLOWED_INT_DTYPE_ATTRS: Set[str] = {
    "uint8", "uint16", "uint32", "uint64",
    "int8", "int16", "int32", "int64",
    "bool_",
}


def _is_nonneg_int_const(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Constant)
        and isinstance(node.value, int)
        and not isinstance(node.value, bool)
        and node.value >= 0
    )


def _is_allowed_np_dtype_expr(node: ast.AST, np_aliases: Set[str], np_imported_dtypes: Set[str]) -> bool:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value in NP_ALLOWED_INT_DTYPES_STR
    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
        if node.value.id in np_aliases and node.attr in NP_ALLOWED_INT_DTYPE_ATTRS:
            return True
    if isinstance(node, ast.Name) and node.id in np_imported_dtypes:
        return True
    return False


def _rel_posix(path: Path, root: Path) -> str:
    return path.relative_to(root).as_posix()


def _is_in_dir(rel_posix: str, prefix: str) -> bool:
    return rel_posix == prefix or rel_posix.startswith(prefix + "/")


def scan_python_file(path: Path, rel_posix: str) -> List[Violation]:
    """Run Tier-1 default-deny AST, import-DAG, and write-jail checks on one Python file."""
    violations: List[Violation] = []
    try:
        src = path.read_text(encoding="utf-8")
    except Exception as exc:
        return [Violation("T1", "PY_READ_ERROR", rel_posix, str(exc))]

    try:
        tree = ast.parse(src, filename=rel_posix)
    except SyntaxError as exc:
        return [Violation("T1", "PY_SYNTAX_ERROR", rel_posix, str(exc))]

    in_proposers_train = _is_in_dir(rel_posix, "proposers/train")
    in_posthoc_tags = rel_posix == "atlas/posthoc_tags.py"
    in_tests_oracles = _is_in_dir(rel_posix, "tests/oracles")
    is_axiom_bv_tool = rel_posix == "tools/verify_axioms_bv.py"

    # Special write-jail check for proposers/train/ (float-exempt, write-jailed!)
    if in_proposers_train:
        _check_train_write_jail(tree, rel_posix, violations)
        return violations

    # Track module aliases and direct symbol imports for accurate alias resolution.
    mod_aliases: Dict[str, str] = {}     # local_name -> canonical module name
    sym_aliases: Dict[str, Tuple[str, str]] = {}  # local_name -> (module, symbol)
    np_aliases: Set[str] = set()
    np_imported_dtypes: Set[str] = set()

    for node in ast.walk(tree):
        # 1. Import checks & alias tracking
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name
                top = mod.split(".")[0]
                local = alias.asname if alias.asname is not None else mod
                mod_aliases[local] = mod
                if top == "numpy":
                    np_aliases.add(local)
                if top in BANNED_MODULES:
                    violations.append(
                        Violation("T1", "AST_BANNED_IMPORT", rel_posix, f"line {node.lineno}: import {mod}")
                    )
                if top in ORACLE_ONLY_MODULES:
                    if not (in_tests_oracles or (is_axiom_bv_tool and top == "sympy")):
                        violations.append(
                            Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: cert-plane import {mod}")
                        )
                if not in_tests_oracles and (mod == "tests.oracles" or mod.startswith("tests.oracles.")):
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: cert-plane import {mod}")
                    )
                if mod == "proposers.train" or mod.startswith("proposers.train."):
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: import {mod}")
                    )
                if not in_posthoc_tags and (
                    mod == "atlas.posthoc_tags"
                    or mod.startswith("atlas.posthoc_tags.")
                    or mod == "posthoc_tags"
                ):
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: import {mod}")
                    )

        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            top = mod.split(".")[0] if mod else ""
            if top in BANNED_MODULES:
                violations.append(
                    Violation("T1", "AST_BANNED_IMPORT", rel_posix, f"line {node.lineno}: from {mod} import ...")
                )
            if top in ORACLE_ONLY_MODULES:
                if not (in_tests_oracles or (is_axiom_bv_tool and top == "sympy")):
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: cert-plane from {mod} import ...")
                    )
            if not in_tests_oracles and (mod == "tests.oracles" or mod.startswith("tests.oracles.")):
                violations.append(
                    Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: cert-plane from {mod} import ...")
                )
            if mod == "proposers.train" or mod.startswith("proposers.train."):
                violations.append(
                    Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: from {mod} import ...")
                )
            if not in_posthoc_tags and (
                mod == "atlas.posthoc_tags"
                or mod.startswith("atlas.posthoc_tags.")
                or mod == "posthoc_tags"
            ):
                violations.append(
                    Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: from {mod} import ...")
                )

            for alias in node.names:
                sym = alias.name
                local = alias.asname if alias.asname is not None else sym
                if sym == "*":
                    violations.append(
                        Violation("T1", "AST_BANNED_WILDCARD_IMPORT", rel_posix, f"line {node.lineno}: from {mod} import *")
                    )
                    continue
                if not in_tests_oracles and mod == "tests" and sym == "oracles":
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: from tests import oracles")
                    )
                if mod == "proposers" and sym == "train":
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: from proposers import train")
                    )
                if not in_posthoc_tags and mod == "atlas" and sym == "posthoc_tags":
                    violations.append(
                        Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: from atlas import posthoc_tags")
                    )
                if node.level > 0 and sym in ("train", "posthoc_tags"):
                    if (rel_posix.startswith("proposers/") and sym == "train") or (
                        not in_posthoc_tags and rel_posix.startswith("atlas/") and sym == "posthoc_tags"
                    ):
                        violations.append(
                            Violation("T1", "IMPORT_DAG_VIOLATION", rel_posix, f"line {node.lineno}: relative import {sym}")
                        )
                sym_aliases[local] = (top, sym)
                if top == "builtins" and (sym in BANNED_CALL_NAMES or sym == "pow"):
                    violations.append(
                        Violation("T1", "AST_BANNED_CALL", rel_posix, f"line {node.lineno}: from builtins import {sym}")
                    )
                elif top == "numpy":
                    if sym not in NP_INT_ALLOWLIST:
                        violations.append(
                            Violation("T1", "AST_BANNED_NP_API", rel_posix, f"line {node.lineno}: from numpy import {sym}")
                        )
                    elif sym in NP_ALLOWED_INT_DTYPE_ATTRS:
                        np_imported_dtypes.add(local)
                elif top == "operator" and sym in ("truediv", "itruediv"):
                    violations.append(
                        Violation("T1", "AST_BANNED_DIV", rel_posix, f"line {node.lineno}: from operator import {sym}")
                    )
                elif top == "operator" and sym in ("pow", "ipow"):
                    violations.append(
                        Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: from operator import {sym}")
                    )
                elif top == "ctypes" and sym in BANNED_CTYPES_ATTRS:
                    violations.append(
                        Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: from ctypes import {sym}")
                    )
                elif top == "time" and sym in BANNED_TIME_ATTRS:
                    violations.append(
                        Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: from time import {sym}")
                    )
                elif top == "random" and sym in BANNED_RANDOM_ATTRS:
                    violations.append(
                        Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: from random import {sym}")
                    )

    # Pass 2: Expression / Statement checks with resolved aliases
    for node in ast.walk(tree):
        # Float or complex literals (checked without referencing banned builtin names)
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                violations.append(
                    Violation("T1", "AST_BANNED_FLOAT_LITERAL", rel_posix, f"line {node.lineno}: {node.value!r}")
                )

        # True division `/`
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(
                Violation("T1", "AST_BANNED_DIV", rel_posix, f"line {node.lineno}: true division '/'")
            )

        # Augmented true division `/=`
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(
                Violation("T1", "AST_BANNED_DIV", rel_posix, f"line {node.lineno}: augmented true division '/='")
            )

        # Power `**`: ban negative or dynamic exponents
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if not _is_nonneg_int_const(node.right):
                violations.append(
                    Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: dynamic/negative '**' exponent")
                )

        # Augmented power `**=`
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Pow):
            if not _is_nonneg_int_const(node.value):
                violations.append(
                    Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: dynamic/negative '**=' exponent")
                )

        # Attribute checks (dunder float methods + module.attr)
        elif isinstance(node, ast.Attribute):
            attr = node.attr
            if attr in BANNED_DUNDER_ATTRS:
                violations.append(
                    Violation("T1", "AST_BANNED_DUNDER", rel_posix, f"line {node.lineno}: banned dunder .{attr}")
                )
            if isinstance(node.value, ast.Name):
                base = node.value.id
                canon_mod = mod_aliases.get(base, "")
                canon_top = canon_mod.split(".")[0] if canon_mod else ""
                if canon_top == "builtins" and (attr in BANNED_CALL_NAMES or attr == "pow"):
                    violations.append(
                        Violation("T1", "AST_BANNED_CALL", rel_posix, f"line {node.lineno}: builtins.{attr}")
                    )
                elif canon_top == "operator" and attr in ("truediv", "itruediv"):
                    violations.append(
                        Violation("T1", "AST_BANNED_DIV", rel_posix, f"line {node.lineno}: operator.{attr}")
                    )
                elif canon_top == "operator" and attr in ("pow", "ipow"):
                    violations.append(
                        Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: operator.{attr}")
                    )
                elif canon_top == "ctypes" and attr in BANNED_CTYPES_ATTRS:
                    violations.append(
                        Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: ctypes.{attr}")
                    )
                elif canon_top == "time" and attr in BANNED_TIME_ATTRS:
                    violations.append(
                        Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: time.{attr}")
                    )
                elif canon_top == "random" and attr in BANNED_RANDOM_ATTRS:
                    violations.append(
                        Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: random.{attr}")
                    )
                elif base in np_aliases and attr not in NP_INT_ALLOWLIST:
                    violations.append(
                        Violation("T1", "AST_BANNED_NP_API", rel_posix, f"line {node.lineno}: {base}.{attr}")
                    )

        # Direct Name reference to banned builtins (ALWAYS banned — never exempted by sym_aliases!)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            if node.id in BANNED_CALL_NAMES:
                violations.append(
                    Violation("T1", "AST_BANNED_CALL", rel_posix, f"line {node.lineno}: reference to {node.id}")
                )
            elif node.id == "pow":
                violations.append(
                    Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: bare reference to pow")
                )

        # Call checks
        elif isinstance(node, ast.Call):
            _check_call_node(node, rel_posix, mod_aliases, sym_aliases, np_aliases, np_imported_dtypes, violations)

    return violations


def _check_call_node(
    node: ast.Call,
    rel_posix: str,
    mod_aliases: Dict[str, str],
    sym_aliases: Dict[str, Tuple[str, str]],
    np_aliases: Set[str],
    np_imported_dtypes: Set[str],
    violations: List[Violation],
) -> None:
    func = node.func

    # Builtin `pow(...)`
    if isinstance(func, ast.Name) and func.id == "pow" and "pow" not in sym_aliases:
        if len(node.args) == 2:
            if not _is_nonneg_int_const(node.args[1]):
                violations.append(
                    Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: pow() with negative/dynamic exponent")
                )
        elif len(node.args) != 3:
            violations.append(
                Violation("T1", "AST_BANNED_POW", rel_posix, f"line {node.lineno}: non-standard pow() call")
            )

    # json.loads / json.load MUST enforce parse_float rejection
    is_json_load = False
    json_fn = ""
    if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
        if mod_aliases.get(func.value.id, "").split(".")[0] == "json" and func.attr in ("loads", "load"):
            is_json_load = True
            json_fn = func.attr
    elif isinstance(func, ast.Name) and func.id in sym_aliases:
        mod_top, sym = sym_aliases[func.id]
        if mod_top == "json" and sym in ("loads", "load"):
            is_json_load = True
            json_fn = sym

    if is_json_load:
        pf_kw = next((kw for kw in node.keywords if kw.arg == "parse_float"), None)
        if pf_kw is None or (isinstance(pf_kw.value, ast.Constant) and pf_kw.value.value is None):
            violations.append(
                Violation(
                    "T1",
                    "AST_BANNED_FLOAT_API",
                    rel_posix,
                    f"line {node.lineno}: json.{json_fn}() missing parse_float rejection",
                )
            )

    # struct.* format check
    is_struct_call = False
    if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
        if mod_aliases.get(func.value.id, "").split(".")[0] == "struct" and func.attr in STRUCT_FORMAT_CALLS:
            is_struct_call = True
    elif isinstance(func, ast.Name) and func.id in sym_aliases:
        mod_top, sym = sym_aliases[func.id]
        if mod_top == "struct" and sym in STRUCT_FORMAT_CALLS:
            is_struct_call = True

    if is_struct_call:
        fmt_arg: Optional[ast.AST] = node.args[0] if node.args else None
        if fmt_arg is None:
            for kw in node.keywords:
                if kw.arg == "format":
                    fmt_arg = kw.value
        if not (isinstance(fmt_arg, ast.Constant) and isinstance(fmt_arg.value, str)):
            violations.append(
                Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: struct call with non-literal format")
            )
        elif any(ch in STRUCT_FLOAT_CHARS for ch in fmt_arg.value):
            violations.append(
                Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: struct float format {fmt_arg.value!r}")
            )

    # array.array(typecode, ...) check
    is_array_call = False
    if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
        if mod_aliases.get(func.value.id, "").split(".")[0] == "array" and func.attr == "array":
            is_array_call = True
    elif isinstance(func, ast.Name) and func.id in sym_aliases:
        mod_top, sym = sym_aliases[func.id]
        if mod_top == "array" and sym == "array":
            is_array_call = True

    if is_array_call:
        tc = node.args[0] if node.args else None
        if not (isinstance(tc, ast.Constant) and isinstance(tc.value, str)) or any(
            ch in STRUCT_FLOAT_CHARS for ch in tc.value
        ):
            violations.append(
                Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: array() with float/dynamic typecode")
            )

    # memoryview.cast(...) check: ANY `.cast(fmt)` call MUST pass a literal non-float format string!
    # (Catches variable-bound `mv = memoryview(b); mv.cast(fmt)` as well as literal `'d'`/`'f'`/`'e'`.)
    if isinstance(func, ast.Attribute) and func.attr == "cast":
        fmt_arg = node.args[0] if node.args else None
        if fmt_arg is None:
            for kw in node.keywords:
                if kw.arg == "format":
                    fmt_arg = kw.value
        # Allow typing.cast(T, val) where first arg is not a memoryview format string; detect ctypes/memoryview cast
        is_typing_cast = isinstance(func.value, ast.Name) and mod_aliases.get(func.value.id, "") == "typing"
        if not is_typing_cast:
            if not (isinstance(fmt_arg, ast.Constant) and isinstance(fmt_arg.value, str)):
                violations.append(
                    Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: .cast() with non-literal format")
                )
            elif any(ch in STRUCT_FLOAT_CHARS for ch in fmt_arg.value):
                violations.append(
                    Violation("T1", "AST_BANNED_FLOAT_API", rel_posix, f"line {node.lineno}: .cast({fmt_arg.value!r})")
                )

    # numpy creation/astype literal integer dtype enforcement
    np_func_name: Optional[str] = None
    if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name) and func.value.id in np_aliases:
        np_func_name = func.attr
    elif isinstance(func, ast.Name) and func.id in sym_aliases:
        mod_top, sym = sym_aliases[func.id]
        if mod_top == "numpy":
            np_func_name = sym

    if np_func_name in NP_DTYPE_REQUIRED_FUNCS:
        dtype_expr: Optional[ast.AST] = None
        for kw in node.keywords:
            if kw.arg == "dtype":
                dtype_expr = kw.value
        if dtype_expr is None and np_func_name in ("zeros", "ones", "empty", "frombuffer") and len(node.args) >= 2:
            dtype_expr = node.args[1]
        if dtype_expr is None or not _is_allowed_np_dtype_expr(dtype_expr, np_aliases, np_imported_dtypes):
            violations.append(
                Violation(
                    "T1",
                    "AST_BANNED_NP_API",
                    rel_posix,
                    f"line {node.lineno}: numpy.{np_func_name}() missing literal integer dtype",
                )
            )

    # `.astype(...)` check (when numpy is imported)
    if np_aliases and isinstance(func, ast.Attribute) and func.attr == "astype":
        dtype_expr = node.args[0] if node.args else None
        if dtype_expr is None:
            for kw in node.keywords:
                if kw.arg == "dtype":
                    dtype_expr = kw.value
        if dtype_expr is None or not _is_allowed_np_dtype_expr(dtype_expr, np_aliases, np_imported_dtypes):
            violations.append(
                Violation(
                    "T1",
                    "AST_BANNED_NP_API",
                    rel_posix,
                    f"line {node.lineno}: .astype() requires literal integer dtype",
                )
            )


def _extract_path_string(node: ast.AST) -> Optional[str]:
    """Best-effort static reconstruction of Path('a') / 'b', Path('a','b'), os.path.join(...), or str literal."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value.replace("\\", "/")
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        left = _extract_path_string(node.left)
        right = _extract_path_string(node.right)
        if left is not None and right is not None:
            return left.rstrip("/") + "/" + right.lstrip("/")
        return left or right
    if isinstance(node, ast.Call):
        fn = node.func
        is_path_ctor = (
            (isinstance(fn, ast.Name) and fn.id in ("Path", "PurePath", "WindowsPath", "PosixPath"))
            or (isinstance(fn, ast.Attribute) and fn.attr in ("Path", "join", "joinpath"))
        )
        if is_path_ctor:
            parts: List[str] = []
            if isinstance(fn, ast.Attribute) and fn.attr == "joinpath":
                base = _extract_path_string(fn.value)
                if base is not None:
                    parts.append(base)
            for a in node.args:
                s = _extract_path_string(a)
                if s is not None:
                    parts.append(s)
            if parts:
                return "/".join(p.strip("/") if idx > 0 else p.rstrip("/") for idx, p in enumerate(parts))
    return None


def _check_train_write_jail(tree: ast.AST, rel_posix: str, violations: List[Violation]) -> None:
    """Verify proposers/train/** only writes to E:\\math-big-bang-v2\\train_out\\."""
    forbidden_dirs = ("evidence", "units", "check", "crates", "atlas", "spec", "kernels", "archive-v1")
    allowed_prefix_norm = "e:/math-big-bang-v2/train_out"

    def _is_forbidden_path_str(raw_s: str) -> bool:
        norm = raw_s.replace("\\", "/").lower().strip()
        if norm.startswith(allowed_prefix_norm):
            return False
        segs = [seg for seg in norm.split("/") if seg]
        return any(seg in forbidden_dirs for seg in segs)

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            norm = node.value.replace("\\", "/").lower()
            if not norm.startswith(allowed_prefix_norm):
                for bad in forbidden_dirs:
                    if (bad + "/") in norm or norm == bad:
                        violations.append(
                            Violation(
                                "T1",
                                "TRAIN_WRITE_JAIL",
                                rel_posix,
                                f"line {node.lineno}: proposers/train references forbidden repo path {node.value!r}",
                            )
                        )
                        break

        if isinstance(node, ast.Call):
            fn = node.func
            # Check open(..., mode=...) both positional AND keyword!
            if isinstance(fn, ast.Name) and fn.id == "open":
                mode_expr: Optional[ast.AST] = node.args[1] if len(node.args) >= 2 else None
                file_expr: Optional[ast.AST] = node.args[0] if node.args else None
                for kw in node.keywords:
                    if kw.arg == "mode":
                        mode_expr = kw.value
                    elif kw.arg == "file":
                        file_expr = kw.value
                is_write_mode = (
                    isinstance(mode_expr, ast.Constant)
                    and isinstance(mode_expr.value, str)
                    and any(m in mode_expr.value for m in ("w", "a", "x", "+"))
                )
                if is_write_mode:
                    target_s = _extract_path_string(file_expr) if file_expr is not None else None
                    if target_s is None or not target_s.lower().startswith(allowed_prefix_norm):
                        violations.append(
                            Violation(
                                "T1",
                                "TRAIN_WRITE_JAIL",
                                rel_posix,
                                f"line {node.lineno}: open() write target outside {allowed_prefix_norm}: {target_s!r}",
                            )
                        )

            elif isinstance(fn, ast.Attribute) and fn.attr in ("write_text", "write_bytes", "open"):
                is_write = fn.attr in ("write_text", "write_bytes")
                if fn.attr == "open":
                    m_arg = node.args[0] if node.args else None
                    for kw in node.keywords:
                        if kw.arg == "mode":
                            m_arg = kw.value
                    is_write = (
                        isinstance(m_arg, ast.Constant)
                        and isinstance(m_arg.value, str)
                        and any(m in m_arg.value for m in ("w", "a", "x", "+"))
                    )
                if is_write:
                    target_s = _extract_path_string(fn.value)
                    if target_s is None or not target_s.lower().startswith(allowed_prefix_norm):
                        violations.append(
                            Violation(
                                "T1",
                                "TRAIN_WRITE_JAIL",
                                rel_posix,
                                f"line {node.lineno}: Path write outside {allowed_prefix_norm}: {target_s!r}",
                            )
                        )
            elif isinstance(fn, ast.Name) and fn.id in ("Path", "PurePath", "WindowsPath", "PosixPath"):
                target_s = _extract_path_string(node)
                if target_s is not None and _is_forbidden_path_str(target_s):
                    violations.append(
                        Violation(
                            "T1",
                            "TRAIN_WRITE_JAIL",
                            rel_posix,
                            f"line {node.lineno}: Path() targets forbidden repo dir: {target_s!r}",
                        )
                    )


# ---------------------------------------------------------------------------
# Tier 1: Strict JSON Validator (No Float, No NaN/Inf, No Dup Keys, No Float-String Metrics)
# ---------------------------------------------------------------------------

_FLOAT_METRIC_EXACT_RE = re.compile(
    r"^\s*[+-]?\d+\.\d+\s*([xX%]|ms|us|ns|s|sec|B|KB|MB|GB|KiB|MiB|GiB|Hz|MHz|GHz|ops/s|nodes/s)?\s*$"
)
_FLOAT_METRIC_INLINE_RE = re.compile(r"(?<![A-Za-z0-9._-])\d+\.\d+[xX%](?![A-Za-z0-9._-])")


def strict_json_loads(raw: str, rel_posix: str) -> Tuple[Any, List[Violation]]:
    """Parse JSON rejecting floats, NaN/Inf constants, duplicate keys, and float-string metrics."""
    violations: List[Violation] = []

    def _reject_float(token: str) -> Any:
        violations.append(Violation("T1", "JSON_FLOAT_LITERAL", rel_posix, f"float literal {token!r}"))
        return token

    def _reject_const(token: str) -> Any:
        violations.append(Violation("T1", "JSON_CONST_LITERAL", rel_posix, f"constant {token!r}"))
        return token

    def _reject_dup_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                violations.append(Violation("T1", "JSON_DUP_KEY", rel_posix, f"duplicate key {k!r}"))
            out[k] = v
        return out

    try:
        parsed = json.loads(
            raw,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_reject_dup_keys,
        )
    except Exception as exc:
        return None, [Violation("T1", "JSON_PARSE_ERROR", rel_posix, str(exc))]

    def _walk_strings(obj: Any, key_path: str) -> None:
        if isinstance(obj, dict):
            for k, v in obj.items():
                _walk_strings(v, f"{key_path}.{k}" if key_path else k)
        elif isinstance(obj, list):
            for idx, item in enumerate(obj):
                _walk_strings(item, f"{key_path}[{idx}]")
        elif isinstance(obj, str):
            if _FLOAT_METRIC_EXACT_RE.match(obj) or _FLOAT_METRIC_INLINE_RE.search(obj):
                violations.append(
                    Violation(
                        "T1",
                        "JSON_FLOAT_STRING",
                        rel_posix,
                        f"key {key_path!r} contains float-string metric {obj!r}",
                    )
                )

    _walk_strings(parsed, "")
    return parsed, violations


def scan_json_file(path: Path, rel_posix: str) -> Tuple[Any, List[Violation]]:
    try:
        raw = path.read_text(encoding="utf-8")
    except Exception as exc:
        return None, [Violation("T1", "JSON_READ_ERROR", rel_posix, str(exc))]
    return strict_json_loads(raw, rel_posix)


# ---------------------------------------------------------------------------
# Tier 1: C / Rust / HIP Lexer-Based Zero-Float, Include & SLOC Scanners
# ---------------------------------------------------------------------------

def _strip_c_comments_and_strings(src: str, *, keep_includes: bool = False) -> str:
    """Strip C/HIP comments and string/char literals while preserving line numbers."""
    out: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            i += 2
        elif ch in ('"', "'"):
            if keep_includes and ch == '"':
                # Check if on #include line
                line_start = src.rfind("\n", 0, i) + 1
                prefix = src[line_start:i].strip()
                if prefix.startswith("#include"):
                    out.append(ch)
                    i += 1
                    while i < n and src[i] != "\n":
                        out.append(src[i])
                        if src[i] == '"':
                            i += 1
                            break
                        i += 1
                    continue
            quote = ch
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == quote:
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _strip_rust_comments_and_strings(src: str) -> str:
    """Strip Rust nested block comments, line comments, normal/raw strings while keeping line numbers."""
    out: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and src[i] == "/" and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif i + 1 < n and src[i] == "*" and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        elif ch == "r" and i + 1 < n and (src[i + 1] == "#" or src[i + 1] == '"'):
            # Possible raw string r#"..."# (not an identifier suffix)
            prev_is_ident = i > 0 and (src[i - 1].isalnum() or src[i - 1] == "_")
            if not prev_is_ident:
                j = i + 1
                hashes = 0
                while j < n and src[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and src[j] == '"':
                    out.append(" ")
                    j += 1
                    closing = '"' + ("#" * hashes)
                    end_idx = src.find(closing, j)
                    if end_idx == -1:
                        out.append("\n" * src[j:].count("\n"))
                        i = n
                    else:
                        out.append("\n" * src[j:end_idx].count("\n"))
                        i = end_idx + len(closing)
                    continue
            out.append(ch)
            i += 1
        elif ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        elif ch == "'":
            # Distinguish char literal ('a', '\n', '\x00', '\u{...}') from lifetime ('a)
            if i + 2 < n and src[i + 1] == "\\":
                out.append(" ")
                i += 2
                while i < n and src[i] != "'":
                    i += 1
                if i < n:
                    i += 1
            elif i + 2 < n and src[i + 2] == "'":
                out.append(" ")
                i += 3
            else:
                out.append(ch)
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_rust_cfg_test_items(clean_rs: str) -> str:
    """Brace-balanced removal of `#[cfg(test)]` items (modules/functions) from comment-stripped Rust."""
    out: List[str] = []
    i = 0
    n = len(clean_rs)
    pat = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]")
    while i < n:
        m = pat.search(clean_rs, i)
        if m is None:
            out.append(clean_rs[i:])
            break
        out.append(clean_rs[i : m.start()])
        j = m.end()
        # Advance to the item body `{ ... }` or `;`
        while j < n and clean_rs[j] not in ("{", ";"):
            if clean_rs[j] == "\n":
                out.append("\n")
            j += 1
        if j < n and clean_rs[j] == ";":
            i = j + 1
            continue
        if j < n and clean_rs[j] == "{":
            depth = 1
            j += 1
            while j < n and depth > 0:
                if clean_rs[j] == "{":
                    depth += 1
                elif clean_rs[j] == "}":
                    depth -= 1
                elif clean_rs[j] == "\n":
                    out.append("\n")
                j += 1
            i = j
        else:
            i = n
    return "".join(out)


_C_FLOAT_KW_RE = re.compile(
    r"\b(float|double|_Float16|_Float32|_Float64|__fp16|__bf16|__half|__half2|__hip_bfloat16|float2|float4|double2)\b"
)
# Catches 1.5, .5, 1., 1.f, 1e5, 0x1.fp3 without false-positiving on struct.field or 1..
_C_FLOAT_LIT_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(?:"
    r"\d+\.\d+(?:[eE][+-]?\d+)?[fFlL]?"
    r"|\.\d+(?:[eE][+-]?\d+)?[fFlL]?"
    r"|\d+\.(?!\.)(?:[eE][+-]?\d+)?[fFlL]?(?![A-Za-z0-9_])"
    r"|\d+[eE][+-]?\d+[fFlL]?"
    r"|0[xX][0-9a-fA-F]+\.[0-9a-fA-F]*[pP][+-]?\d+[fFlL]?"
    r")"
)
_C_FLOAT_HDR_RE = re.compile(r"#\s*include\s*<\s*(?:math|float|fenv|tgmath|complex)\.h\s*>|#\s*include\s*<\s*(?:cmath|cfloat)\s*>")
_C_LOCAL_INC_RE = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.MULTILINE)

_RS_FLOAT_KW_RE = re.compile(r"\b(f16|f32|f64|f128)\b")
# Catches 1.5, 1f64, 1_f32, 1., 1e5 without false-positiving on 0..10, t.0, or 1u64.wrapping_add
_RS_FLOAT_LIT_RE = re.compile(
    r"(?<![A-Za-z0-9_.])(?:"
    r"\d[0-9_]*\.(?!\.)\d[0-9_]*(?:[eE][+-]?\d[0-9_]*)?(?:_?(?:f16|f32|f64|f128))?"
    r"|\d[0-9_]*\.(?![A-Za-z0-9_.])"
    r"|\d[0-9_]*[eE][+-]?\d[0-9_]*(?:_?(?:f16|f32|f64|f128))?"
    r"|\d[0-9_]*_?(?:f16|f32|f64|f128)\b"
    r")"
)


def scan_c_or_hip_file(path: Path, rel_posix: str) -> List[Violation]:
    violations: List[Violation] = []
    try:
        src = path.read_text(encoding="utf-8")
    except Exception as exc:
        return [Violation("T1", "C_READ_ERROR", rel_posix, str(exc))]

    # Check non-system #include ban in check/
    stripped_inc = _strip_c_comments_and_strings(src, keep_includes=True)
    if _is_in_dir(rel_posix, "check"):
        for m in _C_LOCAL_INC_RE.finditer(stripped_inc):
            violations.append(
                Violation("T1", "C_LOCAL_INCLUDE_BANNED", rel_posix, f'non-system #include "{m.group(1)}"')
            )

    clean = _strip_c_comments_and_strings(src, keep_includes=False)
    for m in _C_FLOAT_HDR_RE.finditer(clean):
        violations.append(Violation("T1", "C_FLOAT_HEADER", rel_posix, m.group(0).strip()))
    for lineno, line in enumerate(clean.splitlines(), start=1):
        mk = _C_FLOAT_KW_RE.search(line)
        if mk:
            violations.append(Violation("T1", "C_FLOAT_TYPE", rel_posix, f"line {lineno}: {mk.group(0)}"))
        ml = _C_FLOAT_LIT_RE.search(line)
        if ml:
            violations.append(Violation("T1", "C_FLOAT_LITERAL", rel_posix, f"line {lineno}: {ml.group(0)}"))
    return violations


def scan_rust_file(path: Path, rel_posix: str) -> List[Violation]:
    violations: List[Violation] = []
    try:
        src = path.read_text(encoding="utf-8")
    except Exception as exc:
        return [Violation("T1", "RS_READ_ERROR", rel_posix, str(exc))]

    clean = _strip_rust_comments_and_strings(src)
    for lineno, line in enumerate(clean.splitlines(), start=1):
        mk = _RS_FLOAT_KW_RE.search(line)
        if mk:
            violations.append(Violation("T1", "RS_FLOAT_TYPE", rel_posix, f"line {lineno}: {mk.group(0)}"))
        ml = _RS_FLOAT_LIT_RE.search(line)
        if ml:
            violations.append(Violation("T1", "RS_FLOAT_LITERAL", rel_posix, f"line {lineno}: {ml.group(0)}"))

    if rel_posix == "crates/siv3-kernel/src/lib.rs":
        if "#![no_std]" not in clean:
            violations.append(Violation("T1", "RS_MISSING_NO_STD", rel_posix, "missing #![no_std]"))
        if "#![forbid(unsafe_code)]" not in clean:
            violations.append(Violation("T1", "RS_MISSING_FORBID_UNSAFE", rel_posix, "missing #![forbid(unsafe_code)]"))
        no_tests = strip_rust_cfg_test_items(clean)
        if "#[panic_handler]" in no_tests:
            violations.append(Violation("T1", "RS_LIB_PANIC_HANDLER", rel_posix, "lib must not define #[panic_handler]"))

    return violations


def count_sloc(clean_code: str) -> int:
    """Count non-empty lines of comment-stripped code."""
    return sum(1 for ln in clean_code.splitlines() if ln.strip())


def count_c_core_and_total_sloc(path: Path) -> Tuple[int, int]:
    """Return (core_sloc, total_sloc) for check/siv3_check.c."""
    src = path.read_text(encoding="utf-8")
    total_clean = _strip_c_comments_and_strings(src, keep_includes=False)
    total_sloc = count_sloc(total_clean)

    # Pure math core markers if present, otherwise total minus BLAKE3/IO sections
    begin_tag = "PURE_MATH_CORE_BEGIN"
    end_tag = "PURE_MATH_CORE_END"
    if begin_tag in src and end_tag in src:
        parts: List[str] = []
        pos = 0
        while True:
            b = src.find(begin_tag, pos)
            if b == -1:
                break
            e = src.find(end_tag, b)
            if e == -1:
                break
            parts.append(src[b + len(begin_tag) : e])
            pos = e + len(end_tag)
        core_sloc = count_sloc(_strip_c_comments_and_strings("\n".join(parts), keep_includes=False))
    else:
        core_sloc = total_sloc
    return (core_sloc, total_sloc)


def count_rust_kernel_sloc(kernel_src_dir: Path) -> Tuple[int, int]:
    """Return (core_sloc, total_sloc) for crates/siv3-kernel/src/** excluding #[cfg(test)]."""
    total_sloc = 0
    core_sloc = 0
    for rs_file in sorted(kernel_src_dir.rglob("*.rs")):
        src = rs_file.read_text(encoding="utf-8")
        clean = strip_rust_cfg_test_items(_strip_rust_comments_and_strings(src))
        lines = count_sloc(clean)
        total_sloc += lines
        stem = rs_file.stem.lower()
        if stem not in ("blake3", "io", "ccx", "cli", "wire_io", "wire", "slab", "lib"):
            core_sloc += lines
    return (core_sloc, total_sloc)


# ---------------------------------------------------------------------------
# Tier 1: GEMINI.md Rule 2 Markdown Math Linter
# ---------------------------------------------------------------------------

_BANNED_MD_MACROS: Tuple[str, ...] = (
    "\\operatorname",
    "\\DeclareMathOperator",
    "\\newcommand",
    "\\renewcommand",
    "\\xrightarrow",
    "\\xleftarrow",
)
_INLINE_CODE_RE = re.compile(r"`[^`]*`")
_INLINE_MATH_RE = re.compile(r"(?<!\$)\$(?!\$)(?!\s)([^\$\n]+?)(?<!\s)\$(?!\$)")
_UNPADDED_SUB_RE = re.compile(r"(?:(?<!\s)_|_(?!\s))")


def scan_markdown_file(path: Path, rel_posix: str) -> List[Violation]:
    """Enforce GEMINI.md Rule 2 on all non-exempt *.md files."""
    violations: List[Violation] = []
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except Exception as exc:
        return [Violation("T1", "MD_READ_ERROR", rel_posix, str(exc))]

    in_fence = False
    fence_char = ""
    fence_len = 0
    fence_is_math = False

    for lineno, raw_line in enumerate(lines, start=1):
        stripped = raw_line.lstrip()
        if not in_fence:
            m_open = re.match(r"^(`{3,}|~{3,})(.*)$", stripped)
            if m_open:
                in_fence = True
                fence_char = m_open.group(1)[0]
                fence_len = len(m_open.group(1))
                fence_is_math = m_open.group(2).strip().lower() == "math"
                continue
        else:
            if stripped.startswith(fence_char * fence_len) and stripped.strip(fence_char).strip() == "":
                in_fence = False
                fence_is_math = False
                continue
            if fence_is_math:
                for macro in _BANNED_MD_MACROS:
                    if macro in raw_line:
                        violations.append(
                            Violation("T1", "MD_BANNED_MACRO", rel_posix, f"line {lineno}: {macro}")
                        )
            continue

        # Outside code fences: remove inline backtick code spans before checking macros & math
        no_code = _INLINE_CODE_RE.sub("", raw_line)
        for macro in _BANNED_MD_MACROS:
            if macro in no_code:
                violations.append(
                    Violation("T1", "MD_BANNED_MACRO", rel_posix, f"line {lineno}: {macro}")
                )

        for m_math in _INLINE_MATH_RE.finditer(no_code):
            span = m_math.group(1)
            # Strip escaped \_ (literal underscore in LaTeX)
            cleaned = span.replace("\\_", "")
            if "_" in cleaned and _UNPADDED_SUB_RE.search(cleaned):
                violations.append(
                    Violation(
                        "T1",
                        "MD_UNPADDED_SUBSCRIPT",
                        rel_posix,
                        f"line {lineno}: unpadded subscript in inline math ${span}$",
                    )
                )

    return violations


# ---------------------------------------------------------------------------
# Tier 1: Archive-v1 Bijection, Formatter Configs, Cargo.toml & Tree BLAKE3
# ---------------------------------------------------------------------------

def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def check_archive_v1_bijection(repo_root: Path) -> List[Violation]:
    """Verify archive-v1/SHA256SUMS.json is a strict bijection with all files in archive-v1/."""
    archive_dir = repo_root.joinpath("archive-v1")
    if not archive_dir.is_dir():
        return [Violation("T1", "ARCHIVE_MISSING", "archive-v1", "archive-v1 directory missing")]

    manifest_path = archive_dir.joinpath("SHA256SUMS.json")
    if not manifest_path.is_file():
        return [Violation("T1", "ARCHIVE_BIJECTION_FAIL", "archive-v1/SHA256SUMS.json", "manifest missing")]

    parsed, j_viols = scan_json_file(manifest_path, "archive-v1/SHA256SUMS.json")
    if j_viols or not isinstance(parsed, dict):
        return j_viols or [Violation("T1", "ARCHIVE_BIJECTION_FAIL", "archive-v1/SHA256SUMS.json", "manifest must be JSON object")]

    expected: Dict[str, str] = {}
    expected_bytes: Dict[str, int] = {}
    if "files" in parsed and isinstance(parsed["files"], dict):
        raw_map = parsed["files"]
        for k, v in raw_map.items():
            norm = k.replace("\\", "/")
            if norm.startswith("archive-v1/"):
                norm = norm[len("archive-v1/") :]
            if isinstance(v, str):
                expected[norm] = v.lower()
            elif isinstance(v, dict) and isinstance(v.get("sha256"), str):
                expected[norm] = v["sha256"].lower()
                if isinstance(v.get("bytes"), int):
                    expected_bytes[norm] = v["bytes"]
    elif "files" in parsed and isinstance(parsed["files"], list):
        for ent in parsed["files"]:
            if isinstance(ent, dict) and isinstance(ent.get("path"), str) and isinstance(ent.get("sha256"), str):
                norm = ent["path"].replace("\\", "/")
                if norm.startswith("archive-v1/"):
                    norm = norm[len("archive-v1/") :]
                expected[norm] = ent["sha256"].lower()
                if isinstance(ent.get("bytes"), int):
                    expected_bytes[norm] = ent["bytes"]
    elif "entries" in parsed and isinstance(parsed["entries"], list):
        for ent in parsed["entries"]:
            if isinstance(ent, dict) and isinstance(ent.get("path"), str) and isinstance(ent.get("sha256"), str):
                norm = ent["path"].replace("\\", "/")
                if norm.startswith("archive-v1/"):
                    norm = norm[len("archive-v1/") :]
                expected[norm] = ent["sha256"].lower()
                if isinstance(ent.get("bytes"), int):
                    expected_bytes[norm] = ent["bytes"]
    else:
        for k, v in parsed.items():
            if isinstance(v, str) and len(v) == 64:
                norm = k.replace("\\", "/")
                if norm.startswith("archive-v1/"):
                    norm = norm[len("archive-v1/") :]
                expected[norm] = v.lower()

    violations: List[Violation] = []
    actual_files: Set[str] = set()
    for p in sorted(archive_dir.rglob("*")):
        if p.is_dir():
            if p.name == "__pycache__":
                violations.append(Violation("T1", "PYCACHE_PRESENT", _rel_posix(p, repo_root), "archive-v1 __pycache__ must be purged"))
            continue
        rel = p.relative_to(archive_dir).as_posix()
        if rel == "SHA256SUMS.json":
            continue
        if p.suffix in (".pyc", ".pyo"):
            violations.append(Violation("T1", "PYCACHE_PRESENT", _rel_posix(p, repo_root), "compiled bytecode in archive-v1"))
        actual_files.add(rel)

    extra = sorted(actual_files - set(expected.keys()))
    missing = sorted(set(expected.keys()) - actual_files)
    for rel in extra:
        violations.append(
            Violation("T1", "ARCHIVE_BIJECTION_FAIL", f"archive-v1/{rel}", "untracked extra file not in SHA256SUMS.json")
        )
    for rel in missing:
        violations.append(
            Violation("T1", "ARCHIVE_BIJECTION_FAIL", f"archive-v1/{rel}", "manifest file missing on disk")
        )

    for rel in sorted(actual_files & set(expected.keys())):
        target_p = archive_dir.joinpath(rel)
        actual_sha = _sha256_file(target_p)
        if actual_sha != expected[rel]:
            violations.append(
                Violation(
                    "T1",
                    "ARCHIVE_BIJECTION_FAIL",
                    f"archive-v1/{rel}",
                    f"sha256 mismatch: expected {expected[rel]}, got {actual_sha}",
                )
            )
        if rel in expected_bytes:
            actual_sz = target_p.stat().st_size
            if actual_sz != expected_bytes[rel]:
                violations.append(
                    Violation(
                        "T1",
                        "ARCHIVE_BIJECTION_FAIL",
                        f"archive-v1/{rel}",
                        f"byte length mismatch: expected {expected_bytes[rel]}, got {actual_sz}",
                    )
                )
    return violations


def compute_canonical_tree_blake3(repo_root: Path) -> str:
    """Compute live canonical tree BLAKE3 over all repo files excluding `.git/` and `evidence/`."""
    entries: List[bytes] = []
    for p in sorted(repo_root.rglob("*"), key=lambda x: x.relative_to(repo_root).as_posix()):
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if _is_in_dir(rel, ".git") or _is_in_dir(rel, "evidence"):
            continue
        if "__pycache__" in p.parts or p.suffix in (".pyc", ".pyo"):
            continue
        data = p.read_bytes()
        rel_b = rel.encode("utf-8")
        fhash = blake3_derive_key("SLIR3:TREE_FILE", rel_b + b"\x00" + len(data).to_bytes(8, "little") + data)
        entries.append(rel_b + b"\x00" + fhash)
    return blake3_derive_key("SLIR3:TREE_ROOT", b"".join(entries)).hex()


def check_repo_configs_and_sloc(repo_root: Path) -> List[Violation]:
    """Check .clang-format, rustfmt.toml, Cargo.toml release profile, 0-dep siv3-kernel, and SLOC caps."""
    violations: List[Violation] = []

    cf = repo_root.joinpath(".clang-format")
    if cf.is_file():
        txt = cf.read_text(encoding="utf-8")
        if not re.search(r"ColumnLimit\s*:\s*100\b", txt):
            violations.append(Violation("T1", "CONFIG_CLANG_FORMAT", ".clang-format", "must pin ColumnLimit: 100"))

    rf = repo_root.joinpath("rustfmt.toml")
    if rf.is_file():
        txt = rf.read_text(encoding="utf-8")
        if not re.search(r"max_width\s*=\s*100\b", txt):
            violations.append(Violation("T1", "CONFIG_RUSTFMT", "rustfmt.toml", "must pin max_width = 100"))

    root_cargo = repo_root.joinpath("Cargo.toml")
    if root_cargo.is_file():
        txt = root_cargo.read_text(encoding="utf-8")
        if "[profile.release]" not in txt:
            violations.append(Violation("T1", "CONFIG_CARGO_PROFILE", "Cargo.toml", "missing [profile.release]"))
        else:
            sec = txt.split("[profile.release]", 1)[1].split("\n[", 1)[0]
            if not re.search(r"overflow-checks\s*=\s*true\b", sec):
                violations.append(Violation("T1", "CONFIG_CARGO_PROFILE", "Cargo.toml", "missing overflow-checks = true"))
            if not re.search(r'panic\s*=\s*"abort"', sec):
                violations.append(Violation("T1", "CONFIG_CARGO_PROFILE", "Cargo.toml", 'missing panic = "abort"'))

    kernel_cargo = repo_root.joinpath("crates", "siv3-kernel", "Cargo.toml")
    if kernel_cargo.is_file():
        txt = kernel_cargo.read_text(encoding="utf-8")
        if "[dependencies]" in txt:
            dep_sec = txt.split("[dependencies]", 1)[1].split("\n[", 1)[0]
            non_comment = [
                ln.strip() for ln in dep_sec.splitlines() if ln.strip() and not ln.strip().startswith("#")
            ]
            if non_comment:
                violations.append(
                    Violation(
                        "T1",
                        "KERNEL_NONZERO_DEPS",
                        "crates/siv3-kernel/Cargo.toml",
                        f"siv3-kernel must have 0 external dependencies, found: {non_comment}",
                    )
                )

    c_checker = repo_root.joinpath("check", "siv3_check.c")
    if c_checker.is_file():
        core_sloc, total_sloc = count_c_core_and_total_sloc(c_checker)
        if core_sloc > MAX_CORE_SLOC:
            violations.append(
                Violation("T1", "SLOC_CAP_EXCEEDED", "check/siv3_check.c", f"Pure Math Core SLOC {core_sloc} > {MAX_CORE_SLOC}")
            )
        if total_sloc > MAX_STANDALONE_SLOC:
            violations.append(
                Violation("T1", "SLOC_CAP_EXCEEDED", "check/siv3_check.c", f"Standalone SLOC {total_sloc} > {MAX_STANDALONE_SLOC}")
            )

    kernel_src = repo_root.joinpath("crates", "siv3-kernel", "src")
    if kernel_src.is_dir():
        core_sloc, total_sloc = count_rust_kernel_sloc(kernel_src)
        if core_sloc > MAX_CORE_SLOC:
            violations.append(
                Violation("T1", "SLOC_CAP_EXCEEDED", "crates/siv3-kernel/src", f"Pure Math Core SLOC {core_sloc} > {MAX_CORE_SLOC}")
            )
        if total_sloc > MAX_STANDALONE_SLOC:
            violations.append(
                Violation("T1", "SLOC_CAP_EXCEEDED", "crates/siv3-kernel/src", f"Standalone SLOC {total_sloc} > {MAX_STANDALONE_SLOC}")
            )

    return violations


def run_tier1(repo_root: Path) -> Tuple[List[Violation], Dict[str, Any]]:
    """Run full Tier 1 default-deny static scan, import DAG, hygiene, and canonical tree BLAKE3."""
    violations: List[Violation] = []
    scanned_counts: Dict[str, int] = {"py": 0, "c_h_hip": 0, "rs": 0, "json": 0, "md": 0, "other": 0}

    for p in sorted(repo_root.rglob("*")):
        rel = p.relative_to(repo_root).as_posix()
        if _is_in_dir(rel, ".git") or "/.lake/" in f"/{rel}/" or _is_in_dir(rel, "novel_targets_20261124"):
            continue
        if p.is_dir():
            if p.name == "__pycache__":
                violations.append(Violation("T1", "PYCACHE_PRESENT", rel, "__pycache__ directory forbidden"))
            continue

        if p.suffix in (".pyc", ".pyo"):
            violations.append(Violation("T1", "PYCACHE_PRESENT", rel, "Python bytecode file forbidden"))

        fsize = p.stat().st_size
        if fsize >= MAX_REPO_FILE_BYTES:
            violations.append(
                Violation("T1", "FILE_TOO_LARGE", rel, f"size {fsize} B >= {MAX_REPO_FILE_BYTES} B limit")
            )

        if _is_in_dir(rel, "archive-v1"):
            continue

        ext = p.suffix.lower()
        if ext == ".py":
            scanned_counts["py"] += 1
            violations.extend(scan_python_file(p, rel))
        elif ext in (".c", ".h", ".hip"):
            scanned_counts["c_h_hip"] += 1
            violations.extend(scan_c_or_hip_file(p, rel))
        elif ext == ".rs":
            scanned_counts["rs"] += 1
            violations.extend(scan_rust_file(p, rel))
        elif ext == ".json":
            scanned_counts["json"] += 1
            _, jv = scan_json_file(p, rel)
            violations.extend(jv)
        elif ext == ".md":
            scanned_counts["md"] += 1
            violations.extend(scan_markdown_file(p, rel))
        else:
            scanned_counts["other"] += 1

    violations.extend(check_archive_v1_bijection(repo_root))
    violations.extend(check_repo_configs_and_sloc(repo_root))

    # Receipt binding check on any evidence/*.json present
    evidence_dir = repo_root.joinpath("evidence")
    if evidence_dir.is_dir():
        for rec_path in sorted(evidence_dir.rglob("*.json")):
            violations.extend(verify_receipt_binding(repo_root, rec_path))

    tree_b3 = compute_canonical_tree_blake3(repo_root)
    return violations, {"scanned_counts": scanned_counts, "tree_blake3": tree_b3}


# ---------------------------------------------------------------------------
# Tier 2: Receipt Binding, x86/AMDGCN Disassembly, Clean-Build & Opposite-CCX Parity
# ---------------------------------------------------------------------------

def _blake3_file(path: Path) -> str:
    return blake3_hash(path.read_bytes()).hex()


def verify_receipt_binding(repo_root: Path, receipt_path: Path) -> List[Violation]:
    """Verify `(src_blake3, flags, bin_blake3)` bindings and required metadata in a receipt JSON."""
    rel = _rel_posix(receipt_path, repo_root)
    parsed, viols = scan_json_file(receipt_path, rel)
    if viols or not isinstance(parsed, dict):
        return viols

    out: List[Violation] = []
    # Check artifact bindings (support both single-object `src_path`/`bin_path` and `artifacts` list)
    bindings: List[Dict[str, Any]] = []
    if "artifacts" in parsed and isinstance(parsed["artifacts"], list):
        bindings.extend([b for b in parsed["artifacts"] if isinstance(b, dict)])
    if "src_blake3" in parsed or "bin_blake3" in parsed:
        bindings.append(parsed)

    for b in bindings:
        src_p = b.get("src_path")
        src_h = b.get("src_blake3")
        if isinstance(src_p, str) and isinstance(src_h, str):
            cand = Path(src_p) if Path(src_p).is_absolute() else repo_root.joinpath(src_p)
            if not cand.is_file():
                out.append(Violation("T2", "RECEIPT_SRC_MISSING", rel, f"bound source missing: {src_p}"))
            else:
                live = _blake3_file(cand)
                if live != src_h.lower():
                    out.append(
                        Violation("T2", "RECEIPT_SRC_MISMATCH", rel, f"{src_p}: receipt={src_h} live={live}")
                    )

        bin_p = b.get("bin_path")
        bin_h = b.get("bin_blake3")
        if isinstance(bin_p, str) and isinstance(bin_h, str):
            cand = Path(bin_p) if Path(bin_p).is_absolute() else repo_root.joinpath(bin_p)
            if not cand.is_file():
                out.append(Violation("T2", "RECEIPT_BIN_MISMATCH", rel, f"bound binary missing: {bin_p}"))
            else:
                live = _blake3_file(cand)
                if live != bin_h.lower():
                    out.append(
                        Violation("T2", "RECEIPT_BIN_MISMATCH", rel, f"{bin_p}: stale/mismatched bin receipt={bin_h} live={live}")
                    )

        obj_p = b.get("obj_path")
        obj_h = b.get("obj_blake3")
        if isinstance(obj_p, str) and isinstance(obj_h, str):
            cand = Path(obj_p) if Path(obj_p).is_absolute() else repo_root.joinpath(obj_p)
            if not cand.is_file():
                out.append(Violation("T2", "RECEIPT_BIN_MISMATCH", rel, f"bound object missing: {obj_p}"))
            else:
                live = _blake3_file(cand)
                if live != obj_h.lower():
                    out.append(
                        Violation("T2", "RECEIPT_BIN_MISMATCH", rel, f"{obj_p}: stale .o/.obj receipt={obj_h} live={live}")
                    )

        if "flags" in b and not isinstance(b["flags"], (str, list)):
            out.append(Violation("T2", "RECEIPT_FLAGS_INVALID", rel, "flags field must be string or list"))

    return out


def _find_rocm_tool(name: str) -> Optional[Path]:
    hip = os.environ.get("HIP_PATH", r"C:\Program Files\AMD\ROCm\6.4")
    cand = Path(hip).joinpath("bin", name)
    if cand.is_file():
        return cand
    found = shutil.which(name)
    return Path(found) if found else None


# x86 FP instruction regexes: catch 100% of x87 and scalar/packed IEEE-754 FP arithmetic/compare/convert/FMA.
# Pure register/memory copy/zero idioms emitted by MSVC/LLVM/GCC -O2/-O3 for integer struct copies
# (movdqa/movdqu/movaps/movups/movss/movsd/pxor/xorps/por/pand) are allowed when 0 _fltused & 0 FP ops.
_X86_BANNED_MNEMONICS_RE = re.compile(
    r"^(?:"
    r"f(?:ld|st|add|sub|mul|div|ild|ist|xch|comp|ucom|nst|wait|sqrt|sin|cos|ptan|patan|yl2x|scale|prem|abs|chs|cmov|init|nclex|ldcw|stcw|stsw|n?save|rstor)\w*"
    r"|(?:v)?(?:add|sub|mul|div|sqrt|rsqrt|rcp|min|max|cmp|ucomi|comi|hadd|hsub|addsub|dp|round|blend)(?:ss|sd|ps|pd)"
    r"|(?:v)?cvt\w*(?:ss|sd|ps|pd|ph|bf16)\w*"
    r"|v?fm(?:add|sub|addsub|subadd)\w*"
    r"|v?fnm(?:add|sub)\w*"
    r")$"
)


def inspect_x86_object(obj_path: Path, rel_label: str) -> List[Violation]:
    """Disassemble x86 .o/.obj/.rlib and assert 0 _fltused and 0 x87/SSE/AVX/FMA FP instructions."""
    violations: List[Violation] = []
    objdump = _find_rocm_tool("llvm-objdump.exe")
    if objdump is None:
        return [Violation("T2", "TOOL_MISSING", rel_label, "llvm-objdump.exe not found")]

    # 1. Symbol table check for _fltused
    sym_res = subprocess.run(
        [str(objdump), "--syms", str(obj_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if sym_res.returncode != 0:
        violations.append(Violation("T2", "OBJDUMP_FAIL", rel_label, sym_res.stderr.strip()[:200]))
        return violations
    if "_fltused" in sym_res.stdout:
        violations.append(Violation("T2", "X86_FLTUSED_FOUND", rel_label, "_fltused symbol found in object"))

    # 2. Disassembly instruction check
    dis_res = subprocess.run(
        [str(objdump), "-d", "--no-show-raw-insn", str(obj_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if dis_res.returncode != 0:
        violations.append(Violation("T2", "OBJDUMP_FAIL", rel_label, dis_res.stderr.strip()[:200]))
        return violations

    ins_count = 0
    for line in dis_res.stdout.splitlines():
        m = re.match(r"^\s*[0-9a-fA-F]+:\s+([a-zA-Z][a-zA-Z0-9_]*)\b", line)
        if not m:
            continue
        ins_count += 1
        mnem = m.group(1).lower()
        if _X86_BANNED_MNEMONICS_RE.match(mnem):
            violations.append(Violation("T2", "X86_FP_OP_FOUND", rel_label, f"banned FP instruction: {line.strip()}"))
            if len(violations) >= 20:
                break

    if ins_count == 0:
        violations.append(Violation("T2", "OBJDUMP_EMPTY", rel_label, "disassembly contained 0 instructions"))
    return violations


# AMDGCN banned ISA patterns across EVERY kernel in unbundled .hsaco
_AMDGCN_BANNED_RE = re.compile(
    r"\b(?:"
    r"scratch_\w+|s_scratch_\w+"
    r"|\w*_bf16\w*"
    r"|v_fma\w*|v_rsq\w*|v_sqrt\w*|v_log\w*|v_exp\w*"
    r"|v_cmp_\w*_f(?:16|32|64)\w*"
    r"|v_\w+_f(?:16|32|64)\b"
    r"|v_rcp_\w*|v_cvt_\w*_f\w*|v_div_\w*"
    r")\b"
)

# Per-symbol VGPR caps (default <= 96; explicit heavy-kernel whitelist <= 192)
AMDGCN_VGPR_CAP_WHITELIST: Dict[str, int] = {
    "bb3_egraph_saturate": 192,
    "bb3_wmma_forward": 192,
}
AMDGCN_DEFAULT_VGPR_CAP: int = 96


def inspect_hsaco_file(hsaco_path: Path, rel_label: str) -> List[Violation]:
    """Unbundle __CLANG_OFFLOAD_BUNDLE__ (if bundled), inspect EVERY kernel YAML notes + ISA."""
    violations: List[Violation] = []
    readobj = _find_rocm_tool("llvm-readobj.exe")
    objdump = _find_rocm_tool("llvm-objdump.exe")
    bundler = _find_rocm_tool("clang-offload-bundler.exe")
    if readobj is None or objdump is None:
        return [Violation("T2", "TOOL_MISSING", rel_label, "ROCm llvm-readobj/llvm-objdump missing")]

    try:
        import yaml  # type: ignore
    except Exception as exc:
        return [Violation("T2", "TOOL_MISSING", rel_label, f"PyYAML required for AMDGCN notes check: {exc}")]

    raw_bytes = hsaco_path.read_bytes()
    with tempfile.TemporaryDirectory() as td:
        elf_path = hsaco_path
        if raw_bytes.startswith(b"__CLANG_OFFLOAD_BUNDLE__"):
            if bundler is None:
                return [Violation("T2", "TOOL_MISSING", rel_label, "clang-offload-bundler.exe missing")]
            out_elf = Path(td).joinpath("gfx1100.elf")
            unb = subprocess.run(
                [
                    str(bundler),
                    "-unbundle",
                    "-type=o",
                    "-targets=hipv4-amdgcn-amd-amdhsa--gfx1100",
                    f"-input={hsaco_path}",
                    f"-output={out_elf}",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if unb.returncode != 0 or not out_elf.is_file() or out_elf.stat().st_size == 0:
                return [Violation("T2", "HSACO_UNBUNDLE_FAIL", rel_label, unb.stderr.strip()[:200])]
            elf_path = out_elf

        # 1. Inspect YAML notes across EVERY kernel symbol kernels[0..]
        notes_res = subprocess.run(
            [str(readobj), "--notes", str(elf_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if notes_res.returncode != 0:
            return [Violation("T2", "HSACO_READOBJ_FAIL", rel_label, notes_res.stderr.strip()[:200])]

        yaml_blocks = re.findall(r"---\n(.*?)\n\.\.\.", notes_res.stdout, flags=re.DOTALL)
        kernels_checked = 0
        for blk in yaml_blocks:
            doc = yaml.safe_load(blk)
            if not isinstance(doc, dict):
                continue
            kernels = doc.get("amdhsa.kernels")
            if not isinstance(kernels, list):
                continue
            for k in kernels:
                if not isinstance(k, dict):
                    continue
                kernels_checked += 1
                kname = str(k.get(".name", "<unnamed>"))
                priv = int(k.get(".private_segment_fixed_size", -1))
                dyn = bool(k.get(".uses_dynamic_stack", True))
                wf = int(k.get(".wavefront_size", 0))
                lds = int(k.get(".group_segment_fixed_size", 999999))
                vgpr = int(k.get(".vgpr_count", 999999))
                cap = AMDGCN_VGPR_CAP_WHITELIST.get(kname, AMDGCN_DEFAULT_VGPR_CAP)
                if priv != 0:
                    violations.append(Violation("T2", "GPU_SPILL_NONZERO", rel_label, f"{kname}: private_segment={priv}"))
                if dyn:
                    violations.append(Violation("T2", "GPU_DYN_STACK", rel_label, f"{kname}: uses_dynamic_stack=true"))
                if wf != 32:
                    violations.append(Violation("T2", "GPU_WAVEFRONT_BAD", rel_label, f"{kname}: wavefront_size={wf} != 32"))
                if lds > 32768:
                    violations.append(Violation("T2", "GPU_LDS_EXCEEDED", rel_label, f"{kname}: lds={lds} > 32768"))
                if vgpr > cap:
                    violations.append(Violation("T2", "GPU_VGPR_EXCEEDED", rel_label, f"{kname}: vgpr={vgpr} > {cap}"))

        if kernels_checked == 0:
            violations.append(Violation("T2", "HSACO_ZERO_KERNELS", rel_label, "0 kernels found in AMDGCN YAML notes"))

        # 2. Disassemble every kernel & ban scratch/FP/BF16/transcendentals
        dis_res = subprocess.run(
            [str(objdump), "-d", str(elf_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if dis_res.returncode != 0:
            violations.append(Violation("T2", "HSACO_OBJDUMP_FAIL", rel_label, dis_res.stderr.strip()[:200]))
        else:
            for lineno, line in enumerate(dis_res.stdout.splitlines(), start=1):
                m = _AMDGCN_BANNED_RE.search(line)
                if m:
                    violations.append(
                        Violation("T2", "GPU_BANNED_ISA", rel_label, f"line {lineno}: {m.group(0)} in {line.strip()}")
                    )
                    if len(violations) >= 30:
                        break
    return violations


def discover_l3_ccx_masks() -> List[int]:
    """Dynamically discover distinct L3 cache affinity masks via Win32 GetLogicalProcessorInformationEx."""
    if os.name != "nt":
        return [0x1, 0x2]
    kernel32 = ctypes.windll.kernel32
    RELATION_CACHE = 2
    buf_len = ctypes.c_uint32(0)
    kernel32.GetLogicalProcessorInformationEx(RELATION_CACHE, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return [0x00FF, 0xFF00]
    buf = ctypes.create_string_buffer(buf_len.value)
    ok = kernel32.GetLogicalProcessorInformationEx(RELATION_CACHE, buf, ctypes.byref(buf_len))
    if not ok:
        return [0x00FF, 0xFF00]
    raw = buf.raw[: buf_len.value]
    masks: List[int] = []
    off = 0
    while off + 8 <= len(raw):
        rel = int.from_bytes(raw[off : off + 4], "little")
        size = int.from_bytes(raw[off + 4 : off + 8], "little")
        if size == 0 or off + size > len(raw):
            break
        if rel == RELATION_CACHE and size >= 48:
            level = raw[off + 8]
            # CACHE_RELATIONSHIP: Level(u8)@8, Associativity(u8)@9, LineSize(u16)@10,
            # CacheSize(u32)@12, Type(u32)@16, Reserved[18]@20, GroupCount(u16)@38, GroupMask(KAFFINITY u64)@40
            if level == 3:
                mask = int.from_bytes(raw[off + 40 : off + 48], "little")
                if mask != 0 and mask not in masks:
                    masks.append(mask)
        off += size
    return masks if len(masks) >= 2 else [0x00FF, 0xFF00]


def run_opposite_ccx_parity(
    bin_a: Path,
    bin_b: Path,
    slab_path: Path,
    cas_dir: Optional[Path] = None,
) -> Tuple[bool, str]:
    """Run two verifier binaries with a fresh 128-bit CSPRNG --nonce on distinct L3 CCX masks."""
    nonce_hex = os.urandom(16).hex()
    ccx_masks = discover_l3_ccx_masks()
    mask_a = ccx_masks[0]
    mask_b = ccx_masks[1] if len(ccx_masks) >= 2 else ccx_masks[0]

    def _run_pinned(binary: Path, affinity_mask: int) -> Tuple[int, str, str]:
        cmd = [str(binary), "verify", str(slab_path), "--nonce", nonce_hex]
        if cas_dir is not None:
            cmd.extend(["--cas", str(cas_dir)])
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if os.name == "nt":
            try:
                ctypes.windll.kernel32.SetProcessAffinityMask(
                    ctypes.c_void_p(int(proc._handle)), ctypes.c_size_t(affinity_mask)
                )
            except Exception:
                pass
        out, err = proc.communicate(timeout=120)
        return (proc.returncode, out.strip(), err.strip())

    rc_a, out_a, err_a = _run_pinned(bin_a, mask_a)
    rc_b, out_b, err_b = _run_pinned(bin_b, mask_b)
    if rc_a != rc_b or out_a != out_b:
        return (
            False,
            f"CCX parity mismatch (nonce={nonce_hex}, masks=0x{mask_a:x}/0x{mask_b:x}): "
            f"A=({rc_a}, {out_a!r}, {err_a!r}) vs B=({rc_b}, {out_b!r}, {err_b!r})",
        )
    return (True, f"CCX parity PASS (nonce={nonce_hex}, masks=0x{mask_a:x}/0x{mask_b:x}, out={out_a!r})")


def run_tier2(repo_root: Path, phase: str) -> Tuple[List[Violation], Dict[str, Any]]:
    """Tier 2: Hermetic clean-build, x86/AMDGCN ISA checks & live opposite-CCX R_N parity."""
    violations: List[Violation] = []
    info: Dict[str, Any] = {"phase": phase, "checked_objects": 0, "checked_hsacos": 0, "ccx_parity_runs": 0}
    p_ord = PHASE_ORDER[phase]
    if p_ord < PHASE_ORDER["1c"]:
        return violations, info

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        c99_o2_exe: Optional[Path] = None
        rust_cli_exe: Optional[Path] = None

        # 1. C99 Checker A clean-build & .o ISA inspection
        c_src = repo_root.joinpath("check", "siv3_check.c")
        if not c_src.is_file():
            violations.append(Violation("T2", "MISSING_CHECKER_A", "check/siv3_check.c", "required in phase >= 1c"))
        else:
            gcc = shutil.which("gcc")
            if gcc is None:
                violations.append(Violation("T2", "TOOL_MISSING", "gcc", "MinGW gcc not found"))
            else:
                for opt in ("-O1", "-O2"):
                    obj_p = td_p.joinpath(f"siv3_check_{opt[1:]}.o")
                    exe_p = td_p.joinpath(f"siv3_check_{opt[1:]}.exe")
                    c_res = subprocess.run(
                        [
                            gcc,
                            opt,
                            "-std=c99",
                            "-Wall",
                            "-Wextra",
                            "-Werror",
                            "-D__USE_MINGW_ANSI_STDIO=1",
                            "-c",
                            str(c_src),
                            "-o",
                            str(obj_p),
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    if c_res.returncode != 0:
                        violations.append(Violation("T2", "C99_BUILD_FAIL", f"gcc {opt}", c_res.stderr.strip()[:300]))
                    else:
                        info["checked_objects"] += 1
                        violations.extend(inspect_x86_object(obj_p, f"check/siv3_check.c ({opt})"))
                        l_res = subprocess.run(
                            [gcc, opt, "-static", str(obj_p), "-o", str(exe_p)],
                            capture_output=True,
                            text=True,
                            check=False,
                        )
                        if l_res.returncode != 0:
                            violations.append(Violation("T2", "C99_LINK_FAIL", f"gcc {opt}", l_res.stderr.strip()[:300]))
                        elif opt == "-O2":
                            c99_o2_exe = exe_p

        # 2. Rust Checker B workspace hermetic clean-build & .rlib ISA inspection
        cargo = shutil.which("cargo")
        kernel_toml = repo_root.joinpath("crates", "siv3-kernel", "Cargo.toml")
        if not kernel_toml.is_file():
            violations.append(Violation("T2", "MISSING_CHECKER_B", "crates/siv3-kernel/Cargo.toml", "required in phase >= 1c"))
        elif cargo is None:
            violations.append(Violation("T2", "TOOL_MISSING", "cargo", "cargo not found"))
        else:
            rust_td = td_p.joinpath("cargo_scratch")
            env = dict(os.environ)
            env["CARGO_TARGET_DIR"] = str(rust_td)
            b_res = subprocess.run(
                [cargo, "build", "--release", "--workspace"],
                cwd=str(repo_root),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if b_res.returncode != 0:
                violations.append(Violation("T2", "RUST_BUILD_FAIL", "crates/", b_res.stderr.strip()[:300]))
            else:
                rel_dir = rust_td.joinpath("release")
                deps_dir = rel_dir.joinpath("deps")
                build_dir = rel_dir.joinpath("build")
                for crate_prefix in ("libsiv3_kernel", "libsiv3_wire", "libsiv3_cli"):
                    rlibs = sorted(deps_dir.glob(f"{crate_prefix}*.rlib")) if deps_dir.is_dir() else []
                    if not rlibs and rel_dir.is_dir():
                        rlibs = sorted(rel_dir.glob(f"{crate_prefix}*.rlib"))
                    if not rlibs and build_dir.is_dir():
                        rlibs = sorted(build_dir.rglob(f"{crate_prefix}*.rlib"))
                    if not rlibs and crate_prefix == "libsiv3_kernel":
                        violations.append(Violation("T2", "RUST_RLIB_MISSING", crate_prefix, "0 matching .rlib found"))
                    for rl in rlibs:
                        info["checked_objects"] += 1
                        violations.extend(inspect_x86_object(rl, rl.name))
                cand_cli = rust_td.joinpath("release", "siv3.exe")
                if cand_cli.is_file():
                    rust_cli_exe = cand_cli

        # 2b. Live Opposite-CCX CSPRNG --nonce R_N Parity Run
        if c99_o2_exe is not None and rust_cli_exe is not None:
            golden_dir = repo_root.joinpath("units", "golden")
            sample_slabs = [golden_dir.joinpath("G001.slab"), golden_dir.joinpath("G049.slab")]
            for slab_p in sample_slabs:
                if slab_p.is_file():
                    ok_p, msg_p = run_opposite_ccx_parity(c99_o2_exe, rust_cli_exe, slab_p)
                    info["ccx_parity_runs"] += 1
                    if not ok_p:
                        violations.append(Violation("T2", "CCX_PARITY_MISMATCH", slab_p.name, msg_p))
        else:
            violations.append(
                Violation("T2", "CCX_PARITY_SKIPPED", "Tier 2", "both C99 and Rust CLI binaries required for live CCX parity")
            )

    if info["checked_objects"] == 0:
        violations.append(Violation("T2", "ZERO_OBJECTS_CHECKED", "Tier 2", "non-empty target assertion failed"))

    # 3. AMDGCN .hsaco inspection (active for phase >= 2b)
    if p_ord >= PHASE_ORDER["2b"]:
        hsaco_dirs = [Path(r"E:\math-big-bang-v2\hsaco"), repo_root.joinpath("kernels")]
        hsacos: List[Path] = []
        for d in hsaco_dirs:
            if d.is_dir():
                hsacos.extend(sorted(d.rglob("*.hsaco")))
        if not hsacos:
            violations.append(Violation("T2", "ZERO_HSACO_FOUND", "kernels/", "phase >= 2b requires >= 1 .hsaco"))
        for hs in hsacos:
            info["checked_hsacos"] += 1
            violations.extend(inspect_hsaco_file(hs, hs.name))

    if p_ord >= PHASE_ORDER["3a"]:
        wmma_hsaco = Path(r"E:\math-big-bang-v2\hsaco\bb3_wmma_int8.hsaco")
        if not wmma_hsaco.is_file():
            violations.append(Violation("T2", "WMMA_HSACO_MISSING", str(wmma_hsaco), "phase >= 3a requires bb3_wmma_int8.hsaco"))
        else:
            violations.extend(inspect_wmma_hsaco_gate(wmma_hsaco, wmma_hsaco.name))

    if p_ord >= PHASE_ORDER["3b"]:
        cub_c99 = Path(r"E:\math-big-bang-v2\bin\c99_b\siv3_cubical_gcc_o2.exe")
        cub_rs = Path(r"E:\math-big-bang-v2\cargo-target-cubical\release\siv3-cubical.exe")
        cub_rlib = Path(r"E:\math-big-bang-v2\cargo-target-cubical\release\libsiv3_cubical.rlib")
        if not cub_c99.is_file():
            violations.append(Violation("T2", "CUBICAL_C99_MISSING", str(cub_c99), "phase >= 3b requires C99 cubical checker"))
        if not cub_rs.is_file():
            violations.append(Violation("T2", "CUBICAL_RUST_MISSING", str(cub_rs), "phase >= 3b requires Rust cubical checker"))
        if not cub_rlib.is_file():
            violations.append(Violation("T2", "CUBICAL_RLIB_MISSING", str(cub_rlib), "phase >= 3b requires libsiv3_cubical.rlib"))
        else:
            info["checked_objects"] += 1
            violations.extend(inspect_x86_object(cub_rlib, cub_rlib.name))
        if cub_c99.is_file() and cub_rs.is_file():
            cub_dir = Path(r"E:\math-big-bang-v2\cubical_slabs")
            for sname in ("CB01.slab", "CB21.slab", "module_a_consistency_k1.slab"):
                sp = cub_dir.joinpath(sname)
                if not sp.is_file():
                    violations.append(Violation("T2", "CUBICAL_SLAB_MISSING", str(sp), "required for phase >= 3b CCX parity"))
                else:
                    ok_c, msg_c = run_opposite_ccx_parity(cub_c99, cub_rs, sp)
                    info["ccx_parity_runs"] += 1
                    if not ok_c:
                        violations.append(Violation("T2", "CUBICAL_CCX_PARITY_MISMATCH", sname, msg_c))

    return violations, info


def inspect_wmma_hsaco_gate(hsaco_path: Path, rel_label: str) -> List[Violation]:
    """Verify Phase-3A WMMA .hsaco contains genuine v_wmma_i32_16x16x16_iu8 ops and <= 96 VGPRs."""
    violations: List[Violation] = []
    readobj = _find_rocm_tool("llvm-readobj.exe")
    objdump = _find_rocm_tool("llvm-objdump.exe")
    bundler = _find_rocm_tool("clang-offload-bundler.exe")
    if readobj is None or objdump is None:
        return [Violation("T2", "TOOL_MISSING", rel_label, "ROCm llvm-readobj/llvm-objdump missing")]
    try:
        import yaml  # type: ignore
    except Exception as exc:
        return [Violation("T2", "TOOL_MISSING", rel_label, f"PyYAML required: {exc}")]

    raw_bytes = hsaco_path.read_bytes()
    with tempfile.TemporaryDirectory() as td:
        elf_path = hsaco_path
        if raw_bytes.startswith(b"__CLANG_OFFLOAD_BUNDLE__"):
            if bundler is None:
                return [Violation("T2", "TOOL_MISSING", rel_label, "clang-offload-bundler.exe missing")]
            out_elf = Path(td).joinpath("gfx1100.elf")
            unb = subprocess.run(
                [
                    str(bundler),
                    "-unbundle",
                    "-type=o",
                    "-targets=hipv4-amdgcn-amd-amdhsa--gfx1100",
                    f"-input={hsaco_path}",
                    f"-output={out_elf}",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if unb.returncode != 0 or not out_elf.is_file():
                return [Violation("T2", "HSACO_UNBUNDLE_FAIL", rel_label, unb.stderr.strip()[:200])]
            elf_path = out_elf

        notes_res = subprocess.run([str(readobj), "--notes", str(elf_path)], capture_output=True, text=True, check=False)
        if notes_res.returncode == 0:
            for blk in re.findall(r"---\n(.*?)\n\.\.\.", notes_res.stdout, flags=re.DOTALL):
                doc = yaml.safe_load(blk)
                if not isinstance(doc, dict):
                    continue
                for k in doc.get("amdhsa.kernels", []):
                    if not isinstance(k, dict):
                        continue
                    kname = str(k.get(".name", "<unnamed>"))
                    vgpr = int(k.get(".vgpr_count", 999999))
                    if vgpr > AMDGCN_DEFAULT_VGPR_CAP:
                        violations.append(
                            Violation("T2", "WMMA_VGPR_EXCEEDED", rel_label, f"{kname}: vgpr={vgpr} > {AMDGCN_DEFAULT_VGPR_CAP}")
                        )

        dis_res = subprocess.run([str(objdump), "-d", str(elf_path)], capture_output=True, text=True, check=False)
        if dis_res.returncode != 0:
            violations.append(Violation("T2", "HSACO_OBJDUMP_FAIL", rel_label, dis_res.stderr.strip()[:200]))
        elif "v_wmma_i32_16x16x16_iu8" not in dis_res.stdout:
            violations.append(Violation("T2", "WMMA_INSN_MISSING", rel_label, "missing v_wmma_i32_16x16x16_iu8 in disassembly"))
    return violations


# ---------------------------------------------------------------------------
# Tier 3 & Tier 4: CLI/Fault/Rollback & Reproducible Benchmark / Phase Gates
# ---------------------------------------------------------------------------

def run_tier3(repo_root: Path, phase: str) -> Tuple[List[Violation], Dict[str, Any]]:
    """Tier 3: Execute CLI inspect/cas-check, fault injection, WAL crash & Atlas rollback tests."""
    violations: List[Violation] = []
    info: Dict[str, Any] = {"phase": phase, "checks_run": []}
    p_ord = PHASE_ORDER[phase]
    if p_ord < PHASE_ORDER["1c"]:
        return violations, info

    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    required_1c = [
        "tests/test_fault_inject_rn.py",
        "crates/siv3-wire/tests/crash_wal_cas.rs",
        "crates/siv3-wire/tests/test_crdt_tripwire.rs",
    ]
    for rel in required_1c:
        if not repo_root.joinpath(rel).is_file():
            violations.append(Violation("T3", "MISSING_T3_SUITE", rel, f"required for phase {phase}"))

    fault_py = repo_root.joinpath("tests", "test_fault_inject_rn.py")
    if fault_py.is_file():
        res = subprocess.run([sys.executable, str(fault_py)], cwd=str(repo_root), env=env, capture_output=True, text=True, check=False)
        info["checks_run"].append("tests/test_fault_inject_rn.py")
        if res.returncode != 0:
            violations.append(Violation("T3", "T3_FAULT_TEST_FAIL", "tests/test_fault_inject_rn.py", (res.stderr or res.stdout).strip()[:300]))

    cargo = shutil.which("cargo")
    if cargo and repo_root.joinpath("crates", "siv3-wire", "tests", "crash_wal_cas.rs").is_file():
        res = subprocess.run([cargo, "test", "--workspace"], cwd=str(repo_root), env=env, capture_output=True, text=True, check=False)
        info["checks_run"].append("cargo test --workspace")
        if res.returncode != 0:
            violations.append(Violation("T3", "T3_CARGO_TEST_FAIL", "crates/", (res.stderr or res.stdout).strip()[:300]))

    if p_ord >= PHASE_ORDER["2b"]:
        for rel in (
            "tests/test_gpu_replay_v3.py",
            "tests/test_atlas_rollback.py",
            "tests/oracles/oracle_part_b.py",
            "atlas/posthoc_tags.py",
        ):
            if not repo_root.joinpath(rel).is_file():
                violations.append(Violation("T3", "MISSING_T3_SUITE", rel, f"required for phase {phase}"))
        gpu_test = repo_root.joinpath("tests", "test_gpu_replay_v3.py")
        if gpu_test.is_file():
            res = subprocess.run(
                [sys.executable, str(gpu_test), "--check-only"],
                cwd=str(repo_root),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            info["checks_run"].append("tests/test_gpu_replay_v3.py --check-only")
            if res.returncode != 0:
                violations.append(Violation("T3", "T3_GPU_REPLAY_FAIL", "tests/test_gpu_replay_v3.py", (res.stderr or res.stdout).strip()[:300]))

    if p_ord >= PHASE_ORDER["3a"]:
        wmma_test = repo_root.joinpath("tests", "test_wmma_int8_3a.py")
        if not wmma_test.is_file():
            violations.append(Violation("T3", "MISSING_T3_SUITE", "tests/test_wmma_int8_3a.py", f"required for phase {phase}"))
        else:
            res = subprocess.run(
                [sys.executable, str(wmma_test), "--check-only"],
                cwd=str(repo_root),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            info["checks_run"].append("tests/test_wmma_int8_3a.py --check-only")
            if res.returncode != 0:
                violations.append(
                    Violation("T3", "T3_WMMA_3A_FAIL", "tests/test_wmma_int8_3a.py", (res.stderr or res.stdout).strip()[:300])
                )

    if p_ord >= PHASE_ORDER["3c"]:
        for rel in (
            "tests/test_3c_cegis.py",
            "tests/test_3c_foundry.py",
            "tests/oracles/oracle_3c_cegis.py",
            "tests/oracles/oracle_3c_foundry.py",
            "tests/oracles/oracle_rh_dball.py",
            "tests/oracles/oracle_pvsnp.py",
        ):
            if not repo_root.joinpath(rel).is_file():
                violations.append(Violation("T3", "MISSING_T3_SUITE", rel, f"required for phase {phase}"))
        for script_rel, err_code in (
            ("tests/test_3c_cegis.py", "T3_3C_CEGIS_FAIL"),
            ("tests/test_3c_foundry.py", "T3_3C_FOUNDRY_FAIL"),
        ):
            sp = repo_root.joinpath(script_rel)
            if sp.is_file():
                res = subprocess.run(
                    [sys.executable, str(sp), "--check-only"],
                    cwd=str(repo_root),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                info["checks_run"].append(f"{script_rel} --check-only")
                if res.returncode != 0:
                    violations.append(Violation("T3", err_code, script_rel, (res.stderr or res.stdout).strip()[:300]))

    return violations, info


def validate_mweights_binary(path: Path, rel_label: str) -> List[Violation]:
    """Validate Phase-3A .mweights INT8_Q16 binary schema (zero floats, scale_q16 > 0, exact byte length)."""
    violations: List[Violation] = []
    data = path.read_bytes()
    # Header: magic "MWT3\x01\x00\x00\x00" (8B) | tensor_count:u32 | flags:u32 | payload_bytes:u64 | header_pad[40]
    if len(data) < 64:
        return [Violation("T4", "MWEIGHTS_SHORT", rel_label, f"len {len(data)} < 64 B header")]
    if data[:8] != b"MWT3\x01\x00\x00\x00":
        violations.append(Violation("T4", "MWEIGHTS_MAGIC", rel_label, f"bad magic {data[:8]!r}"))
    tensor_count = int.from_bytes(data[8:12], "little")
    payload_bytes = int.from_bytes(data[16:24], "little")
    if tensor_count == 0:
        violations.append(Violation("T4", "MWEIGHTS_EMPTY", rel_label, "tensor_count == 0"))
    expected_min = 64 + tensor_count * 64 + payload_bytes
    if len(data) != expected_min:
        violations.append(
            Violation("T4", "MWEIGHTS_LEN_MISMATCH", rel_label, f"file len {len(data)} != expected {expected_min}")
        )
        return violations
    for idx in range(tensor_count):
        off = 64 + idx * 64
        scale_q16 = int.from_bytes(data[off : off + 4], "little")
        quant_fmt = data[off + 4]
        if scale_q16 == 0:
            violations.append(Violation("T4", "MWEIGHTS_ZERO_SCALE", rel_label, f"tensor[{idx}] scale_q16 == 0"))
        if quant_fmt != 1:  # 1 = INT8_Q16
            violations.append(Violation("T4", "MWEIGHTS_BAD_QUANT", rel_label, f"tensor[{idx}] quant_fmt={quant_fmt} != 1"))
    return violations


def verify_golden_manifest(repo_root: Path) -> Tuple[List[Violation], int]:
    """Verify >= 60 golden .slab fixtures, byte lengths, live content_merkle_root, and bijection."""
    violations: List[Violation] = []
    golden_dir = repo_root.joinpath("units", "golden")
    manifest_p = golden_dir.joinpath("MANIFEST.json")
    if not manifest_p.is_file():
        return violations, 0
    mdata, jv = scan_json_file(manifest_p, "units/golden/MANIFEST.json")
    violations.extend(jv)
    if not (isinstance(mdata, dict) and isinstance(mdata.get("fixtures"), list)):
        return violations, 0

    fixtures = mdata["fixtures"]
    if len(fixtures) < 60:
        violations.append(
            Violation("T4", "GOLDEN_COUNT_LOW", "units/golden/MANIFEST.json", f"{len(fixtures)} < 60 required goldens")
        )
    manifest_files: Set[str] = set()
    for fx in fixtures:
        fname = fx.get("file")
        if not isinstance(fname, str):
            violations.append(Violation("T4", "GOLDEN_BAD_ENTRY", "units/golden/MANIFEST.json", "missing file name"))
            continue
        manifest_files.add(fname)
        fp = golden_dir.joinpath(fname)
        if not fp.is_file():
            violations.append(Violation("T4", "GOLDEN_MISSING_FILE", f"units/golden/{fname}", "missing .slab"))
            continue
        raw = fp.read_bytes()
        if fx.get("byte_len") != len(raw):
            violations.append(
                Violation("T4", "GOLDEN_LEN_MISMATCH", f"units/golden/{fname}", f"manifest={fx.get('byte_len')} actual={len(raw)}")
            )
        if len(raw) < 64:
            violations.append(Violation("T4", "GOLDEN_MERKLE_MISMATCH", f"units/golden/{fname}", "file < 64 B"))
            continue
        zone_a_len = int.from_bytes(raw[24:28], "little")
        exp_zlen = fx.get("zone_a_len")
        if isinstance(exp_zlen, int) and zone_a_len != exp_zlen:
            violations.append(
                Violation("T4", "GOLDEN_MERKLE_MISMATCH", f"units/golden/{fname}", f"zone_a_len={zone_a_len} != manifest={exp_zlen}")
            )
        if zone_a_len > len(raw):
            violations.append(
                Violation("T4", "GOLDEN_MERKLE_MISMATCH", f"units/golden/{fname}", f"zone_a_len={zone_a_len} > file_len={len(raw)}")
            )
            continue
        live_merkle = blake3_derive_key("SLIR3:SLAB", raw[:zone_a_len]).hex()
        exp_merkle = fx.get("content_merkle_root")
        if not isinstance(exp_merkle, str) or live_merkle != exp_merkle.lower():
            violations.append(
                Violation("T4", "GOLDEN_MERKLE_MISMATCH", f"units/golden/{fname}", f"live={live_merkle} != manifest={exp_merkle}")
            )

    actual_slabs = {p.name for p in golden_dir.glob("*.slab")}
    for extra in sorted(actual_slabs - manifest_files):
        violations.append(Violation("T4", "GOLDEN_EXTRA_FILE", f"units/golden/{extra}", "not listed in MANIFEST.json"))

    # Cross-check SOUNDNESS_MATRIX.json 140/140 rule integrity & golden bijection if present
    mat_p = repo_root.joinpath("spec", "SOUNDNESS_MATRIX.json")
    if mat_p.is_file():
        mat, mjv = scan_json_file(mat_p, "spec/SOUNDNESS_MATRIX.json")
        violations.extend(mjv)
        if isinstance(mat, dict):
            rule_index = set(mat.get("spec_rule_index", []))
            goldens = mat.get("goldens", [])
            exploits = mat.get("exploits", [])
            mutants = mat.get("soundness_mutants", mat.get("mutants", []))
            if len(rule_index) < 140:
                violations.append(Violation("T4", "MATRIX_RULE_COUNT", "spec/SOUNDNESS_MATRIX.json", f"{len(rule_index)} < 140 rules"))
            if len(goldens) < 60:
                violations.append(Violation("T4", "MATRIX_GOLDEN_COUNT", "spec/SOUNDNESS_MATRIX.json", f"{len(goldens)} < 60 goldens"))
            if len(exploits) < 140:
                violations.append(Violation("T4", "MATRIX_EXPLOIT_COUNT", "spec/SOUNDNESS_MATRIX.json", f"{len(exploits)} < 140 exploits"))
            if len(mutants) < 25:
                violations.append(Violation("T4", "MATRIX_MUTANT_COUNT", "spec/SOUNDNESS_MATRIX.json", f"{len(mutants)} < 25 mutants"))
            covered: Set[str] = set()
            exploit_ids: Set[str] = set()
            for item in goldens + exploits:
                for rid in item.get("rule_ids", []):
                    if rid not in rule_index:
                        violations.append(Violation("T4", "MATRIX_DANGLING_RULE", "spec/SOUNDNESS_MATRIX.json", f"{item.get('id')}: unknown rule {rid}"))
                    covered.add(rid)
            for ex in exploits:
                eid = ex.get("id")
                if isinstance(eid, str):
                    exploit_ids.add(eid)
            missing_rules = sorted(rule_index - covered)
            if missing_rules:
                violations.append(Violation("T4", "MATRIX_UNCOVERED_RULES", "spec/SOUNDNESS_MATRIX.json", f"uncovered: {missing_rules[:10]}"))
            for mut in mutants:
                kby = mut.get("killed_by_exploit_ids", mut.get("killed_by", []))
                if not kby or any(eid not in exploit_ids for eid in kby):
                    violations.append(Violation("T4", "MATRIX_BAD_MUTANT", "spec/SOUNDNESS_MATRIX.json", f"mutant {mut.get('id')} bad killed_by"))
            mat_gids = [g.get("id") for g in goldens]
            man_gids = [f.get("id") for f in fixtures]
            if mat_gids != man_gids:
                violations.append(Violation("T4", "MATRIX_GOLDEN_MISMATCH", "units/golden/MANIFEST.json", "golden IDs do not match SOUNDNESS_MATRIX.json"))

    return violations, len(fixtures)


def verify_blake3_vectors(repo_root: Path) -> Tuple[List[Violation], int]:
    """Validate units/blake3_vectors.json manifest shape, vectors, and required lengths."""
    violations: List[Violation] = []
    verified = 0
    vec_path = repo_root.joinpath("units", "blake3_vectors.json")
    if not vec_path.is_file():
        return violations, 0
    vdata, jv = scan_json_file(vec_path, "units/blake3_vectors.json")
    violations.extend(jv)
    required_lens = {0, 1, 64, 65, 1024, 1025, 2048, 2049, 102400}
    seen_lens: Set[int] = set()
    if (
        not isinstance(vdata, dict)
        or not isinstance(vdata.get("key"), str)
        or not isinstance(vdata.get("context_string"), str)
        or not isinstance(vdata.get("cases"), list)
        or len(vdata["cases"]) == 0
    ):
        violations.append(
            Violation(
                "T4",
                "BLAKE3_VECTOR_MALFORMED",
                "units/blake3_vectors.json",
                "manifest must be a JSON object with str key, str context_string, and non-empty list cases",
            )
        )
    else:
        key_b = vdata["key"].encode("utf-8")
        ctx_s = vdata["context_string"]
        for idx, case in enumerate(vdata["cases"]):
            if (
                not isinstance(case, dict)
                or type(case.get("input_len")) is not int
                or int(case["input_len"]) < 0
                or not isinstance(case.get("hash"), str)
                or not isinstance(case.get("keyed_hash"), str)
                or not isinstance(case.get("derive_key"), str)
            ):
                violations.append(
                    Violation(
                        "T4",
                        "BLAKE3_VECTOR_MALFORMED",
                        "units/blake3_vectors.json",
                        f"case[{idx}] must have non-negative int input_len and str hash/keyed_hash/derive_key",
                    )
                )
                continue
            ilen = int(case["input_len"])
            seen_lens.add(ilen)
            inp = bytes(i % 251 for i in range(ilen))
            if blake3_hash(inp).hex() != case["hash"]:
                violations.append(Violation("T4", "BLAKE3_VECTOR_FAIL", "units/blake3_vectors.json", f"hash len={ilen}"))
            if blake3_keyed_hash(key_b, inp).hex() != case["keyed_hash"]:
                violations.append(Violation("T4", "BLAKE3_VECTOR_FAIL", "units/blake3_vectors.json", f"keyed len={ilen}"))
            if blake3_derive_key(ctx_s, inp).hex() != case["derive_key"]:
                violations.append(Violation("T4", "BLAKE3_VECTOR_FAIL", "units/blake3_vectors.json", f"derive len={ilen}"))
            verified += 1
    if not required_lens.issubset(seen_lens):
        violations.append(
            Violation(
                "T4",
                "BLAKE3_VECTOR_INCOMPLETE",
                "units/blake3_vectors.json",
                f"missing lens {sorted(required_lens - seen_lens)}",
            )
        )
    return violations, verified


def run_tier4(repo_root: Path, phase: str) -> Tuple[List[Violation], Dict[str, Any]]:
    """Tier 4: Non-empty phase deliverables, BLAKE3 vectors, >= 60 goldens, pre-registered bench seeds."""
    violations: List[Violation] = []
    info: Dict[str, Any] = {"phase": phase, "golden_count": 0, "blake3_vectors_verified": 0}
    p_ord = PHASE_ORDER[phase]

    # Phase 1A non-empty target assertions
    required_1a_files = [
        "spec/V3_MASTER_PLAN.md",
        "spec/SLIR-v3.md",
        "spec/2LTT-SILICON-A.md",
        "spec/ATLAS-v3.md",
        "spec/BENCH_V3_CONTRACT.md",
        "spec/SEMANTIC_ORACLE_GATE.md",
        "spec/SOUNDNESS_MATRIX.json",
        ".cargo/config.toml",
        "Cargo.toml",
        ".clang-format",
        "rustfmt.toml",
        "archive-v1/SHA256SUMS.json",
        "gpu_runtime.py",
        "tools/verify_axioms_bv.py",
        "verify_v3.py",
        "units/silvm_asm.py",
        "units/slir_v3.py",
        "units/builder_v3.py",
        "units/blake3_vectors.json",
        "units/golden/MANIFEST.json",
    ]
    for rel in required_1a_files:
        if not repo_root.joinpath(rel).is_file():
            violations.append(Violation("T4", "PHASE_1A_MISSING", rel, "required Step 1A deliverable missing"))

    # Verify official BLAKE3-256 test vectors live
    b3_viols, b3_cnt = verify_blake3_vectors(repo_root)
    violations.extend(b3_viols)
    info["blake3_vectors_verified"] = b3_cnt

    # Verify >= 60 golden .slab fixtures + live content_merkle_root + SOUNDNESS_MATRIX integrity
    g_viols, g_cnt = verify_golden_manifest(repo_root)
    violations.extend(g_viols)
    info["golden_count"] = g_cnt

    # Verify pre-registered E:\ bench corpus manifest & 5 deterministic seeds (if E:\ exists on host)
    bench_manifest = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
    if Path(r"E:\math-big-bang-v2").is_dir():
        if not bench_manifest.is_file():
            violations.append(
                Violation("T4", "BENCH_MANIFEST_MISSING", str(bench_manifest), "Step 1A must pin bench_corpus/MANIFEST.sha256")
            )
        else:
            txt = bench_manifest.read_text(encoding="utf-8")
            expected_seeds = [
                blake3_derive_key("BENCH_V3_ALPHA_SEED", i.to_bytes(8, "little")).hex()
                for i in range(5)
            ]
            for i, seed_hex in enumerate(expected_seeds):
                if seed_hex not in txt:
                    violations.append(
                        Violation("T4", "BENCH_SEED_MISSING", str(bench_manifest), f"seed[{i}] ({seed_hex}) not pinned")
                    )

    # Phase 1C+ required tools
    if p_ord >= PHASE_ORDER["1c"]:
        for rel in ("units/ref_oracle.py", "tools/meta_props.py", "tools/diff_fuzz_v3.py"):
            if not repo_root.joinpath(rel).is_file():
                violations.append(Violation("T4", "PHASE_1C_MISSING", rel, "required for phase >= 1c"))

    # Phase 2B+ clean-room Semantic Oracle & Part-B receipt freshness checks
    if p_ord >= PHASE_ORDER["2b"]:
        live_tree_b3 = compute_canonical_tree_blake3(repo_root)
        live_man_sha = _sha256_file(bench_manifest) if bench_manifest.is_file() else ""
        part_b_receipts = (
            "evidence/step2b_gpu_replay.json",
            "evidence/step2b_atlas_rollback.json",
            "evidence/bench_part_b.json",
            "evidence/oracle_part_b.json",
        )
        part_b_sealed_trees: Set[str] = set()
        for rel in part_b_receipts:
            rp = repo_root.joinpath(rel)
            if not rp.is_file():
                violations.append(Violation("T4", "PHASE_2B_RECEIPT_MISSING", rel, f"required for phase {phase}"))
                continue
            rdata, rjv = scan_json_file(rp, rel)
            violations.extend(rjv)
            if not isinstance(rdata, dict):
                violations.append(Violation("T4", "PHASE_2B_RECEIPT_INVALID", rel, "root must be JSON object"))
                continue
            rec_tree = rdata.get("tree_blake3")
            if not isinstance(rec_tree, str) or len(rec_tree) != 64 or any(c not in "0123456789abcdefABCDEF" for c in rec_tree):
                violations.append(
                    Violation("T4", "RECEIPT_TREE_STALE", rel, f"invalid tree_blake3={rec_tree!r}")
                )
            else:
                part_b_sealed_trees.add(rec_tree.lower())
                if phase == "2b" and rec_tree.lower() != live_tree_b3:
                    violations.append(
                        Violation("T4", "RECEIPT_TREE_STALE", rel, f"receipt={rec_tree} live={live_tree_b3}")
                    )
            if live_man_sha:
                rec_man = rdata.get("manifest_sha256")
                if not isinstance(rec_man, str) or rec_man.lower() != live_man_sha:
                    violations.append(
                        Violation("T4", "RECEIPT_MANIFEST_STALE", rel, f"receipt={rec_man} live={live_man_sha}")
                    )
            if rel == "evidence/oracle_part_b.json":
                if rdata.get("verdict") != "PASS":
                    violations.append(Violation("T4", "ORACLE_PART_B_FAIL", rel, f"verdict={rdata.get('verdict')}"))
                m_tested = rdata.get("mutants_tested")
                m_killed = rdata.get("mutants_killed")
                if m_tested != 5 or m_killed != 5:
                    violations.append(
                        Violation("T4", "ORACLE_PART_B_MUTANTS", rel, f"mutants_killed={m_killed}/{m_tested} != 5/5")
                    )
                muts = rdata.get("mutants", [])
                killed_ids = {
                    str(m.get("id"))
                    for m in (muts if isinstance(muts, list) else [])
                    if isinstance(m, dict) and m.get("killed") is True
                }
                req_sm = {"SM-09", "SM-10", "SM-11", "SM-12", "SM-13"}
                if not req_sm.issubset(killed_ids):
                    violations.append(
                        Violation(
                            "T4",
                            "ORACLE_PART_B_MUTANTS",
                            rel,
                            f"missing killed SM IDs: {sorted(req_sm - killed_ids)}",
                        )
                    )
                av_cnt = rdata.get("anti_vacuity_proofs_verified")
                if not isinstance(av_cnt, int) or av_cnt < 8:
                    violations.append(
                        Violation("T4", "ORACLE_PART_B_ANTIVAC", rel, f"anti_vacuity_proofs_verified={av_cnt} < 8")
                    )
        if len(part_b_sealed_trees) > 1:
            violations.append(
                Violation("T4", "PHASE_2B_RECEIPT_TREE_DIVERGENCE", "evidence/", f"Part-B sealed trees diverged: {sorted(part_b_sealed_trees)}")
            )

    # Phase 3A+ deliverables, .mweights binary validation & receipt freshness
    if p_ord >= PHASE_ORDER["3a"]:
        for rel in (
            "spec/AI_PIPELINE.md",
            "spec/SELFPLAY_3A.md",
            "kernels/bb3_wmma_int8.hip",
            "proposers/wmma_proposer.py",
            "proposers/train/lakatos_selfplay.py",
            "tests/test_wmma_int8_3a.py",
        ):
            if not repo_root.joinpath(rel).is_file():
                violations.append(Violation("T4", "PHASE_3A_MISSING", rel, f"required for phase {phase}"))

        w_dir = Path(r"E:\math-big-bang-v2\train_out")
        if not w_dir.is_dir():
            violations.append(Violation("T4", "MWEIGHTS_MISSING", str(w_dir), "phase >= 3a requires train_out directory"))
        else:
            mweights = sorted(w_dir.rglob("*.mweights"))
            if len(mweights) < 2:
                violations.append(
                    Violation("T4", "MWEIGHTS_MISSING", str(w_dir), f"phase >= 3a requires >= 2 .mweights, found {len(mweights)}")
                )
            for mw in mweights:
                violations.extend(validate_mweights_binary(mw, mw.name))
                mw_raw = mw.read_bytes()
                if len(mw_raw) >= 32:
                    t_params = int.from_bytes(mw_raw[24:32], "little")
                    if t_params < 2_000_000:
                        violations.append(
                            Violation("T4", "MWEIGHTS_PARAMS_LOW", mw.name, f"total_params={t_params} < 2,000,000")
                        )

        rec_rel = "evidence/step3a_wmma_selfplay.json"
        rec_p = repo_root.joinpath(rec_rel)
        if not rec_p.is_file():
            violations.append(Violation("T4", "PHASE_3A_RECEIPT_MISSING", rec_rel, f"required for phase {phase}"))
        else:
            rdata, rjv = scan_json_file(rec_p, rec_rel)
            violations.extend(rjv)
            if not isinstance(rdata, dict):
                violations.append(Violation("T4", "PHASE_3A_RECEIPT_INVALID", rec_rel, "root must be JSON object"))
            else:
                live_tree_b3 = compute_canonical_tree_blake3(repo_root)
                live_man_sha = _sha256_file(bench_manifest) if bench_manifest.is_file() else ""
                rec_tree = rdata.get("tree_blake3")
                if not isinstance(rec_tree, str) or len(rec_tree) != 64 or any(c not in "0123456789abcdefABCDEF" for c in rec_tree):
                    violations.append(Violation("T4", "RECEIPT_TREE_STALE", rec_rel, f"invalid tree_blake3={rec_tree!r}"))
                elif phase == "3a" and rec_tree.lower() != live_tree_b3:
                    violations.append(Violation("T4", "RECEIPT_TREE_STALE", rec_rel, f"receipt={rec_tree} live={live_tree_b3}"))
                if live_man_sha:
                    rec_man = rdata.get("manifest_sha256")
                    if not isinstance(rec_man, str) or rec_man.lower() != live_man_sha:
                        violations.append(Violation("T4", "RECEIPT_MANIFEST_STALE", rec_rel, f"receipt={rec_man} live={live_man_sha}"))
                if rdata.get("verdict") != "PASS":
                    violations.append(Violation("T4", "PHASE_3A_VERDICT_FAIL", rec_rel, f"verdict={rdata.get('verdict')}"))
                if not isinstance(rdata.get("scope_disclaimer"), str) or not rdata.get("scope_disclaimer"):
                    violations.append(Violation("T4", "PHASE_3A_NO_DISCLAIMER", rec_rel, "missing scope_disclaimer"))
                if not isinstance(rdata.get("paper_inputs"), list) or not rdata.get("paper_inputs"):
                    violations.append(Violation("T4", "PHASE_3A_NO_PAPER_INPUTS", rec_rel, "missing paper_inputs"))

    # Phase 3B+ Module B Cubical deliverables, exploit matrix & dual clean-room receipts
    if p_ord >= PHASE_ORDER["3b"]:
        live_tree_b3 = compute_canonical_tree_blake3(repo_root)
        live_man_sha = _sha256_file(bench_manifest) if bench_manifest.is_file() else ""
        for rel in (
            "spec/2LTT-SILICON-B.md",
            "spec/CUBICAL_EXPLOIT_MATRIX.json",
            "check_b/siv3_cubical_check.c",
            "crates/siv3-cubical/Cargo.toml",
            "units/cubical/module_a_consistency.py",
        ):
            if not repo_root.joinpath(rel).is_file():
                violations.append(Violation("T4", "PHASE_3B_MISSING", rel, f"required for phase {phase}"))

        cub_c = repo_root.joinpath("check_b", "siv3_cubical_check.c")
        if cub_c.is_file():
            _, cub_c_sloc = count_c_core_and_total_sloc(cub_c)
            if cub_c_sloc > 9500:
                violations.append(Violation("T4", "CUBICAL_C99_SLOC", "check_b/siv3_cubical_check.c", f"sloc={cub_c_sloc} > 9500"))
        cub_rs_src = repo_root.joinpath("crates", "siv3-cubical", "src")
        if cub_rs_src.is_dir():
            _, cub_rs_sloc = count_rust_kernel_sloc(cub_rs_src)
            if cub_rs_sloc > 9500:
                violations.append(Violation("T4", "CUBICAL_RUST_SLOC", "crates/siv3-cubical/src", f"sloc={cub_rs_sloc} > 9500"))

        cmat_p = repo_root.joinpath("spec", "CUBICAL_EXPLOIT_MATRIX.json")
        if cmat_p.is_file():
            cmat, cjv = scan_json_file(cmat_p, "spec/CUBICAL_EXPLOIT_MATRIX.json")
            violations.extend(cjv)
            if isinstance(cmat, dict):
                if len(cmat.get("exploits", [])) < 40:
                    violations.append(Violation("T4", "CUBICAL_EXPLOIT_COUNT", "spec/CUBICAL_EXPLOIT_MATRIX.json", "< 40 exploits"))
                if len(cmat.get("goldens", [])) < 24:
                    violations.append(Violation("T4", "CUBICAL_GOLDEN_COUNT", "spec/CUBICAL_EXPLOIT_MATRIX.json", "< 24 goldens"))

        for rec_rel in ("evidence/step3b_cubical_c99.json", "evidence/step3b_cubical_rust.json"):
            rec_p = repo_root.joinpath(rec_rel)
            if not rec_p.is_file():
                violations.append(Violation("T4", "PHASE_3B_RECEIPT_MISSING", rec_rel, f"required for phase {phase}"))
                continue
            rdata, rjv = scan_json_file(rec_p, rec_rel)
            violations.extend(rjv)
            if not isinstance(rdata, dict):
                violations.append(Violation("T4", "PHASE_3B_RECEIPT_INVALID", rec_rel, "root must be JSON object"))
                continue
            rec_tree = rdata.get("tree_blake3")
            if not isinstance(rec_tree, str) or len(rec_tree) != 64 or any(c not in "0123456789abcdefABCDEF" for c in rec_tree):
                violations.append(Violation("T4", "RECEIPT_TREE_STALE", rec_rel, f"invalid tree_blake3={rec_tree!r}"))
            elif phase == "3b" and rec_tree.lower() != live_tree_b3:
                violations.append(Violation("T4", "RECEIPT_TREE_STALE", rec_rel, f"receipt={rec_tree} live={live_tree_b3}"))
            if live_man_sha:
                rec_man = rdata.get("manifest_sha256")
                if not isinstance(rec_man, str) or rec_man.lower() != live_man_sha:
                    violations.append(Violation("T4", "RECEIPT_MANIFEST_STALE", rec_rel, f"receipt={rec_man} live={live_man_sha}"))
            verdict_val = rdata.get("verdict", rdata.get("status"))
            if verdict_val != "PASS":
                violations.append(Violation("T4", "PHASE_3B_VERDICT_FAIL", rec_rel, f"verdict={verdict_val}"))
            if not isinstance(rdata.get("scope_disclaimer"), str) or not rdata.get("scope_disclaimer"):
                violations.append(Violation("T4", "PHASE_3B_NO_DISCLAIMER", rec_rel, "missing scope_disclaimer"))
            if not isinstance(rdata.get("paper_inputs"), list) or not rdata.get("paper_inputs"):
                violations.append(Violation("T4", "PHASE_3B_NO_PAPER_INPUTS", rec_rel, "missing paper_inputs"))

    # Phase 3C+ Infinite Engines, Frontier Tracks & Master 20/20 Semantic Mutant Kill Gate
    if p_ord >= PHASE_ORDER["3c"]:
        live_tree_b3 = compute_canonical_tree_blake3(repo_root)
        live_man_sha = _sha256_file(bench_manifest) if bench_manifest.is_file() else ""
        for rel in (
            "spec/DBALL_CONTINUUM_3C.md",
            "spec/FRONTIER_RH_MIN.md",
            "spec/FRONTIER_PVSNP.md",
            "spec/INFINITE_ENGINES_3C.md",
            "spec/CEGIS_COINDUCTION_3C.md",
        ):
            if not repo_root.joinpath(rel).is_file():
                violations.append(Violation("T4", "PHASE_3C_MISSING", rel, f"required for phase {phase}"))

        wave2_receipts = (
            "evidence/step3c_cegis.json",
            "evidence/oracle_3c_cegis.json",
            "evidence/step3c_foundry.json",
            "evidence/oracle_3c_foundry.json",
        )
        wave1_receipts = (
            "evidence/frontier_rhmin_dball.json",
            "evidence/oracle_rh_dball.json",
            "evidence/frontier_pvsnp_rungs1_3.json",
            "evidence/oracle_pvsnp.json",
        )
        for rec_rel in wave2_receipts + wave1_receipts:
            rec_p = repo_root.joinpath(rec_rel)
            if not rec_p.is_file():
                violations.append(Violation("T4", "PHASE_3C_RECEIPT_MISSING", rec_rel, f"required for phase {phase}"))
                continue
            rdata, rjv = scan_json_file(rec_p, rec_rel)
            violations.extend(rjv)
            if not isinstance(rdata, dict):
                violations.append(Violation("T4", "PHASE_3C_RECEIPT_INVALID", rec_rel, "root must be JSON object"))
                continue
            rec_tree = rdata.get("tree_blake3")
            if not isinstance(rec_tree, str) or len(rec_tree) != 64 or any(c not in "0123456789abcdefABCDEF" for c in rec_tree):
                violations.append(Violation("T4", "RECEIPT_TREE_STALE", rec_rel, f"invalid tree_blake3={rec_tree!r}"))
            elif phase == "3c" and rec_rel in wave2_receipts and rec_tree.lower() != live_tree_b3:
                violations.append(Violation("T4", "RECEIPT_TREE_STALE", rec_rel, f"receipt={rec_tree} live={live_tree_b3}"))
            if live_man_sha:
                rec_man = rdata.get("manifest_sha256")
                if not isinstance(rec_man, str) or rec_man.lower() != live_man_sha:
                    violations.append(Violation("T4", "RECEIPT_MANIFEST_STALE", rec_rel, f"receipt={rec_man} live={live_man_sha}"))
            if rdata.get("verdict") != "PASS":
                violations.append(Violation("T4", "PHASE_3C_VERDICT_FAIL", rec_rel, f"verdict={rdata.get('verdict')}"))
            if not isinstance(rdata.get("scope_disclaimer"), str) or not rdata.get("scope_disclaimer"):
                violations.append(Violation("T4", "PHASE_3C_NO_DISCLAIMER", rec_rel, "missing scope_disclaimer"))
            if not isinstance(rdata.get("paper_inputs"), list) or not rdata.get("paper_inputs"):
                violations.append(Violation("T4", "PHASE_3C_NO_PAPER_INPUTS", rec_rel, "missing paper_inputs"))

        # Aggregate Master 20/20 Semantic Mutant Kill Matrix (SM-01..SM-20)
        killed_sm: Set[str] = set()
        oracle_files = (
            "evidence/oracle_part_a.json",
            "evidence/oracle_part_b.json",
            "evidence/oracle_rh_dball.json",
            "evidence/oracle_3c_cegis.json",
            "evidence/oracle_3c_foundry.json",
        )
        for orel in oracle_files:
            op = repo_root.joinpath(orel)
            if not op.is_file():
                continue
            odata, _ = scan_json_file(op, orel)
            if not isinstance(odata, dict):
                continue
            raw_muts = odata.get("mutants")
            if raw_muts is None and isinstance(odata.get("gate3_mutants"), dict):
                raw_muts = odata["gate3_mutants"].get("mutants") or odata["gate3_mutants"].get("results")
            if raw_muts is None and isinstance(odata.get("semantic_mutant_kill_gate"), dict):
                raw_muts = odata["semantic_mutant_kill_gate"].get("mutants") or odata["semantic_mutant_kill_gate"].get("results")
            if raw_muts is None and isinstance(odata.get("semantic_mutants"), list):
                raw_muts = odata["semantic_mutants"]
            if isinstance(raw_muts, list):
                for m in raw_muts:
                    if isinstance(m, dict) and m.get("killed") is True:
                        mid = str(m.get("id", m.get("mutant_id", "")))
                        if mid.startswith("SM-"):
                            killed_sm.add(mid)
            elif isinstance(raw_muts, dict):
                for mk, mv in raw_muts.items():
                    if isinstance(mv, dict) and mv.get("killed") is True and str(mk).startswith("SM-"):
                        killed_sm.add(str(mk))
        req_20 = {f"SM-{i:02d}" for i in range(1, 21)}
        missing_20 = sorted(req_20 - killed_sm)
        if missing_20:
            violations.append(
                Violation("T4", "SEMANTIC_MUTANT_20_INCOMPLETE", "evidence/", f"killed {len(req_20) - len(missing_20)}/20; missing: {missing_20}")
            )

    return violations, info


# ---------------------------------------------------------------------------
# Tier 0: 15 Embedded Poisoned Self-Canaries (--self-test)
# ---------------------------------------------------------------------------

def _make_clean_synthetic_repo(root: Path) -> None:
    """Create a minimal clean synthetic repository that MUST pass Tier 1 with 0 violations."""
    root.joinpath("archive-v1").mkdir(parents=True, exist_ok=True)
    sample_arch = root.joinpath("archive-v1", "legacy.txt")
    sample_arch.write_bytes(b"archived-v1-data\n")
    arch_sha = _sha256_file(sample_arch)
    root.joinpath("archive-v1", "SHA256SUMS.json").write_text(
        json.dumps({"files": {"legacy.txt": arch_sha}}, indent=2) + "\n", encoding="utf-8"
    )
    root.joinpath(".clang-format").write_text("ColumnLimit: 100\n", encoding="utf-8")
    root.joinpath("rustfmt.toml").write_text("max_width = 100\n", encoding="utf-8")
    root.joinpath("Cargo.toml").write_text(
        '[workspace]\nmembers = []\n\n[profile.release]\noverflow-checks = true\npanic = "abort"\n',
        encoding="utf-8",
    )
    root.joinpath("clean.py").write_text(
        "def add_u64(a: int, b: int) -> int:\n    return (a + b) & ((1 << 64) - 1)\n",
        encoding="utf-8",
    )
    root.joinpath("clean.json").write_text('{"count": 42, "status": "ok"}\n', encoding="utf-8")
    root.joinpath("clean.md").write_text("# Clean\n\nInline math $x _ 1 + y _ 2$ is valid.\n", encoding="utf-8")


def _poison_01_eval(root: Path) -> None:
    root.joinpath("bad.py").write_text("x = eval('1 + 1')\n", encoding="utf-8")


def _poison_02_getattr(root: Path) -> None:
    root.joinpath("bad.py").write_text("x = getattr(int, 'bit_length')\n", encoding="utf-8")


def _poison_03_pow_neg(root: Path) -> None:
    root.joinpath("bad.py").write_text("x = pow(2, -1)\n", encoding="utf-8")


def _poison_04_augassign_div(root: Path) -> None:
    root.joinpath("bad.py").write_text("x = 4\nx /= 2\n", encoding="utf-8")


def _poison_05_ctypes_double(root: Path) -> None:
    root.joinpath("bad.py").write_text("import ctypes\nx = ctypes.c_double(1)\n", encoding="utf-8")


def _poison_06_struct_unpack_d(root: Path) -> None:
    root.joinpath("bad.py").write_text("import struct\nx = struct.unpack('<d', b'\\x00' * 8)\n", encoding="utf-8")


def _poison_07_time_time(root: Path) -> None:
    root.joinpath("bad.py").write_text("import time\nt = time.time()\n", encoding="utf-8")


def _poison_08_np_mean(root: Path) -> None:
    root.joinpath("bad.py").write_text("import numpy as np\nx = np.mean(np.zeros(4, dtype='uint64'))\n", encoding="utf-8")


def _poison_09_scipy(root: Path) -> None:
    root.joinpath("bad.py").write_text("import scipy\n", encoding="utf-8")


def _poison_10_dup_key_json(root: Path) -> None:
    root.joinpath("dup.json").write_text('{"a": 1, "a": 2}\n', encoding="utf-8")


def _poison_11_float_string_metric(root: Path) -> None:
    root.joinpath("metric.json").write_text('{"speedup": "52.3x"}\n', encoding="utf-8")


def _poison_12_stale_obj_exe_mismatch(root: Path) -> None:
    root.joinpath("evidence").mkdir(parents=True, exist_ok=True)
    src_f = root.joinpath("clean.py")
    bin_f = root.joinpath("fake_bin.exe")
    bin_f.write_bytes(b"MODIFIED_BINARY_BYTES")
    receipt = {
        "src_path": "clean.py",
        "src_blake3": _blake3_file(src_f),
        "flags": ["-O2"],
        "bin_path": "fake_bin.exe",
        "bin_blake3": "0" * 64,  # Stale mismatch!
    }
    root.joinpath("evidence", "stale_receipt.json").write_text(json.dumps(receipt), encoding="utf-8")


def _poison_13_extra_archive_v1_file(root: Path) -> None:
    root.joinpath("archive-v1", "sneaky_extra.py").write_text("x = 1\n", encoding="utf-8")


def _poison_14_proposers_train_import(root: Path) -> None:
    root.joinpath("bad.py").write_text("import proposers.train\n", encoding="utf-8")


def _poison_15_posthoc_tags_import(root: Path) -> None:
    root.joinpath("bad.py").write_text("from atlas.posthoc_tags import classify\n", encoding="utf-8")


def _poison_16_builtins_from_import(root: Path) -> None:
    root.joinpath("bad.py").write_text("from builtins import float as f, eval\nx = f('1.5')\ny = eval('1')\n", encoding="utf-8")


def _poison_17_dunder_truediv_and_op_pow(root: Path) -> None:
    root.joinpath("bad.py").write_text("from operator import pow as p\nx = (1).__truediv__(2)\ny = p(2, -1)\n", encoding="utf-8")


def _poison_18_wildcard_and_var_cast(root: Path) -> None:
    root.joinpath("bad.py").write_text("from ctypes import *\nb = bytearray(8)\nmv = memoryview(b)\nfmt = 'd'\nx = mv.cast(fmt)\n", encoding="utf-8")


def _poison_19_cert_plane_oracle_import(root: Path) -> None:
    root.joinpath("units").mkdir(parents=True, exist_ok=True)
    root.joinpath("units", "bad_oracle.py").write_text("import flint\nimport sympy\nimport tests.oracles\n", encoding="utf-8")


def _poison_20_rust_c_float_lits(root: Path) -> None:
    root.joinpath("bad.rs").write_text("fn f() { let _ = 1f64; let _ = 1_f32; let _ = 1.; }\n", encoding="utf-8")
    root.joinpath("bad.c").write_text("int g(void) { int a = .5; int b = 1.; return a + b; }\n", encoding="utf-8")


def _poison_21_train_write_jail_kw_path(root: Path) -> None:
    root.joinpath("proposers", "train").mkdir(parents=True, exist_ok=True)
    root.joinpath("proposers", "train", "leak.py").write_text(
        "from pathlib import Path\nwith open(Path('evidence') / 'x.json', mode='w') as f:\n    f.write('1')\n",
        encoding="utf-8",
    )


def _poison_22_md_one_sided_subscript(root: Path) -> None:
    root.joinpath("bad.md").write_text("One-sided unpadded $x _{1}$ and $y_ 2$.\n", encoding="utf-8")


def _poison_23_golden_merkle_mismatch(root: Path) -> None:
    gdir = root.joinpath("units", "golden")
    gdir.mkdir(parents=True, exist_ok=True)
    fake_slab = bytearray(4096)
    fake_slab[0:8] = b"SLAB\x03\x01\x00\x00"
    fake_slab[24:28] = (4096).to_bytes(4, "little")
    gdir.joinpath("G001.slab").write_bytes(bytes(fake_slab))
    man = {
        "fixtures": [
            {
                "id": "G001",
                "file": "G001.slab",
                "byte_len": 4096,
                "zone_a_len": 4096,
                "content_merkle_root": "0" * 64,
            }
        ]
    }
    gdir.joinpath("MANIFEST.json").write_text(json.dumps(man), encoding="utf-8")


def _poison_24_empty_blake3_manifest(root: Path) -> None:
    mdir = root.joinpath("units")
    mdir.mkdir(parents=True, exist_ok=True)
    mdir.joinpath("blake3_vectors.json").write_text("{}\n", encoding="utf-8")


def _poison_25_bare_pow_builtins_load(root: Path) -> None:
    root.joinpath("bad.py").write_text(
        "f = pow\nb = __builtins__\nx = f(2, 3)\n",
        encoding="utf-8",
    )


def _poison_26_json_loads_no_parse_float(root: Path) -> None:
    root.joinpath("bad.py").write_text(
        "import json\nx = json.loads('{\"a\": 1}')\n",
        encoding="utf-8",
    )


SELF_TEST_CANARIES: Tuple[Tuple[str, Callable[[Path], None], Tuple[str, ...]], ...] = (
    ("01_eval", _poison_01_eval, ("AST_BANNED_CALL",)),
    ("02_getattr", _poison_02_getattr, ("AST_BANNED_CALL",)),
    ("03_pow_neg", _poison_03_pow_neg, ("AST_BANNED_POW",)),
    ("04_augassign_div", _poison_04_augassign_div, ("AST_BANNED_DIV",)),
    ("05_ctypes_double", _poison_05_ctypes_double, ("AST_BANNED_FLOAT_API",)),
    ("06_struct_unpack_d", _poison_06_struct_unpack_d, ("AST_BANNED_FLOAT_API",)),
    ("07_time_time", _poison_07_time_time, ("AST_BANNED_FLOAT_API",)),
    ("08_np_mean", _poison_08_np_mean, ("AST_BANNED_NP_API",)),
    ("09_scipy", _poison_09_scipy, ("AST_BANNED_IMPORT",)),
    ("10_dup_key_json", _poison_10_dup_key_json, ("JSON_DUP_KEY",)),
    ("11_float_string_metric", _poison_11_float_string_metric, ("JSON_FLOAT_STRING",)),
    ("12_stale_obj_exe_mismatch", _poison_12_stale_obj_exe_mismatch, ("RECEIPT_BIN_MISMATCH",)),
    ("13_extra_archive_v1_file", _poison_13_extra_archive_v1_file, ("ARCHIVE_BIJECTION_FAIL",)),
    ("14_proposers_train_import", _poison_14_proposers_train_import, ("IMPORT_DAG_VIOLATION",)),
    ("15_posthoc_tags_import", _poison_15_posthoc_tags_import, ("IMPORT_DAG_VIOLATION",)),
    ("16_builtins_from_import", _poison_16_builtins_from_import, ("AST_BANNED_CALL",)),
    ("17_dunder_truediv_and_op_pow", _poison_17_dunder_truediv_and_op_pow, ("AST_BANNED_DUNDER", "AST_BANNED_POW")),
    ("18_wildcard_and_var_cast", _poison_18_wildcard_and_var_cast, ("AST_BANNED_WILDCARD_IMPORT", "AST_BANNED_FLOAT_API")),
    ("19_cert_plane_oracle_import", _poison_19_cert_plane_oracle_import, ("IMPORT_DAG_VIOLATION",)),
    ("20_rust_c_float_lits", _poison_20_rust_c_float_lits, ("RS_FLOAT_LITERAL", "C_FLOAT_LITERAL")),
    ("21_train_write_jail_kw_path", _poison_21_train_write_jail_kw_path, ("TRAIN_WRITE_JAIL",)),
    ("22_md_one_sided_subscript", _poison_22_md_one_sided_subscript, ("MD_UNPADDED_SUBSCRIPT",)),
    ("23_golden_merkle_mismatch", _poison_23_golden_merkle_mismatch, ("GOLDEN_MERKLE_MISMATCH",)),
    ("24_empty_blake3_manifest", _poison_24_empty_blake3_manifest, ("BLAKE3_VECTOR_MALFORMED", "BLAKE3_VECTOR_INCOMPLETE")),
    ("25_bare_pow_builtins_load", _poison_25_bare_pow_builtins_load, ("AST_BANNED_POW", "AST_BANNED_CALL")),
    ("26_json_loads_no_parse_float", _poison_26_json_loads_no_parse_float, ("AST_BANNED_FLOAT_API",)),
)


def run_tier0_self_test() -> Tuple[bool, Dict[str, Any]]:
    """Run Tier 0: verify 1/1 clean synthetic repo PASS and 24/24 poisoned self-canaries REJECT."""
    results: List[Dict[str, Any]] = []

    # First verify clean synthetic repo passes with 0 violations
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        _make_clean_synthetic_repo(root)
        clean_viols, _ = run_tier1(root)
        b3_clean, _ = verify_blake3_vectors(root)
        clean_viols.extend(b3_clean)
        if clean_viols:
            return False, {
                "clean_repo_pass": False,
                "clean_violations": [v._asdict() for v in clean_viols],
                "canaries_rejected": 0,
                "canaries_total": len(SELF_TEST_CANARIES),
            }

    rejected = 0
    for name, poison_fn, expected_codes in SELF_TEST_CANARIES:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_synthetic_repo(root)
            poison_fn(root)
            viols, _ = run_tier1(root)
            g_viols, _ = verify_golden_manifest(root)
            viols.extend(g_viols)
            b3_viols, _ = verify_blake3_vectors(root)
            viols.extend(b3_viols)
            codes = [v.code for v in viols]
            caught = all(ec in codes for ec in expected_codes)
            if caught:
                rejected += 1
            results.append(
                {"canary": name, "expected_codes": list(expected_codes), "caught": caught, "codes": codes}
            )

    all_ok = rejected == len(SELF_TEST_CANARIES)
    return all_ok, {
        "clean_repo_pass": True,
        "canaries_rejected": rejected,
        "canaries_total": len(SELF_TEST_CANARIES),
        "details": results,
    }


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="5-Tier Zero-Escape Verification Gate (Plan v3.3)")
    parser.add_argument("--self-test", action="store_true", help="Run Tier-0 24/24 poisoned self-canaries")
    parser.add_argument("--phase", choices=VALID_PHASES, default=None, help="Run phase-gated Tiers 1..4")
    parser.add_argument("--repo", default=str(Path(__file__).resolve().parent), help="Repository root path")
    parser.add_argument("--json-out", default=None, help="Write pure-integer JSON report to path")
    parser.add_argument("--tree-hash-only", action="store_true", help="Print live canonical tree BLAKE3 and exit")
    args = parser.parse_args(argv)

    repo_root = Path(args.repo).resolve()

    if args.tree_hash_only:
        print(compute_canonical_tree_blake3(repo_root))
        return 0

    if not args.self_test and args.phase is None:
        parser.error("Specify --self-test and/or --phase {1a,1c,2a,2b,3a,3b,3c,4}")

    report: Dict[str, Any] = {"repo": str(repo_root)}
    overall_ok = True

    if args.self_test:
        t0_ok, t0_info = run_tier0_self_test()
        report["tier0"] = t0_info
        status = "PASS" if t0_ok else "FAIL"
        print(
            f"[Tier 0 --self-test] {status}: clean_repo={t0_info['clean_repo_pass']} "
            f"canaries={t0_info['canaries_rejected']}/{t0_info['canaries_total']}"
        )
        if not t0_ok:
            overall_ok = False
            for d in t0_info.get("details", []):
                if not d["caught"]:
                    print(f"  MISSED CANARY {d['canary']}: expected {d['expected_codes']}, got {d['codes']}")

    if args.phase is not None:
        all_viols: List[Violation] = []
        t1_viols, t1_info = run_tier1(repo_root)
        all_viols.extend(t1_viols)
        report["tier1"] = {"violation_count": len(t1_viols), **t1_info}

        t2_viols, t2_info = run_tier2(repo_root, args.phase)
        all_viols.extend(t2_viols)
        report["tier2"] = {"violation_count": len(t2_viols), **t2_info}

        t3_viols, t3_info = run_tier3(repo_root, args.phase)
        all_viols.extend(t3_viols)
        report["tier3"] = {"violation_count": len(t3_viols), **t3_info}

        t4_viols, t4_info = run_tier4(repo_root, args.phase)
        all_viols.extend(t4_viols)
        report["tier4"] = {"violation_count": len(t4_viols), **t4_info}

        report["phase"] = args.phase
        report["total_violations"] = len(all_viols)
        report["violations"] = [v._asdict() for v in all_viols]

        p_status = "PASS" if not all_viols else "FAIL"
        print(
            f"[Phase {args.phase}] {p_status}: "
            f"T1={len(t1_viols)} T2={len(t2_viols)} T3={len(t3_viols)} T4={len(t4_viols)} "
            f"tree_blake3={t1_info['tree_blake3']}"
        )
        for v in all_viols[:50]:
            print(f"  [{v.tier}] {v.code} {v.path}: {v.detail}")
        if len(all_viols) > 50:
            print(f"  ... ({len(all_viols) - 50} more violations omitted)")
        if all_viols:
            overall_ok = False

    report["overall_pass"] = overall_ok
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
