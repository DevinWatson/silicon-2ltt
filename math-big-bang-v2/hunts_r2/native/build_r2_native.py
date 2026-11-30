"""Zero-float native C++/HIP build & ISA audit tool for Round 2 (`hunts_r2`).

Provides:
  1. `build_harvester()` — compiles `hunts_r2/native/r2_harvester.cpp` to
     `E:\\math-big-bang-v2\\hunts_r2\\bin\\r2_harvester.exe`, audits source + `.o`
     for zero floating-point ops / zero `_fltused`, checks no static import of
     `amdhip64_6.dll`, and runs `--self-test-cpu`.
  2. `compile_and_audit_hsaco(hip_src, hsaco_out, ...)` — shared helper for
     `r2-hunt-a`, `r2-hunt-b`, and `r2-hunt-c` to compile `.hip` -> `.hsaco`
     via ROCm `hipcc.exe --genco --offload-arch=gfx1100 -nogpuinc -nogpulib`
     and verify 0 FP ops, 0 scratch/spill violations, Wave32, LDS <= 32768 B,
     VGPR cap, required `r2_init_state` + `r2_step_batch` entry points, and
     optional `v_wmma_i32_16x16x16_iu8` count.

Strictly ZERO floating-point literals, types, or operations (`verify_v3` clean).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
NATIVE_DIR = Path(__file__).resolve().parent
R2_OUT_ROOT = Path(r"E:\math-big-bang-v2\hunts_r2")
DEFAULT_BIN_DIR = R2_OUT_ROOT.joinpath("bin")
DEFAULT_HARVESTER_EXE = DEFAULT_BIN_DIR.joinpath("r2_harvester.exe")
DEFAULT_HIP_ROOT = Path(os.environ.get("HIP_PATH", r"C:\Program Files\AMD\ROCm\6.4"))

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402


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

_WMMA_IU8_RE = re.compile(r"\bv_wmma_i32_16x16x16_iu8\b")


def _find_rocm_tool(name: str) -> Path:
    cand = DEFAULT_HIP_ROOT.joinpath("bin", name)
    if cand.is_file():
        return cand
    found = shutil.which(name)
    if found:
        return Path(found)
    raise FileNotFoundError(f"ROCm tool not found: {name} (checked {cand} and PATH)")


def _find_host_cxx() -> Path:
    gxx = shutil.which("g++")
    if gxx:
        return Path(gxx)
    rocm_clangxx = DEFAULT_HIP_ROOT.joinpath("bin", "clang++.exe")
    if rocm_clangxx.is_file():
        return rocm_clangxx
    clangxx = shutil.which("clang++")
    if clangxx:
        return Path(clangxx)
    raise FileNotFoundError("No host C++17 compiler found (checked g++ and clang++)")


def _blake3_hex(path: Path) -> str:
    return verify_v3.blake3_hash(path.read_bytes()).hex()


def _check_no_static_hip_import(exe_path: Path) -> List[str]:
    readobj = _find_rocm_tool("llvm-readobj.exe")
    res = subprocess.run(
        [str(readobj), "--coff-imports", str(exe_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        return [f"llvm-readobj --coff-imports failed: {res.stderr.strip()[:200]}"]
    if "amdhip64" in res.stdout.lower():
        return ["r2_harvester.exe statically imports amdhip64 DLL (must be lazy LoadLibraryA only)"]
    return []


def compile_and_audit_hsaco(
    hip_src: Path,
    hsaco_out: Path,
    extra_include_dirs: Optional[Sequence[Path]] = None,
    require_wmma: bool = False,
    vgpr_cap: int = 96,
    require_r2_entrypoints: bool = True,
) -> Dict[str, Any]:
    """Compile a Round-2 `.hip` source to `.hsaco` and audit ISA & YAML notes."""
    src_path = Path(hip_src).resolve()
    out_path = Path(hsaco_out).resolve()
    if not src_path.is_file():
        raise FileNotFoundError(f"HIP source not found: {src_path}")

    violations: List[str] = []

    # 1. Source zero-float scan
    src_viols = verify_v3.scan_c_or_hip_file(src_path, src_path.name)
    for v in src_viols:
        violations.append(f"SRC:{v.code}:{v.detail}")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    hipcc = _find_rocm_tool("hipcc.exe")
    readobj = _find_rocm_tool("llvm-readobj.exe")
    objdump = _find_rocm_tool("llvm-objdump.exe")
    bundler = _find_rocm_tool("clang-offload-bundler.exe")

    inc_dirs: List[Path] = [NATIVE_DIR]
    if extra_include_dirs:
        for d in extra_include_dirs:
            inc_dirs.append(Path(d).resolve())

    flags: List[str] = [
        "--genco",
        "--offload-arch=gfx1100",
        "-nogpuinc",
        "-nogpulib",
        "-O3",
        "-std=c++17",
        "-Wall",
        "-Wextra",
        "-Werror",
    ]
    for d in inc_dirs:
        flags.append(f"-I{d}")

    cmd = [str(hipcc)] + flags + [str(src_path), "-o", str(out_path)]
    comp = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if comp.returncode != 0:
        raise RuntimeError(
            f"hipcc failed (rc={comp.returncode}) on {src_path}:\n{comp.stderr}\n{comp.stdout}"
        )
    if not out_path.is_file() or out_path.stat().st_size == 0:
        raise RuntimeError(f"hipcc produced missing/empty HSACO: {out_path}")

    import yaml  # type: ignore

    raw_bytes = out_path.read_bytes()
    kernels_meta: List[Dict[str, Any]] = []
    found_names: List[str] = []
    fp_viols = 0
    scratch_viols = 0
    wmma_count = 0
    total_insns = 0

    with tempfile.TemporaryDirectory(prefix="r2_hsaco_audit_") as td:
        elf_path = out_path
        if raw_bytes.startswith(b"__CLANG_OFFLOAD_BUNDLE__"):
            unb_path = Path(td).joinpath("gfx1100.elf")
            unb = subprocess.run(
                [
                    str(bundler),
                    "-unbundle",
                    "-type=o",
                    "-targets=hipv4-amdgcn-amd-amdhsa--gfx1100",
                    f"-input={out_path}",
                    f"-output={unb_path}",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if unb.returncode != 0 or not unb_path.is_file() or unb_path.stat().st_size == 0:
                raise RuntimeError(f"clang-offload-bundler failed: {unb.stderr}")
            elf_path = unb_path

        notes = subprocess.run(
            [str(readobj), "--notes", str(elf_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if notes.returncode != 0:
            raise RuntimeError(f"llvm-readobj --notes failed: {notes.stderr}")

        for blk in re.findall(r"---\n(.*?)\n\.\.\.", notes.stdout, flags=re.DOTALL):
            doc = yaml.safe_load(blk)
            if not isinstance(doc, dict):
                continue
            klist = doc.get("amdhsa.kernels")
            if not isinstance(klist, list):
                continue
            for k in klist:
                if not isinstance(k, dict):
                    continue
                kname = str(k.get(".name", "<unnamed>"))
                priv = int(k.get(".private_segment_fixed_size", -1))
                dyn = bool(k.get(".uses_dynamic_stack", True))
                wf = int(k.get(".wavefront_size", 0))
                lds = int(k.get(".group_segment_fixed_size", 999999))
                vgpr = int(k.get(".vgpr_count", 999999))
                sgpr = int(k.get(".sgpr_count", 0))
                found_names.append(kname)
                kernels_meta.append(
                    {
                        "name": kname,
                        "private_segment_fixed_size": priv,
                        "uses_dynamic_stack": dyn,
                        "wavefront_size": wf,
                        "group_segment_fixed_size": lds,
                        "vgpr_count": vgpr,
                        "sgpr_count": sgpr,
                    }
                )
                if priv != 0:
                    scratch_viols += 1
                    violations.append(f"YAML:{kname}:private_segment_fixed_size={priv}")
                if dyn:
                    scratch_viols += 1
                    violations.append(f"YAML:{kname}:uses_dynamic_stack=true")
                if wf != 32:
                    violations.append(f"YAML:{kname}:wavefront_size={wf}!=32")
                if lds > 32768:
                    violations.append(f"YAML:{kname}:lds={lds}>32768")
                if vgpr > int(vgpr_cap):
                    violations.append(f"YAML:{kname}:vgpr={vgpr}>{int(vgpr_cap)}")

        if not kernels_meta:
            violations.append("YAML:zero_kernels_found")

        if require_r2_entrypoints:
            for req in ("r2_init_state", "r2_step_batch"):
                if req not in found_names:
                    violations.append(f"ABI:missing_required_kernel:{req}")

        dis = subprocess.run(
            [str(objdump), "-d", str(elf_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        if dis.returncode != 0:
            raise RuntimeError(f"llvm-objdump -d failed: {dis.stderr}")

        for lineno, line in enumerate(dis.stdout.splitlines(), start=1):
            if re.match(r"^\s+[a-z][a-z0-9_]+\b", line):
                total_insns += 1
            if _WMMA_IU8_RE.search(line):
                wmma_count += 1
            m = _AMDGCN_BANNED_RE.search(line)
            if m:
                tok = m.group(0)
                if tok.startswith("scratch_") or tok.startswith("s_scratch_"):
                    scratch_viols += 1
                else:
                    fp_viols += 1
                if len(violations) < 40:
                    violations.append(f"ISA:line_{lineno}:{tok}:{line.strip()}")

        if require_wmma and wmma_count == 0:
            violations.append("ISA:missing_v_wmma_i32_16x16x16_iu8")

    report: Dict[str, Any] = {
        "schema": "r2_hsaco_audit_v1",
        "verdict": "PASS" if not violations else "FAIL",
        "src_path": str(src_path),
        "src_blake3": _blake3_hex(src_path),
        "hsaco_path": str(out_path),
        "hsaco_blake3": _blake3_hex(out_path),
        "hsaco_bytes": int(out_path.stat().st_size),
        "flags": flags,
        "vgpr_cap": int(vgpr_cap),
        "kernels": kernels_meta,
        "total_disasm_insns": int(total_insns),
        "fp_viols": int(fp_viols),
        "scratch_viols": int(scratch_viols),
        "wmma_iu8_insn_count": int(wmma_count),
        "violations": violations,
    }
    if violations:
        raise RuntimeError(f"HSACO audit FAILED for {out_path}:\n" + "\n".join(violations))
    return report


def build_harvester(out_exe: Path = DEFAULT_HARVESTER_EXE) -> Dict[str, Any]:
    """Compile `r2_harvester.cpp` -> `r2_harvester.exe`, audit zero-FP, and run CPU self-test."""
    abi_h = NATIVE_DIR.joinpath("r2_abi.h")
    b3_h = NATIVE_DIR.joinpath("r2_blake3.h")
    cpp_src = NATIVE_DIR.joinpath("r2_harvester.cpp")

    violations: List[str] = []
    for p in (abi_h, b3_h, cpp_src):
        if not p.is_file():
            raise FileNotFoundError(f"Missing native source file: {p}")
        for v in verify_v3.scan_c_or_hip_file(p, p.name):
            violations.append(f"SRC:{p.name}:{v.code}:{v.detail}")

    out_exe = Path(out_exe).resolve()
    out_exe.parent.mkdir(parents=True, exist_ok=True)
    out_obj = out_exe.parent.joinpath("r2_harvester.o")

    cxx = _find_host_cxx()
    is_gcc = "g++" in cxx.name.lower()

    compile_flags: List[str] = [
        "-O2",
        "-std=c++17",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fno-exceptions",
        "-fno-rtti",
        f"-I{NATIVE_DIR}",
    ]
    if is_gcc:
        compile_flags.append("-D__USE_MINGW_ANSI_STDIO=1")

    comp_cmd = [str(cxx)] + compile_flags + ["-c", str(cpp_src), "-o", str(out_obj)]
    c_res = subprocess.run(comp_cmd, capture_output=True, text=True, check=False)
    if c_res.returncode != 0:
        raise RuntimeError(
            f"C++ compile failed (rc={c_res.returncode}):\n{c_res.stderr}\n{c_res.stdout}"
        )

    # Audit compiled object for zero _fltused and zero x86 FP ops
    obj_viols = verify_v3.inspect_x86_object(out_obj, out_obj.name)
    for v in obj_viols:
        violations.append(f"OBJ:{v.code}:{v.detail}")

    link_flags: List[str] = ["-O2"]
    if is_gcc:
        link_flags.append("-static")
    link_cmd = [str(cxx)] + link_flags + [str(out_obj), "-o", str(out_exe), "-lkernel32"]
    l_res = subprocess.run(link_cmd, capture_output=True, text=True, check=False)
    if l_res.returncode != 0:
        raise RuntimeError(
            f"C++ link failed (rc={l_res.returncode}):\n{l_res.stderr}\n{l_res.stdout}"
        )

    # Confirm amdhip64_6.dll is NOT statically imported
    for imp_err in _check_no_static_hip_import(out_exe):
        violations.append(f"IMPORT:{imp_err}")

    # Run --self-test-cpu (pure CPU, zero GPU access)
    st_res = subprocess.run(
        [str(out_exe), "--self-test-cpu"],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    if st_res.returncode != 0:
        raise RuntimeError(
            f"r2_harvester.exe --self-test-cpu FAILED (rc={st_res.returncode}):\n"
            f"{st_res.stderr}\n{st_res.stdout}"
        )
    st_json, st_jviols = verify_v3.strict_json_loads(st_res.stdout, "self_test_cpu_stdout")
    for jv in st_jviols:
        violations.append(f"SELFTEST_JSON:{jv.code}:{jv.detail}")
    if not isinstance(st_json, dict) or st_json.get("verdict") != "PASS":
        violations.append("SELFTEST:verdict_not_PASS")

    manifest: Dict[str, Any] = {
        "schema": "r2_native_build_manifest_v1",
        "verdict": "PASS" if not violations else "FAIL",
        "compiler": str(cxx),
        "compile_flags": compile_flags,
        "link_flags": link_flags,
        "r2_abi_h_blake3": _blake3_hex(abi_h),
        "r2_blake3_h_blake3": _blake3_hex(b3_h),
        "r2_harvester_cpp_blake3": _blake3_hex(cpp_src),
        "obj_path": str(out_obj),
        "obj_blake3": _blake3_hex(out_obj),
        "exe_path": str(out_exe),
        "exe_blake3": _blake3_hex(out_exe),
        "exe_bytes": int(out_exe.stat().st_size),
        "x86_fp_viols": int(len(obj_viols)),
        "self_test_cpu": st_json if isinstance(st_json, dict) else {},
        "violations": violations,
    }

    manifest_path = out_exe.parent.joinpath("build_manifest.json")
    manifest_raw = json.dumps(manifest, indent=2) + "\n"
    _, m_jviols = verify_v3.strict_json_loads(manifest_raw, manifest_path.name)
    if m_jviols:
        raise RuntimeError(f"Build manifest JSON violated zero-float rules: {m_jviols}")
    manifest_path.write_text(manifest_raw, encoding="utf-8")

    if violations:
        raise RuntimeError("Harvester build/audit FAILED:\n" + "\n".join(violations))
    return manifest


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Build & audit Round-2 native C++/HIP artifacts")
    parser.add_argument("--build-harvester", action="store_true", help="Compile & audit r2_harvester.exe")
    parser.add_argument("--exe-out", type=Path, default=DEFAULT_HARVESTER_EXE)
    parser.add_argument("--compile-hsaco", type=Path, default=None, help="Compile & audit one .hip file")
    parser.add_argument("--hsaco-out", type=Path, default=None, help="Output .hsaco path")
    parser.add_argument("--require-wmma", action="store_true", help="Require v_wmma_i32_16x16x16_iu8 ops")
    parser.add_argument("--vgpr-cap", type=int, default=96, help="Max allowed VGPRs per kernel")
    args = parser.parse_args(argv)

    do_harvester = args.build_harvester or (args.compile_hsaco is None)
    if do_harvester:
        res = build_harvester(args.exe_out)
        print(json.dumps(res, indent=2))

    if args.compile_hsaco is not None:
        if args.hsaco_out is None:
            raise SystemExit("--hsaco-out is required with --compile-hsaco")
        res_h = compile_and_audit_hsaco(
            args.compile_hsaco,
            args.hsaco_out,
            require_wmma=args.require_wmma,
            vgpr_cap=args.vgpr_cap,
        )
        print(json.dumps(res_h, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
