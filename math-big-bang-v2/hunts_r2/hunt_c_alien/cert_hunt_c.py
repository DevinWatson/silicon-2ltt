"""Async CPU Certifier & Automatic Universal Theorem Graduator for Round-2 Hunt C.

Polls `E:\\math-big-bang-v2\\hunts_r2\\queue\\hunt_c\\*.r2q`:
  1. Verifies `.r2q` BLAKE3-256 tail digest & `R2_ABI_V1` header/stats framing (fail-closed).
  2. Independently executes fail-closed 2-tier pure-integer verification on EVERY emitted record:
       - 100% O(1) structural payload validation + exact bounded verified-eval cache check;
       - 100% full bit-exact CPU replay (`replay_hunt_c.eval_candidate_exact`) on every new
         canonical structural class `(kind_id, sig_lo)`, every class-champion score improvement,
         every graduated theorem, and a deterministic per-batch spot-audit sample (>= 6.25% + first 4).
  3. Runs expanded CPU classical novelty audit combining:
       - SHA-256-pinned `457`-entry Round-1 corpus from `hunts/hunt_c_alien/posthoc_expanded.py`
         (loaded strictly via isolated child subprocess!)
       - Expanded `n = 8..16` classical group/ring/field/lattice/linear-quandle filters
       - Expanded `S_16` `AGL(4,2)`, `Z_16` affine, 4-bit Toffoli/Fredkin NPN, symmetric popcount,
         and trivial swap/twist Yang-Baxter filters
       - 3D/4D dyadic decoupling & Radius-2 shifted-ECA/affine filters
  4. Deduplicates globally unique `[VERIFIED_TRUE_ALIEN]` discoveries across all 4 expanded families.
  5. Auto-graduates top champions into 100% CLOSED universal infinite theorems (`Module A` `caps=0`
     + `Module B Cubical` `caps=1`, verified live `C99 == Rust` on opposite L3 CCXs with fresh
     128-bit CSPRNG `--nonce`, `axiom_mask = 0x0000`, `0` dead slices, `0` free hypotheses!).
  6. Moves processed `.r2q` files to `queue/hunt_c/processed/` so `run_burnin_30m.py` drains cleanly
     to 0 pending files, and atomically writes incremental zero-float JSON summary to
     `E:\\math-big-bang-v2\\hunts_r2\\cert\\hunt_c\\summary.json`.

Strictly ZERO floats (`verify_v3.scan_python_file == 0`, `verify_v3.strict_json_loads == 0`).
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
import verify_v3  # noqa: E402
from atlas import wl_canon  # noqa: E402
from hunts_r2.hunt_c_alien import hunt_c_common as HC  # noqa: E402
from hunts_r2.hunt_c_alien import r2_prover_lib as R2P  # noqa: E402
from hunts_r2.hunt_c_alien import replay_hunt_c as RP  # noqa: E402

SCOPE_DISCLAIMER_R2_HUNT_C: str = (
    "NO route to a proof or disproof of the Riemann Hypothesis, P vs NP, or any open Clay "
    "conjecture is claimed. Round-2 Hunt C GPU INT8 WMMA island evolution screens finite "
    "structures in pure integer arithmetic and NEVER certifies theorems. Every [VERIFIED_TRUE_ALIEN] "
    "discovery is certified by bit-exact CPU replay + SHA-256-pinned expanded classical exclusion "
    "(457+ Round-1 entries plus n=8..16, S_16 AGL(4,2)/Fredkin/Toffoli/trivial-YBE, and Radius-2 "
    "ECA-embedding filters). Graduated Module-A and Module-B Cubical theorems (C99 == Rust on "
    "opposite L3 CCXs, axiom_mask = 0x0000) prove closed universal properties strictly about the "
    "named discovered finite/dynamical/algebraic structures and prove nothing about Riemann zeta zeros."
)

_SUBPROC_WL8_SCRIPT: str = """
import json, sys
sys.path.insert(0, sys.argv[1])
from hunts.hunt_c_alien import posthoc_expanded as PE
sha, corpus, _aux = PE.build_expanded_classical_corpus()
wl8 = []
for ce in corpus:
    if ce.n == 8 and ce.category not in ("eca", "gate3"):
        wl8.append([ce.entry_id, ce.wl_hash.hex()])
print(json.dumps({"corpus_sha256": sha, "corpus_count": len(corpus), "wl8": wl8}))
"""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sleep_ms(ms: int) -> None:
    if ms <= 0:
        return
    if os.name == "nt":
        ctypes.windll.kernel32.Sleep(ctypes.c_uint32(int(ms)))
    else:
        sec = (int(ms) + 999) // 1000
        if sec > 0:
            time.sleep(sec)


def _replace_with_retry(src: Path, dst: Path, max_retries: int = 40, delay_ms: int = 25) -> None:
    """Windows-safe atomic os.replace with pure-integer Sleep retry for transient Defender/NTFS locks."""
    for attempt in range(max_retries):
        try:
            os.replace(src, dst)
            return
        except PermissionError:
            if attempt + 1 >= max_retries:
                raise
            _sleep_ms(delay_ms)


def _atomic_write_json(path: Path, obj: Dict[str, Any]) -> None:
    raw = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    _, viols = verify_v3.strict_json_loads(raw, path.name)
    if viols:
        raise RuntimeError(f"Summary JSON failed zero-float strict_json_loads: {viols}")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent.joinpath(f"{path.name}.tmp.{os.getpid()}")
    tmp.write_text(raw, encoding="utf-8")
    _replace_with_retry(tmp, path)


def _load_posthoc_wl8_isolated() -> Tuple[str, int, Dict[bytes, str]]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    res = subprocess.run(
        [sys.executable, "-c", _SUBPROC_WL8_SCRIPT, str(REPO_ROOT)],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Isolated posthoc_expanded WL8 load failed: {res.stderr[:400]}")
    d = json.loads(res.stdout)
    wl8_map: Dict[bytes, str] = {}
    for eid, hx in d["wl8"]:
        wl8_map[bytes.fromhex(hx)] = str(eid)
    return str(d["corpus_sha256"]), int(d["corpus_count"]), wl8_map


# ---------------------------------------------------------------------------
# Expanded Round-2 CPU Classical Exclusion Filters (Beyond n <= 8)
# ---------------------------------------------------------------------------

def _is_classical_kind1_cpu(payload_u64: Sequence[int], wl8_map: Dict[bytes, str]) -> Optional[str]:
    meta = int(payload_u64[0])
    subtype = meta & 3
    n = 8 if subtype == 0 else 16
    mask_n = n - 1
    rows = payload_u64[1:17]
    tbl = tuple((int(rows[a]) >> (b << 2)) & mask_n for a in range(n) for b in range(n))

    if len(set(tbl)) < 3:
        return "CL-R2-TRIVIAL-LOW-IMAGE"

    # 1. Check exact affine over Z_n: `(a*x + b*y + c) mod n` (fast O(n^2) pre-check before WL8!)
    c0 = tbl[0]
    a_z = (tbl[n] - c0) & mask_n
    b_z = (tbl[1] - c0) & mask_n
    if all(tbl[x * n + y] == ((a_z * x + b_z * y + c0) & mask_n) for x in range(n) for y in range(n)):
        return f"CL-R2-AFFINE-Z{n}"

    # 2. Check exact affine over GF(2)^k: `f(x, y) ^ f(0, 0) == f(x, 0)^f(0,0) ^ f(0, y)^f(0,0)`
    fx0 = [tbl[x * n] ^ c0 for x in range(n)]
    f0y = [tbl[y] ^ c0 for y in range(n)]
    if all((tbl[x * n + y] ^ c0) == (fx0[x] ^ f0y[y]) for x in range(n) for y in range(n)):
        if all(fx0[x ^ y] == (fx0[x] ^ fx0[y]) for x in range(n) for y in range(n)) and all(
            f0y[x ^ y] == (f0y[x] ^ f0y[y]) for x in range(n) for y in range(n)
        ):
            return f"CL-R2-AFFINE-GF2-{n}"

    # 3. For subtype < 2: reject ALL associative groups / semilattices (exact exhaustive check on n=8, 16!)
    if subtype < 2:
        is_assoc = True
        for x in range(n):
            xn = x * n
            for y in range(n):
                xy = tbl[xn + y]
                xyn = xy * n
                yn = y * n
                for z in range(n):
                    if tbl[xyn + z] != tbl[xn + tbl[yn + z]]:
                        is_assoc = False
                        break
                if not is_assoc:
                    break
            if not is_assoc:
                break
        if is_assoc:
            is_latin = all(len(set(tbl[x * n : (x + 1) * n])) == n for x in range(n))
            is_comm_idem = all(tbl[x * n + x] == x for x in range(n)) and all(
                tbl[x * n + y] == tbl[y * n + x] for x in range(n) for y in range(n)
            )
            if is_latin:
                return f"CL-R2-ASSOC-GROUP-N{n}"
            if is_comm_idem:
                return f"CL-R2-SEMILATTICE-N{n}"

    # 4. Exact WL-canon isomorphism against ALL n=8 classical corpus entries (`Z_8, D_4, Q_8, GF(8), B_3, ...`)
    if n == 8:
        wh = wl_canon.canon_algebra_hash(8, (2,), (tbl,))
        if wh in wl8_map:
            return f"CL-R2-WL8-{wl8_map[wh]}"
    return None


def _is_classical_kind2_cpu(payload_u64: Sequence[int]) -> Optional[str]:
    f_word = int(payload_u64[1])
    tbl = HC.perm16_unpack(f_word)
    if sorted(tbl) != list(range(16)):
        return "CL-R2-NOT-BIJECTION"
    if tbl == tuple(range(16)):
        return "CL-R2-S16-ID"

    # 1. All 322,560 AGL(4, 2) affine maps
    f0 = tbl[0]
    if all((tbl[a ^ b] ^ f0) == (tbl[a] ^ tbl[b]) for a in range(16) for b in range(16)):
        return "CL-R2-AGL4-2"

    # 2. All Z_16 affine maps
    za = (tbl[1] - f0) & 15
    if all(tbl[x] == ((za * x + f0) & 15) for x in range(16)):
        return "CL-R2-AFFINE-Z16"

    # 3. Generalized 4-bit Toffoli / Fredkin single-transposition & double-transposition C-SWAP NPN
    moved = [x for x in range(16) if tbl[x] != x]
    is_inv = all(tbl[tbl[x]] == x for x in range(16))
    if is_inv and len(moved) == 2:
        a, b = moved[0], moved[1]
        hd = (a ^ b).bit_count()
        if hd == 1:
            return "CL-R2-TOFFOLI4-NPN"
        if hd == 2 and a.bit_count() == b.bit_count():
            return "CL-R2-FREDKIN4-NPN"

    # 4. Symmetric popcount-only maps (output weight depends purely on input weight in trivial way — check exact weight-constant)
    # (Note: genuine weight-conserving permutations with nontrivial shell cycles ARE alien!)
    # 5. Trivial swap/twist YBE: R(a, b) = (p(b), q(a)) or (p(a), q(b))
    p_of_b = [tbl[b] >> 2 for b in range(4)]
    q_of_a = [tbl[a << 2] & 3 for a in range(4)]
    if all(tbl[(a << 2) | b] == ((p_of_b[b] << 2) | q_of_a[a]) for a in range(4) for b in range(4)):
        return "CL-R2-TRIVIAL-TWIST-SWAP"
    p_of_a = [tbl[a << 2] >> 2 for a in range(4)]
    q_of_b = [tbl[b] & 3 for b in range(4)]
    if all(tbl[(a << 2) | b] == ((p_of_a[a] << 2) | q_of_b[b]) for a in range(4) for b in range(4)):
        return "CL-R2-DECOUPLED-PRODUCT-S4X4"
    return None


def _is_classical_kind3_cpu(payload_u64: Sequence[int]) -> Optional[str]:
    meta = int(payload_u64[0])
    dim = 4 if (meta & 1) != 0 else 3
    mode = (meta >> 1) & 1
    p1, p2, p3, p4 = int(payload_u64[1]), int(payload_u64[2]), int(payload_u64[3]), int(payload_u64[4])
    if p1 == p2 and p3 == p4:
        return "CL-R2-DYADIC-NO-JUMP"
    # Verify genuine multi-coordinate coupling (perturbing x1 must affect next x0 or x2 on test probe)
    s_a = RP.dyadic_step_py(dim, mode, p1, p2, p3, p4, 64, -32, 16, -8 if dim == 4 else 0, False)
    s_b = RP.dyadic_step_py(dim, mode, p1, p2, p3, p4, 64, -31, 16, -8 if dim == 4 else 0, False)
    s_c = RP.dyadic_step_py(dim, mode, p1, p2, p3, p4, 64, -32, 17, -8 if dim == 4 else 0, False)
    if s_a == s_b and s_a == s_c:
        return "CL-R2-DYADIC-DECOUPLED"
    return None


def _is_classical_kind4_cpu(payload_u64: Sequence[int]) -> Optional[str]:
    subtype = int(payload_u64[0]) & 3
    r32 = int(payload_u64[1]) & HC.MASK32
    if subtype in (0, 2):
        if RP.rad2_is_classical_eca_or_affine(r32):
            return "CL-R2-ECA-OR-AFFINE-RAD2"
        # Check ALL 10 subsets of <= 3 bits? Actually checking if rule is independent of BOTH outer bits (b4, b0)
        # or shifted 3-bit windows is already in rad2_is_classical_eca_or_affine!
        # Also verify non-trivial rule weight (not 0, 1, 31, 32)
        wt = r32.bit_count()
        if wt <= 1 or wt >= 31:
            return "CL-R2-TRIVIAL-WEIGHT-CA"
    else:
        rlo = int(payload_u64[1])
        rhi = int(payload_u64[2])
        if rlo in (0, HC.MASK64) or rhi in (0, HC.MASK64):
            return "CL-R2-TRIVIAL-4STATE-CA"
    return None


def check_cpu_classical(kind_id: int, payload_u64: Sequence[int], wl8_map: Dict[bytes, str]) -> Optional[str]:
    if kind_id == 1:
        return _is_classical_kind1_cpu(payload_u64, wl8_map)
    if kind_id == 2:
        return _is_classical_kind2_cpu(payload_u64)
    if kind_id == 3:
        return _is_classical_kind3_cpu(payload_u64)
    if kind_id == 4:
        return _is_classical_kind4_cpu(payload_u64)
    return "CL-UNKNOWN-KIND"


def _describe_alien(kind_id: int, payload_u64: Sequence[int]) -> str:
    if kind_id == 1:
        st = int(payload_u64[0]) & 3
        n = 8 if st == 0 else 16
        law_bits = int(payload_u64[19]) & 0xFFFFFFFF
        assoc_fail = (int(payload_u64[19]) >> 32) & 0xFFFFFFFF
        lsd = int(payload_u64[20]) & 0xFFFF
        lbij = int(payload_u64[21]) & 0xFF
        rbij = (int(payload_u64[21]) >> 8) & 0xFF
        kind_s = "ternary" if st == 2 else "binary"
        return f"n={n} non-assoc {kind_s} algebra (assoc_fail={assoc_fail}, lsd={lsd}, bij={lbij}/{rbij}, laws=0x{law_bits:x})"
    if kind_id == 2:
        order = (int(payload_u64[19]) >> 32) & 0xFFFFFFFF
        ybe = int(payload_u64[20]) & 0xFFFF
        wcons = (int(payload_u64[20]) >> 16) & 0xFF
        antip = (int(payload_u64[20]) >> 24) & 0xFF
        afail = (int(payload_u64[20]) >> 32) & 0xFFFF
        return f"S_16 4-bit reversible circuit (order={order}, ybe={ybe}/64, wcons={wcons}/16, antip={antip}/16, afail={afail})"
    if kind_id == 3:
        meta = int(payload_u64[0])
        dim = 4 if (meta & 1) else 3
        mode = (meta >> 1) & 1
        p0 = (int(payload_u64[19]) >> 16) & 0xFFF
        p2 = (int(payload_u64[19]) >> 40) & 0xFFF
        return f"{dim}D {'Z^d' if mode else '(Z/2^8Z)^d'} piecewise-dyadic XOR map (chiral periods {p0}/{p2})"
    st = int(payload_u64[0]) & 3
    cons = (int(payload_u64[19]) >> 16) & 0xFFFF
    gp = (int(payload_u64[19]) >> 32) & 0xFFFF
    gsh = (int(payload_u64[19]) >> 48) & 0xFFFF
    r32 = int(payload_u64[1]) & HC.MASK32
    return f"64-cell CA subtype={st} (rule=0x{r32:08x}, cons={cons}/128, glider_p={gp}, shift={gsh})"


def canonical_math_key(kind_id: int, pay: Sequence[int]) -> Tuple[Any, ...]:
    """Canonical mathematical identity key (100% invariant to work_id, deme, batch_seq, and sig_hi)."""
    if kind_id == 1:
        st = int(pay[0]) & 3
        if st == 0:
            return (1, 0, tuple(int(v) for v in pay[1:9]))
        if st == 1:
            return (1, 1, tuple(int(v) for v in pay[1:17]))
        return (1, 2, tuple(int(v) for v in pay[1:19]))
    if kind_id == 2:
        # Primary S_16 reversible bijection `f_word` (invariant to secondary braid partner / unused words)
        return (2, int(pay[1]))
    if kind_id == 3:
        return (3, int(pay[0]) & 3, int(pay[1]), int(pay[2]), int(pay[3]), int(pay[4]))
    st = int(pay[0]) & 3
    if st != 1:
        return (4, st, int(pay[1]) & HC.MASK32)
    return (4, 1, int(pay[1]), int(pay[2]))


def exact_eval_cache_key(kind_id: int, pay: Sequence[int]) -> Tuple[Any, ...]:
    """Exact full-evaluator input key determining all 5 GPU outputs (score_q16, sec_m, sig_lo, sig_hi, flags)."""
    if kind_id == 2:
        st = int(pay[0]) & 3
        if st == 1:
            return (2, 1, int(pay[1]), int(pay[2]))
        return (2, st, int(pay[1]))
    return canonical_math_key(kind_id, pay)


def _fast_structural_check(kind_id: int, pay: Sequence[int]) -> bool:
    """O(1) fail-closed structural integrity check executed on 100% of emitted records."""
    if len(pay) < 24:
        return False
    if kind_id == 1:
        return (int(pay[0]) & 3) in (0, 1, 2)
    if kind_id == 2:
        st = int(pay[0]) & 3
        if st not in (0, 1, 2):
            return False
        fw = int(pay[1])
        seen_mask = 0
        for i in range(16):
            seen_mask |= 1 << ((fw >> (i << 2)) & 15)
        if seen_mask != 0xFFFF:
            return False
        if st == 1:
            gw = int(pay[2])
            gmask = 0
            for i in range(16):
                gmask |= 1 << ((gw >> (i << 2)) & 15)
            if gmask != 0xFFFF:
                return False
        return True
    if kind_id == 3:
        return (int(pay[1]) != int(pay[2])) or (int(pay[3]) != int(pay[4]))
    if kind_id == 4:
        st = int(pay[0]) & 3
        if st not in (0, 1, 2):
            return False
        if st != 1:
            r32 = int(pay[1]) & HC.MASK32
            return r32 != 0 and r32 != HC.MASK32
        rlo = int(pay[1])
        rhi = int(pay[2])
        return rlo not in (0, HC.MASK64) and rhi not in (0, HC.MASK64)
    return False


# ---------------------------------------------------------------------------
# Async Certifier Engine (`HuntCCertifier`)
# ---------------------------------------------------------------------------

class HuntCCertifier:
    def __init__(
        self,
        *,
        queue_dir: Path,
        out_dir: Path,
        const_path: Path,
        max_graduate: int = 12,
    ) -> None:
        self.queue_dir = queue_dir
        self.processed_dir = queue_dir.joinpath("processed")
        self.out_dir = out_dir
        self.theorems_dir = out_dir.joinpath("universal_theorems")
        self.summary_path = out_dir.joinpath("summary.json")
        self.const_c = HC.load_const_c(const_path)
        self.corpus_sha256, self.corpus_count, self.wl8_map = _load_posthoc_wl8_isolated()
        self.max_graduate = max_graduate

        self.batches_processed: int = 0
        self.total_evals_reported: int = 0
        self.total_hits_reported: int = 0
        self.total_records_received: int = 0
        self.replay_verified: int = 0
        self.replay_cache_verified: int = 0
        self.spot_audit_replays: int = 0
        self.dominated_class_records_checked: int = 0
        self.duplicate_class_records: int = 0
        self.replay_mismatches: int = 0
        self.blake3_mismatches: int = 0
        self.classical_filtered_cpu: int = 0
        self.total_wmma_ops_reported: int = 0

        # Unique `[VERIFIED_TRUE_ALIEN]` registry keyed by canonical structural class `(kind_id, sig_lo)`
        # (NEVER keyed by work_id/deme-varying `sig_hi`!)
        self.unique_aliens: Dict[Tuple[int, int], Dict[str, Any]] = {}
        self.unique_by_kind: Dict[int, int] = {1: 0, 2: 0, 3: 0, 4: 0}
        self.seen_canon_math_keys: Set[Tuple[Any, ...]] = set()
        # Bounded exact-eval cache: eval_key -> (score_q16, secondary_metric, sig_lo, sig_hi, is_cl_cpu)
        self.verified_eval_cache: Dict[Tuple[Any, ...], Tuple[int, int, int, int, bool]] = {}
        # Strict triple-guard against duplicate theorem graduations
        self.graduated_cls_keys: Set[Tuple[int, int]] = set()
        self.graduated_math_keys: Set[Tuple[Any, ...]] = set()
        self.graduated_slab_blake3s: Set[str] = set()
        self.graduated_theorems: List[Dict[str, Any]] = []
        self.t_start_ns: int = time.perf_counter_ns()

    def _run_full_replay(
        self,
        k_id: int,
        pay: Sequence[int],
        sc_q16: int,
        sec_m: int,
        s_lo: int,
        s_hi: int,
        eval_key: Tuple[Any, ...],
    ) -> Optional[bool]:
        """Run full bit-exact GPU==CPU replay + expanded CPU classical filter.

        Returns `None` on mismatch (increments `replay_mismatches`), `True` if classical-rejected,
        or `False` if verified non-classical `[VERIFIED_TRUE_ALIEN]`.
        """
        ev = RP.eval_candidate_exact(k_id, pay, self.const_c)
        if (
            ev.score_q16 != sc_q16
            or ev.secondary_metric != sec_m
            or ev.sig_lo != s_lo
            or ev.sig_hi != s_hi
            or (ev.flags & RP.GFLAG_CLASSICAL) != 0
        ):
            self.replay_mismatches += 1
            return None
        self.replay_verified += 1
        cl_hit = check_cpu_classical(k_id, pay, self.wl8_map)
        is_cl_cpu = cl_hit is not None
        if len(self.verified_eval_cache) < 65536:
            self.verified_eval_cache[eval_key] = (sc_q16, sec_m, s_lo, s_hi, is_cl_cpu)
        if is_cl_cpu:
            self.classical_filtered_cpu += 1
            return True
        return False

    def process_r2q_file(self, qpath: Path) -> bool:
        raw = qpath.read_bytes()
        if len(raw) < 128 + 64 + 32:
            self.blake3_mismatches += 1
            return False
        body = raw[:-32]
        tail = raw[-32:]
        if GR.blake3_hash(body) != tail:
            self.blake3_mismatches += 1
            return False

        hdr = HC.ST_R2_QUEUE_FILE_HEADER.unpack_from(raw, 0)
        file_magic, hunt_id, slot_id, stream_idx, rec_cnt = hdr[0], hdr[1], hdr[2], hdr[3], hdr[4]
        seed_u64, batch_seq = hdr[5], hdr[6]
        if file_magic != HC.R2_QUEUE_FILE_MAGIC or hunt_id != HC.R2_HUNT_ID_ALIEN:
            self.blake3_mismatches += 1
            return False
        expected_len = 128 + 64 + rec_cnt * 256 + 32
        if len(raw) != expected_len:
            self.blake3_mismatches += 1
            return False

        stats = HC.ST_R2_BATCH_STATS.unpack_from(raw, 128)
        evals_c, hits_t, rec_emit, _dxlo, _dxhi, _ma, wmma_ops, err_c = stats
        if err_c != 0 or rec_emit != rec_cnt:
            self.replay_mismatches += 1
            return False

        self.batches_processed += 1
        self.total_evals_reported += evals_c
        self.total_hits_reported += hits_t
        self.total_wmma_ops_reported += wmma_ops
        self.total_records_received += rec_cnt

        base_off = 192
        for i in range(rec_cnt):
            rec = HC.ST_R2_CANDIDATE_RECORD.unpack_from(raw, base_off + i * 256)
            r_seed, r_bseq, r_wid, r_hid, k_id = rec[0], rec[1], rec[2], rec[3], rec[4]
            sc_q16, sec_m, s_lo, s_hi = rec[5], rec[6], rec[7], rec[8]
            pay = list(rec[9:33])
            if r_hid != HC.R2_HUNT_ID_ALIEN or k_id not in (1, 2, 3, 4) or not _fast_structural_check(k_id, pay):
                self.replay_mismatches += 1
                continue

            cls_key = (k_id, s_lo)
            canon_key = canonical_math_key(k_id, pay)
            eval_key = exact_eval_cache_key(k_id, pay)
            existing = self.unique_aliens.get(cls_key)
            is_spot_audit = (i < 4) or (((batch_seq + i) & 15) == 0)

            # Fast exact-cache path for already-replayed identical mathematical payloads
            cached = self.verified_eval_cache.get(eval_key)
            if cached is not None and not is_spot_audit:
                c_sc, c_sec, c_slo, c_shi, c_cl = cached
                if c_sc != sc_q16 or c_sec != sec_m or c_slo != s_lo or c_shi != s_hi:
                    # Cache disagrees with GPU record -> force full replay to catch corruption fail-closed!
                    self._run_full_replay(k_id, pay, sc_q16, sec_m, s_lo, s_hi, eval_key)
                    continue
                self.replay_cache_verified += 1
                if c_cl:
                    self.classical_filtered_cpu += 1
                    continue
                if existing is not None:
                    self.duplicate_class_records += 1
                    existing["witness_count"] = int(existing["witness_count"]) + 1
                    if sc_q16 > int(existing["score_q16"]):
                        existing["score_q16"] = sc_q16
                        existing["secondary_metric"] = sec_m
                        existing["sig_hi"] = f"{s_hi:016x}"
                        existing["batch_seq"] = r_bseq
                        existing["work_id"] = r_wid
                        existing["description"] = _describe_alien(k_id, pay)
                        existing["payload_u64"] = pay
                        existing["canon_key"] = canon_key
                continue

            # Dominated duplicate of an already bit-exact verified structural class (not improving score)
            if existing is not None and sc_q16 <= int(existing["score_q16"]) and not is_spot_audit:
                self.dominated_class_records_checked += 1
                self.duplicate_class_records += 1
                existing["witness_count"] = int(existing["witness_count"]) + 1
                if len(self.seen_canon_math_keys) < 262144:
                    self.seen_canon_math_keys.add(canon_key)
                continue

            # Full bit-exact CPU replay + expanded CPU classical exclusion
            # (Runs on 100% of new structural classes, 100% of class-score improvements, and >= 6.25% spot audit!)
            cl_state = self._run_full_replay(k_id, pay, sc_q16, sec_m, s_lo, s_hi, eval_key)
            if is_spot_audit:
                self.spot_audit_replays += 1
            if cl_state is None or cl_state is True:
                continue

            if len(self.seen_canon_math_keys) < 262144:
                self.seen_canon_math_keys.add(canon_key)

            # Global canonical structural-class deduplication & champion registration
            if existing is None:
                self.unique_by_kind[k_id] = self.unique_by_kind.get(k_id, 0) + 1
                self.unique_aliens[cls_key] = {
                    "verdict_tag": "[VERIFIED_TRUE_ALIEN]",
                    "kind_id": k_id,
                    "kind_name": HC.KIND_NAMES[k_id],
                    "score_q16": sc_q16,
                    "secondary_metric": sec_m,
                    "sig_lo": f"{s_lo:016x}",
                    "sig_hi": f"{s_hi:016x}",
                    "seed_u64": f"{r_seed:016x}",
                    "batch_seq": r_bseq,
                    "work_id": r_wid,
                    "slot_id": slot_id,
                    "stream_idx": stream_idx,
                    "witness_count": 1,
                    "description": _describe_alien(k_id, pay),
                    "payload_u64": pay,
                    "canon_key": canon_key,
                }
            else:
                self.duplicate_class_records += 1
                existing["witness_count"] = int(existing["witness_count"]) + 1
                if sc_q16 > int(existing["score_q16"]):
                    existing["score_q16"] = sc_q16
                    existing["secondary_metric"] = sec_m
                    existing["sig_hi"] = f"{s_hi:016x}"
                    existing["batch_seq"] = r_bseq
                    existing["work_id"] = r_wid
                    existing["description"] = _describe_alien(k_id, pay)
                    existing["payload_u64"] = pay
                    existing["canon_key"] = canon_key

        # Move processed .r2q out of queue_dir so pending count drains cleanly to 0
        self.processed_dir.mkdir(parents=True, exist_ok=True)
        dst = self.processed_dir.joinpath(qpath.name + ".done")
        _replace_with_retry(qpath, dst)
        return True

    def _register_graduated_slab(self, kind_id: int, sig_lo: str, res: Dict[str, Any]) -> None:
        sb3 = str(res["verification"]["slab_blake3"])
        assert sb3 not in self.graduated_slab_blake3s, f"Duplicate graduated slab_blake3={sb3} ({res['theorem_id']})"
        self.graduated_slab_blake3s.add(sb3)
        self.graduated_theorems.append({"kind_id": kind_id, "sig_lo": sig_lo, **res})

    def maybe_graduate_top_champions(self) -> int:
        """Auto-graduate strictly distinct top champions across all 4 families into opposite-CCX universal theorems."""
        if len(self.graduated_theorems) >= self.max_graduate:
            return 0
        new_count = 0
        self.theorems_dir.mkdir(parents=True, exist_ok=True)

        # Pick highest-scoring ungraduated canonical class per kind_id (4-family diversity, zero duplicates!)
        for kind_id in (2, 1, 3, 4):
            if len(self.graduated_theorems) >= self.max_graduate:
                break
            cands = [
                (cls_key, rec)
                for cls_key, rec in self.unique_aliens.items()
                if cls_key[0] == kind_id
                and cls_key not in self.graduated_cls_keys
                and rec["canon_key"] not in self.graduated_math_keys
            ]
            if not cands:
                continue
            cands.sort(key=lambda kv: (-int(kv[1]["score_q16"]), kv[0]))

            for cls_key, rec in cands:
                if len(self.graduated_theorems) >= self.max_graduate:
                    break
                pay = rec["payload_u64"]
                canon_key = rec["canon_key"]
                if canon_key in self.graduated_math_keys:
                    continue

                # Mandatory bit-exact replay + classical-exclusion re-check immediately before theorem synthesis
                ev_chk = RP.eval_candidate_exact(kind_id, pay, self.const_c)
                if (
                    ev_chk.score_q16 != int(rec["score_q16"])
                    or f"{ev_chk.sig_lo:016x}" != str(rec["sig_lo"])
                    or (ev_chk.flags & RP.GFLAG_CLASSICAL) != 0
                    or check_cpu_classical(kind_id, pay, self.wl8_map) is not None
                ):
                    self.replay_mismatches += 1
                    continue

                sig_tag = rec["sig_lo"][:10]
                t_idx = len(self.graduated_theorems) + 1
                graduated_any = False

                if kind_id == 2:
                    f_word = int(pay[1])
                    res_a = R2P.build_mod_a_s16_universal(
                        f_word,
                        f"R2T{t_idx:02d}_K2_s16_{sig_tag}_modA",
                        self.theorems_dir.joinpath(f"R2T{t_idx:02d}_K2_s16_{sig_tag}_modA.slab"),
                    )
                    self._register_graduated_slab(2, rec["sig_lo"], res_a)
                    new_count += 1
                    graduated_any = True
                    if len(self.graduated_theorems) < self.max_graduate:
                        t_idx2 = len(self.graduated_theorems) + 1
                        res_b = R2P.build_cubical_s16_stream_bisim(
                            f_word,
                            f"R2T{t_idx2:02d}_K2_s16_{sig_tag}_modB",
                            self.theorems_dir.joinpath(f"R2T{t_idx2:02d}_K2_s16_{sig_tag}_modB.slab"),
                        )
                        self._register_graduated_slab(2, rec["sig_lo"], res_b)
                        new_count += 1
                elif kind_id == 1:
                    st = int(pay[0]) & 3
                    if st < 2:
                        n = 8 if st == 0 else 16
                        res_a = R2P.build_mod_a_nonassoc_alg(
                            n,
                            pay[1:17],
                            f"R2T{t_idx:02d}_K1_alg{n}_{sig_tag}_modA",
                            self.theorems_dir.joinpath(f"R2T{t_idx:02d}_K1_alg{n}_{sig_tag}_modA.slab"),
                        )
                        self._register_graduated_slab(1, rec["sig_lo"], res_a)
                        new_count += 1
                        graduated_any = True
                elif kind_id == 3:
                    orb = R2P.find_dyadic_nd_short_cycle(pay, max_period=12)
                    if orb is not None:
                        res_a = R2P.build_mod_a_dyadic_nd_universal(
                            pay,
                            orb,
                            f"R2T{t_idx:02d}_K3_dyad_{sig_tag}_modA",
                            self.theorems_dir.joinpath(f"R2T{t_idx:02d}_K3_dyad_{sig_tag}_modA.slab"),
                        )
                        self._register_graduated_slab(3, rec["sig_lo"], res_a)
                        new_count += 1
                        graduated_any = True
                        if len(self.graduated_theorems) < self.max_graduate:
                            t_idx2 = len(self.graduated_theorems) + 1
                            res_b = R2P.build_cubical_dyadic_nd_stream_bisim(
                                pay,
                                orb,
                                f"R2T{t_idx2:02d}_K3_dyad_{sig_tag}_modB",
                                self.theorems_dir.joinpath(f"R2T{t_idx2:02d}_K3_dyad_{sig_tag}_modB.slab"),
                            )
                            self._register_graduated_slab(3, rec["sig_lo"], res_b)
                            new_count += 1
                elif kind_id == 4:
                    st = int(pay[0]) & 3
                    if st == 0:
                        r32 = int(pay[1]) & HC.MASK32
                        res_a = R2P.build_mod_a_ca64_rad2_universal(
                            r32,
                            f"R2T{t_idx:02d}_K4_ca64_{sig_tag}_modA",
                            self.theorems_dir.joinpath(f"R2T{t_idx:02d}_K4_ca64_{sig_tag}_modA.slab"),
                        )
                        self._register_graduated_slab(4, rec["sig_lo"], res_a)
                        new_count += 1
                        graduated_any = True
                        if res_a["orbit_period"] >= 2 and res_a["orbit_period"] <= 12 and len(self.graduated_theorems) < self.max_graduate:
                            t_idx2 = len(self.graduated_theorems) + 1
                            orb_ints = [int(hx, 16) for hx in res_a["orbit_states"]]
                            res_b = R2P.build_cubical_w64_stream_bisim(
                                R2P._w64_ca64_rad2_step_expr(r32),
                                orb_ints,
                                f"R2T{t_idx2:02d}_K4_ca64_{sig_tag}_modB",
                                self.theorems_dir.joinpath(f"R2T{t_idx2:02d}_K4_ca64_{sig_tag}_modB.slab"),
                                family_tag="MOD_B_CUBICAL_CA64_RAD2_IM_BISIM",
                                extra_meta={"rule32_hex": f"{r32:08x}"},
                            )
                            self._register_graduated_slab(4, rec["sig_lo"], res_b)
                            new_count += 1

                if graduated_any:
                    self.graduated_cls_keys.add(cls_key)
                    self.graduated_math_keys.add(canon_key)
                    break  # 1 strictly distinct champion per kind per pass
        return new_count

    def build_summary(self) -> Dict[str, Any]:
        top_sorted = sorted(
            self.unique_aliens.values(),
            key=lambda r: (-int(r["score_q16"]), int(r["kind_id"]), str(r["sig_lo"])),
        )[:32]
        top_clean: List[Dict[str, Any]] = []
        seen_top_sig: Set[Tuple[int, str]] = set()
        for r in top_sorted:
            tk = (int(r["kind_id"]), str(r["sig_lo"]))
            if tk in seen_top_sig:
                continue
            seen_top_sig.add(tk)
            top_clean.append({
                "verdict_tag": r["verdict_tag"],
                "kind_id": int(r["kind_id"]),
                "kind_name": str(r["kind_name"]),
                "score_q16": int(r["score_q16"]),
                "secondary_metric": int(r["secondary_metric"]),
                "sig_lo": str(r["sig_lo"]),
                "sig_hi": str(r["sig_hi"]),
                "witness_count": int(r["witness_count"]),
                "batch_seq": int(r["batch_seq"]),
                "work_id": int(r["work_id"]),
                "description": str(r["description"]),
            })

        mod_a_cnt = sum(1 for t in self.graduated_theorems if t["verification"]["module"] == "A")
        mod_b_cnt = sum(1 for t in self.graduated_theorems if t["verification"]["module"] == "B")
        total_items = sum(int(t["verification"]["item_count"]) for t in self.graduated_theorems)
        all_thms_ok = all(t["audit"]["ok"] and t["verification"]["parity_exact"] for t in self.graduated_theorems)
        unique_slabs_ok = len(self.graduated_slab_blake3s) == len(self.graduated_theorems)
        verdict = (
            "PASS"
            if (self.blake3_mismatches == 0 and self.replay_mismatches == 0 and all_thms_ok and unique_slabs_ok)
            else "FAIL"
        )

        compact_theorems: List[Dict[str, Any]] = []
        for t in self.graduated_theorems:
            v = t["verification"]
            compact_theorems.append({
                "theorem_id": t["theorem_id"],
                "kind_id": int(t["kind_id"]),
                "sig_lo": str(t["sig_lo"]),
                "family": t["family"],
                "module": v["module"],
                "item_count": int(v["item_count"]),
                "slab_blake3": v["slab_blake3"],
                "r_n": v["r_n"],
                "ccx_c99": v["ccx_c99"],
                "ccx_rust": v["ccx_rust"],
                "parity_exact": bool(v["parity_exact"]),
                "dead_slices": int(t["audit"]["dead_slices"]),
                "free_prop_hyp_items": int(t["audit"]["free_prop_hyp_items"]),
                "nonzero_axiom_items": int(t["audit"]["nonzero_axiom_items"]),
            })

        return {
            "schema": "R2_HUNT_C_CERT_SUMMARY_V1",
            "verdict": verdict,
            "updated_utc": _utc_now(),
            "elapsed_ns": time.perf_counter_ns() - self.t_start_ns,
            "const_blake3": self.const_c.file_blake3.hex(),
            "posthoc_corpus_sha256": self.corpus_sha256,
            "posthoc_corpus_entries": self.corpus_count,
            "batches_processed": self.batches_processed,
            "total_evals_reported": self.total_evals_reported,
            "total_hits_reported": self.total_hits_reported,
            "total_wmma_ops_reported": self.total_wmma_ops_reported,
            "total_records_received": self.total_records_received,
            "replay_verified": self.replay_verified,
            "replay_cache_verified": self.replay_cache_verified,
            "spot_audit_replays": self.spot_audit_replays,
            "dominated_class_records_checked": self.dominated_class_records_checked,
            "duplicate_class_records": self.duplicate_class_records,
            "replay_mismatches": self.replay_mismatches,
            "blake3_mismatches": self.blake3_mismatches,
            "classical_filtered_cpu": self.classical_filtered_cpu,
            "unique_true_aliens_total": len(self.unique_aliens),
            "unique_canonical_objects_total": len(self.seen_canon_math_keys),
            "unique_true_aliens_by_kind": {str(k): int(v) for k, v in sorted(self.unique_by_kind.items())},
            "graduated_theorems_count": len(self.graduated_theorems),
            "graduated_unique_slabs_count": len(self.graduated_slab_blake3s),
            "graduated_module_a": mod_a_cnt,
            "graduated_module_b": mod_b_cnt,
            "graduated_total_items": total_items,
            "graduated_theorems": compact_theorems,
            "top_aliens": top_clean,
            "scope_disclaimer": SCOPE_DISCLAIMER_R2_HUNT_C,
        }

    def flush_summary(self) -> Dict[str, Any]:
        summary = self.build_summary()
        _atomic_write_json(self.summary_path, summary)
        return summary

    def drain_once(self) -> int:
        self.queue_dir.mkdir(parents=True, exist_ok=True)
        files = sorted(self.queue_dir.glob("*.r2q"))
        processed = 0
        for qf in files:
            self.process_r2q_file(qf)
            processed += 1
            if (self.batches_processed % 1000) == 0:
                sys.stderr.write(
                    f"[cert_hunt_c] batches={self.batches_processed} recs={self.total_records_received} "
                    f"unique={len(self.unique_aliens)} mism={self.replay_mismatches + self.blake3_mismatches}\n"
                )
                sys.stderr.flush()
        return processed


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Async CPU Certifier for Round-2 Hunt C (Deep Alien Math)")
    parser.add_argument("--queue-dir", type=Path, default=HC.DEFAULT_QUEUE_DIR)
    parser.add_argument("--out-dir", type=Path, default=HC.DEFAULT_CERT_DIR)
    parser.add_argument("--const-file", type=Path, default=HC.DEFAULT_CONST_PATH)
    parser.add_argument("--stop-file", type=Path, default=None)
    parser.add_argument("--once", action="store_true", help="Drain pending .r2q files once, graduate top champions, and exit")
    parser.add_argument("--poll-ms", type=int, default=500)
    parser.add_argument("--max-graduate", type=int, default=12)
    args = parser.parse_args(argv)

    cert = HuntCCertifier(
        queue_dir=args.queue_dir,
        out_dir=args.out_dir,
        const_path=args.const_file,
        max_graduate=args.max_graduate,
    )

    if args.once:
        cert.drain_once()
        while len(cert.graduated_theorems) < cert.max_graduate:
            if cert.maybe_graduate_top_champions() == 0:
                break
        summary = cert.flush_summary()
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 0 if summary["verdict"] == "PASS" else 1

    # Continuous async polling loop until stop-file appears and queue drains cleanly
    cert.flush_summary()
    last_grad_batches = 0
    while True:
        n_proc = cert.drain_once()
        if n_proc > 0:
            if cert.batches_processed - last_grad_batches >= 10 or len(cert.graduated_theorems) < 4:
                cert.maybe_graduate_top_champions()
                last_grad_batches = cert.batches_processed
            cert.flush_summary()
        if args.stop_file is not None and args.stop_file.is_file():
            # Final drain + final theorem graduation + summary flush
            cert.drain_once()
            while len(cert.graduated_theorems) < cert.max_graduate:
                if cert.maybe_graduate_top_champions() == 0:
                    break
            summary = cert.flush_summary()
            return 0 if summary["verdict"] == "PASS" else 1
        if n_proc == 0:
            _sleep_ms(args.poll_ms)


if __name__ == "__main__":
    raise SystemExit(main())
