"""Parse live Nov-2026 Brouwer Andw.html + binary-1.html + arXiv:2606.00290 open tables."""

from __future__ import annotations

import json
import re
from pathlib import Path

P3 = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")


def parse_brouwer_andw() -> None:
    txt = P3.joinpath("brouwer_andw.html").read_text(encoding="utf-8")
    entries = []
    for d_val in (6, 8, 10, 12, 14):
        pos = txt.find(f'id="d{d_val}"')
        if pos < 0:
            pos = txt.find(f'name="d{d_val}"')
        if pos < 0:
            continue
        tstart = txt.find("<table", pos)
        tend = txt.find("</table>", tstart)
        tbl = txt[tstart:tend]
        rows = re.findall(r"<tr[^>]*>(.*?)</tr>", tbl, flags=re.S | re.I)
        ws = []
        for r_i, row in enumerate(rows):
            cells = re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", row, flags=re.S | re.I)
            if not cells:
                continue
            c0 = re.sub(r"<[^>]+>", "", cells[0]).strip()
            if r_i == 0 or not re.match(r"^\d+$", c0):
                cand_ws = []
                for c in cells[1:]:
                    ct = re.sub(r"<[^>]+>", "", c).strip()
                    m = re.search(r"(\d+)", ct)
                    cand_ws.append(int(m.group(1)) if m else None)
                if sum(1 for x in cand_ws if x is not None) >= 3:
                    ws = cand_ws
                continue
            n_val = int(c0)
            if n_val > 32:
                continue
            for c_idx, cell in enumerate(cells[1:]):
                if c_idx >= len(ws) or ws[c_idx] is None:
                    continue
                w_val = ws[c_idx]
                ct = re.sub(r"<[^>]+>", " ", cell)
                ct = re.sub(r"\s+", " ", ct).strip()
                # Match "lb ... - ub" (allow footnote tags/spaces between lb and dash)
                m_rng = re.match(r"^(\d+)[^\d-]*[-–]\s*(\d+)", ct)
                if m_rng:
                    lb, ub = int(m_rng.group(1)), int(m_rng.group(2))
                    href = re.search(r'href="([^"]+)"', cell)
                    is_new = 'class="nw"' in cell or "nw" in cell[:40]
                    entries.append(
                        {
                            "n": n_val,
                            "d": d_val,
                            "w": w_val,
                            "lb": lb,
                            "ub": ub,
                            "gap": ub - lb,
                            "ratio": round(ub / max(lb, 1), 3),
                            "is_nw": is_new,
                            "raw": ct[:45],
                            "href": href.group(1) if href else None,
                        }
                    )
    # Sweet-spot for 4096-warp GPU Bit-Swap Tabu (n <= 32, M in 40..420, d in 8..14, wide gap!)
    sweet = [e for e in entries if 20 <= e["n"] <= 32 and e["d"] in (8, 10, 12, 14) and 40 <= e["lb"] <= 420 and e["gap"] >= 6]
    # Also check UNTOUCHED (not class='nw') entries with huge gaps!
    sweet.sort(key=lambda e: (e["is_nw"], -e["ratio"], e["lb"]))
    print(f"Total open A(n,d,w) (n<=32): {len(entries)} | sweet-spot (40<=lb<=420, d>=8): {len(sweet)}")
    print("\n--- TOP 30 SWEET-SPOT LIVE NOV-2026 TARGETS (untouched high-gap first!) ---")
    for e in sweet[:30]:
        nw = "NEW26" if e["is_nw"] else "OLD  "
        print(
            f"  [{nw}] A({e['n']:2d},{e['d']:2d},{e['w']:2d}): {e['lb']:3d} - {e['ub']:4d} "
            f"(gap={e['gap']:4d}, x{e['ratio']:.2f}) | {e['raw']:32s} | href={e['href']}"
        )
    # Also print ALL entries with d=10,12 and 40<=lb<=260 (our fastest GPU regime!)
    fast = [e for e in entries if 21 <= e["n"] <= 32 and e["d"] in (10, 12) and 40 <= e["lb"] <= 260 and e["gap"] >= 8]
    fast.sort(key=lambda e: (e["lb"], -e["gap"]))
    print(f"\n--- FAST-GPU REGIME (d in 10,12, 40<=lb<=260): {len(fast)} entries ---")
    for e in fast[:35]:
        nw = "NEW26" if e["is_nw"] else "OLD  "
        print(
            f"  [{nw}] A({e['n']:2d},{e['d']:2d},{e['w']:2d}): {e['lb']:3d} - {e['ub']:4d} "
            f"(gap={e['gap']:4d}, x{e['ratio']:.2f}) | {e['raw']:32s} | href={e['href']}"
        )
    P3.joinpath("brouwer_andw_live.json").write_text(json.dumps({"all": entries, "sweet": sweet, "fast": fast}, indent=2), encoding="utf-8")


def parse_induc6_open() -> None:
    txt = P3.joinpath("induc6_html.html").read_text(encoding="utf-8")
    # Print Table 2 and Table 3 rows cleanly
    tables = re.findall(r"<table[^>]*>(.*?)</table>", txt, flags=re.S | re.I)
    for ti, t in enumerate(tables):
        ct = re.sub(r"<[^>]+>", " ", t)
        ct = re.sub(r"\s+", " ", ct).strip()
        if "≤ λ" in ct or "λ ≤" in ct or "≤λ" in ct:
            print(f"\n=== arXiv:2606.00290 OPEN/CONJECTURE TABLE #{ti} ===")
            rows = re.findall(r"<tr[^>]*>(.*?)</tr>", t, flags=re.S | re.I)
            for row in rows:
                cells = [re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", c)).strip() for c in re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", row, flags=re.S | re.I)]
                print("  | ".join(c[:30] for c in cells))


if __name__ == "__main__":
    parse_brouwer_andw()
    parse_induc6_open()
