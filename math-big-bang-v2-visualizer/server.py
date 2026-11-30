"""Zero-dependency local HTTP server for the Math Big Bang v2 Live Visualizer.

Serves:
  * GET /                -> static/index.html (full interactive explorer)
  * GET /api/snapshot    -> live auto-discovered snapshot across repo & E:\\ drive
  * GET /api/file?id=... -> raw JSON payload for any auto-discovered receipt
  * GET /api/dossier?id= -> raw Markdown for any auto-discovered dossier / card
  * GET /api/health      -> lightweight server health + snapshot fingerprint

Bound strictly to 127.0.0.1 (local machine only), strictly read-only over all
math/evidence directories.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import threading
import time
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import scanner  # noqa: E402

STATIC_DIR = HERE / "static"
VENDOR_DIR = (STATIC_DIR / "vendor").resolve()
MIME_MAP = {
    ".css": "text/css; charset=utf-8",
    ".js": "application/javascript; charset=utf-8",
    ".woff2": "font/woff2",
    ".woff": "font/woff",
    ".ttf": "font/ttf",
    ".svg": "image/svg+xml",
}
START_TIME = time.time()
_SNAP_LOCK = threading.Lock()
_LAST_SNAP: dict | None = None
_LAST_SNAP_TS: float = 0.0
_CACHE_TTL_S: float = 1.5


def _get_snapshot_fast(force: bool = False) -> dict:
    global _LAST_SNAP, _LAST_SNAP_TS
    now = time.time()
    with _SNAP_LOCK:
        if not force and _LAST_SNAP is not None and (now - _LAST_SNAP_TS) < _CACHE_TTL_S:
            return _LAST_SNAP
        snap = scanner.build_snapshot()
        _LAST_SNAP = snap
        _LAST_SNAP_TS = time.time()
        return snap


class VisualizerHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt: str, *args) -> None:
        # Quiet logging; print errors only
        if args and str(args[1]).startswith(("4", "5")):
            sys.stderr.write(f"[viz] {self.address_string()} - {fmt % args}\n")

    def _send_bytes(self, code: int, content_type: str, payload: bytes) -> None:
        self.send_response(code)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "http://127.0.0.1")
        self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
        self.end_headers()
        self.wfile.write(payload)

    def _send_json(self, code: int, obj: object) -> None:
        raw = json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        self._send_bytes(code, "application/json; charset=utf-8", raw)

    def do_OPTIONS(self) -> None:
        self._send_bytes(HTTPStatus.NO_CONTENT, "text/plain", b"")

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path
        qs = parse_qs(parsed.query)

        if path == "/favicon.ico":
            self._send_bytes(HTTPStatus.NO_CONTENT, "image/x-icon", b"")
            return

        if path in ("/", "/index.html"):
            idx = STATIC_DIR / "index.html"
            if not idx.exists():
                self._send_bytes(404, "text/plain; charset=utf-8", b"index.html missing")
                return
            self._send_bytes(200, "text/html; charset=utf-8", idx.read_bytes())
            return

        if path.startswith("/vendor/"):
            rel = path[len("/vendor/"):].lstrip("/")
            target = (VENDOR_DIR / rel).resolve()
            if not str(target).startswith(str(VENDOR_DIR)) or not target.is_file():
                self._send_bytes(404, "text/plain; charset=utf-8", b"asset not found")
                return
            ctype = MIME_MAP.get(target.suffix.lower(), "application/octet-stream")
            data = target.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.send_header("Access-Control-Allow-Origin", "http://127.0.0.1")
            self.end_headers()
            self.wfile.write(data)
            return

        if path == "/api/health":
            snap = _get_snapshot_fast(force=False)
            self._send_json(
                200,
                {
                    "ok": True,
                    "pid": os.getpid(),
                    "uptime_s": int(time.time() - START_TIME),
                    "snapshot_hash": snap["snapshot_hash"],
                    "scan_ms": snap["scan_ms"],
                    "kpis": snap["kpis"],
                },
            )
            return

        if path == "/api/snapshot":
            force = qs.get("force", ["0"])[0] == "1"
            snap = _get_snapshot_fast(force=force)
            self._send_json(200, snap)
            return

        if path == "/api/file":
            fid = qs.get("id", [""])[0]
            if not fid:
                self._send_json(400, {"error": "missing id"})
                return
            res = scanner.get_allowlisted_json(fid)
            if res is None:
                self._send_json(404, {"error": "file not found"})
                return
            self._send_json(200, res)
            return

        if path == "/api/dossier":
            did = qs.get("id", [""])[0]
            if not did:
                self._send_json(400, {"error": "missing id"})
                return
            res = scanner.get_allowlisted_doc(did)
            if res is None:
                self._send_json(404, {"error": "dossier not found"})
                return
            self._send_json(200, res)
            return

        self._send_json(404, {"error": "unknown route"})


def main() -> None:
    ap = argparse.ArgumentParser(description="Math Big Bang v2 Live Explorer Server")
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8799)
    args = ap.parse_args()

    # Warm initial scan
    snap = _get_snapshot_fast(force=True)
    print(
        f"[MathBigBang-Visualizer] Listening on http://{args.host}:{args.port} "
        f"(initial scan {snap['scan_ms']} ms, rounds={','.join(snap['kpis']['rounds_discovered'])}, "
        f"{snap['kpis']['discovered_json_files']} JSON files, "
        f"{snap['kpis']['dag_nodes']} DAG nodes, {snap['kpis']['total_slab_certificates']} .slab certs)",
        flush=True,
    )
    httpd = ThreadingHTTPServer((args.host, args.port), VisualizerHandler)
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        httpd.server_close()


if __name__ == "__main__":
    main()
