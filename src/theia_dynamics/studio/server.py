"""theia_dynamics.studio.server -- Offline Zero-CDN HTTP Server & Dynamic Spoke Plugin Host.

Renders the warm-tungsten Studio single-document HTML in-memory by stitching `ui/shell.html`,
`ui/core.css`, `ui/core_bench.js`, and every discovered `TheiaSpoke`'s `SpokeDrawerSpec`
(`css_fragment`, `html_fragment`, `js_fragment`, tab buttons, and Domain Switcher pills)
without external CDNs or bundlers.
"""
from __future__ import annotations

import argparse
from html import escape as _html_escape
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import subprocess
import threading
import time
from typing import Any, Callable, Sequence
import webbrowser

from ..core.schema import THEIA_SCHEMA_VERSION, theia_check
from ..core.spokes import SpokeDrawerSpec, SpokeRoute, TheiaSpoke, discover_installed_spokes
from .museum_catalog import MUSEUM_CATALOG_PAYLOAD
from .core_api import (
    _get_morph_cache,
    api_action_gap_rehab,
    api_bptt,
    api_causal_safety,
    api_granularity_and_reversibility,
    api_inspect,
    api_inverse_graph_id,
    api_invert_one_step,
    api_phase_portrait,
    api_presets,
    api_return_map,
    api_spokes,
    api_step,
    api_strain_trajectory,
    api_structural_morphologies,
    api_synthesize_edit,
    api_tomography_suite,
)

_UI_DIR = Path(__file__).resolve().parent / "ui"


def _build_spoke_fragments(spokes: Sequence[TheiaSpoke]) -> dict[str, str]:
    pills: list[str] = []
    tabs: list[str] = []
    drawers: list[str] = []
    css_parts: list[str] = []
    js_parts: list[str] = []
    meta_rows: list[dict[str, Any]] = []

    for sp in spokes:
        m = sp.manifest
        sp_drawers: list[SpokeDrawerSpec] = list(sp.drawers())
        first_drawer = sp_drawers[0].drawer_id if sp_drawers else ""
        pills.append(
            f'<button class="domain-pill" data-spoke="{_html_escape(m.spoke_id)}" '
            f'data-first-drawer="{_html_escape(first_drawer)}" '
            f'title="{_html_escape(m.summary)}">{_html_escape(m.display_name)}</button>'
        )
        meta_rows.append(
            {
                "spoke_id": m.spoke_id,
                "display_name": m.display_name,
                "drawer_ids": [d.drawer_id for d in sp_drawers],
                "default_preset_id": sp_drawers[0].default_preset_id if sp_drawers else None,
            }
        )
        for dr in sp_drawers:
            did = _html_escape(dr.drawer_id)
            lbl = _html_escape(dr.tab_label)
            blurb = _html_escape(dr.audience_blurb)
            tabs.append(
                f'<button class="rtab spoke-rtab" data-tab="{did}" data-spoke="{_html_escape(m.spoke_id)}" '
                f'title="{blurb}">{lbl}</button>'
            )
            drawers.append(
                f'<div class="rbody spoke-rbody" id="tab-{did}" data-spoke="{_html_escape(m.spoke_id)}">\n'
                f'{dr.html_fragment}\n</div>'
            )
            if dr.css_fragment.strip():
                css_parts.append(f"/* Spoke {m.spoke_id}:{dr.drawer_id} */\n{dr.css_fragment}")
            if dr.js_fragment.strip():
                js_parts.append(
                    f"// Spoke {m.spoke_id}:{dr.drawer_id}\n"
                    f"(function(THEIA_STUDIO){{\n{dr.js_fragment}\n}})(window.THEIA_STUDIO);"
                )

    return {
        "pills": "\n".join(pills),
        "tabs": "\n".join(tabs),
        "drawers": "\n".join(drawers),
        "css": "\n".join(css_parts),
        "js": "\n".join(js_parts),
        "meta_json": json.dumps(meta_rows, separators=(",", ":")),
    }


def render_studio_html(spokes: Sequence[TheiaSpoke] | None = None) -> str:
    """Assemble the complete offline zero-CDN Studio HTML document with all discovered spoke drawers."""
    active = tuple(discover_installed_spokes()) if spokes is None else tuple(spokes)
    shell = (_UI_DIR / "shell.html").read_text(encoding="utf-8")
    core_css = (_UI_DIR / "core.css").read_text(encoding="utf-8")
    core_js = (_UI_DIR / "core_bench.js").read_text(encoding="utf-8")
    frags = _build_spoke_fragments(active)

    html = shell
    html = html.replace("/* THEIA_CORE_CSS */", core_css)
    html = html.replace("/* THEIA_SPOKE_CSS */", frags["css"])
    html = html.replace("<!-- THEIA_SPOKE_PILLS -->", frags["pills"])
    html = html.replace("<!-- THEIA_SPOKE_TABS -->", frags["tabs"])
    html = html.replace("<!-- THEIA_SPOKE_DRAWERS -->", frags["drawers"])
    html = html.replace("/* THEIA_SPOKE_META_JSON */", frags["meta_json"])
    html = html.replace("/* THEIA_CORE_JS */", core_js)
    html = html.replace("/* THEIA_SPOKE_JS */", frags["js"])
    return html


def render_start_here_html(spokes: Sequence[TheiaSpoke] | None = None) -> str:
    """Assemble the standalone clutter-free 'Start Here' hands-on walkthrough HTML document."""
    active = tuple(discover_installed_spokes()) if spokes is None else tuple(spokes)
    shell = (_UI_DIR / "start_here.html").read_text(encoding="utf-8")
    start_js = (_UI_DIR / "start_here.js").read_text(encoding="utf-8")
    frags = _build_spoke_fragments(active)

    museum_json = json.dumps(MUSEUM_CATALOG_PAYLOAD, separators=(",", ":"), ensure_ascii=False)
    html = shell.replace("/* THEIA_SPOKE_META_JSON */", frags["meta_json"])
    html = html.replace("/* THEIA_MUSEUM_CATALOG_JSON */", museum_json)
    html = html.replace("/* THEIA_START_HERE_JS */", start_js)
    return html


class StudioApp:
    """Testable in-process Studio application holding core + discovered spoke routes & UI."""

    def __init__(self, spokes: Sequence[TheiaSpoke] | None = None) -> None:
        self.spokes: tuple[TheiaSpoke, ...] = (
            tuple(discover_installed_spokes()) if spokes is None else tuple(spokes)
        )
        self.last_heartbeat: float = time.monotonic()
        self.shutdown_event = threading.Event()
        self._presets_payload: dict[str, Any] = api_presets(self.spokes)
        self._spokes_payload: dict[str, Any] = api_spokes(self.spokes)
        self._html_bytes: bytes = render_studio_html(self.spokes).encode("utf-8")
        self._start_html_bytes: bytes = render_start_here_html(self.spokes).encode("utf-8")
        icon_path = _UI_DIR / "theia_icon.ico"
        self._icon_bytes: bytes = icon_path.read_bytes() if icon_path.is_file() else b""

        self.get_routes: dict[str, Callable[[dict[str, Any]], dict[str, Any]]] = {
            "/api/presets": lambda _p: self._presets_payload,
            "/api/spokes": lambda _p: self._spokes_payload,
            "/api/museum": lambda _p: MUSEUM_CATALOG_PAYLOAD,
            "/api/health": lambda _p: {
                "status": "OK",
                "schema": THEIA_SCHEMA_VERSION,
                "n_presets": len(self._presets_payload["presets"]),
                "installed_spokes": [sp.manifest.spoke_id for sp in self.spokes],
            },
        }
        self.post_routes: dict[str, Callable[[dict[str, Any]], dict[str, Any]]] = {
            "/api/step": api_step,
            "/api/inspect": api_inspect,
            "/api/return_map": api_return_map,
            "/api/phase_portrait": api_phase_portrait,
            "/api/invert": api_invert_one_step,
            "/api/bptt": api_bptt,
            "/api/synthesize": api_synthesize_edit,
            "/api/granularity": api_granularity_and_reversibility,
            "/api/action_gap_rehab": api_action_gap_rehab,
            "/api/causal_safety": api_causal_safety,
            "/api/strain_trajectory": api_strain_trajectory,
            "/api/inverse_id": api_inverse_graph_id,
            "/api/tomography_suite": api_tomography_suite,
            "/api/structural_morphologies": api_structural_morphologies,
            "/api/spokes": lambda _p: self._spokes_payload,
        }

        for sp in self.spokes:
            for rt in sp.routes():
                self._register_spoke_route(rt)

    def _register_spoke_route(self, route: SpokeRoute) -> None:
        method = route.method.strip().upper()
        theia_check(method in ("GET", "POST"), "STUDIO-ROUTE-METHOD", f"Unsupported method {route.method!r}")
        table = self.get_routes if method == "GET" else self.post_routes
        table[route.path] = route.handler
        if route.legacy_alias:
            table[route.legacy_alias] = route.handler

    def handle_get(self, raw_path: str) -> tuple[int, str, bytes]:
        path = raw_path.split("?", 1)[0]
        if path in ("/start", "/start-here"):
            return int(HTTPStatus.OK), "text/html; charset=utf-8", self._start_html_bytes
        if path in ("/", "/index.html", "/workbench"):
            return int(HTTPStatus.OK), "text/html; charset=utf-8", self._html_bytes
        if path in ("/favicon.ico", "/theia_icon.ico"):
            return int(HTTPStatus.OK), "image/x-icon", self._icon_bytes
        fn = self.get_routes.get(path)
        if fn is None:
            body = json.dumps({"status": "NOT_FOUND", "path": path}, separators=(",", ":")).encode("utf-8")
            return int(HTTPStatus.NOT_FOUND), "application/json; charset=utf-8", body
        try:
            body = json.dumps(fn({}), separators=(",", ":")).encode("utf-8")
            return int(HTTPStatus.OK), "application/json; charset=utf-8", body
        except Exception as exc:
            body = json.dumps({"status": "ERROR", "error": str(exc)}, separators=(",", ":")).encode("utf-8")
            return int(HTTPStatus.BAD_REQUEST), "application/json; charset=utf-8", body

    def handle_post(self, raw_path: str, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
        path = raw_path.split("?", 1)[0]
        if path == "/api/heartbeat":
            self.last_heartbeat = time.monotonic()
            return int(HTTPStatus.OK), {"status": "OK"}
        if path == "/api/shutdown":
            self.shutdown_event.set()
            return int(HTTPStatus.OK), {"status": "BYE"}
        fn = self.post_routes.get(path)
        if fn is None:
            return int(HTTPStatus.NOT_FOUND), {"status": "NOT_FOUND", "path": path}
        try:
            return int(HTTPStatus.OK), fn(payload)
        except Exception as exc:
            return int(HTTPStatus.BAD_REQUEST), {"status": "ERROR", "error": str(exc)}


def _make_handler(app: StudioApp) -> type[BaseHTTPRequestHandler]:
    class _StudioHandler(BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            return

        def _send_bytes(self, code: int, content_type: str, data: bytes) -> None:
            self.send_response(code)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)

        def _read_json(self) -> dict[str, Any]:
            nbytes = int(self.headers.get("Content-Length", "0"))
            body = self.rfile.read(nbytes) if nbytes > 0 else b"{}"
            return json.loads(body.decode("utf-8"))

        def do_GET(self) -> None:
            code, ctype, data = app.handle_get(self.path)
            self._send_bytes(code, ctype, data)

        def do_POST(self) -> None:
            try:
                payload = self._read_json()
            except Exception as exc:
                raw = json.dumps({"status": "ERROR", "error": str(exc)}, separators=(",", ":")).encode("utf-8")
                self._send_bytes(int(HTTPStatus.BAD_REQUEST), "application/json; charset=utf-8", raw)
                return
            code, obj = app.handle_post(self.path, payload)
            raw = json.dumps(obj, separators=(",", ":")).encode("utf-8")
            self._send_bytes(code, "application/json; charset=utf-8", raw)

    return _StudioHandler


def create_studio_server(
    *,
    port: int = 0,
    spokes: Sequence[TheiaSpoke] | None = None,
) -> tuple[ThreadingHTTPServer, StudioApp]:
    """Create a configured `ThreadingHTTPServer` bound to `127.0.0.1:port` without starting the loop."""
    app = StudioApp(spokes=spokes)
    server = ThreadingHTTPServer(("127.0.0.1", int(port)), _make_handler(app))
    return server, app


def _find_app_browser() -> str | None:
    for p in (
        r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
    ):
        if os.path.isfile(p):
            return p
    return None


def launch_studio(
    *,
    port: int = 0,
    open_browser: bool = True,
    auto_exit_idle_s: float = 0.0,
    spokes: Sequence[TheiaSpoke] | None = None,
    mode: str = "start",
) -> None:
    """Start the offline THEIA Studio server and open Start Here (default) or the Full Workbench."""
    theia_check(mode in ("start", "workbench"), "STUDIO-LAUNCH-MODE", f"Unsupported launch mode {mode!r}")
    server, app = create_studio_server(port=port, spokes=spokes)
    actual_port = server.server_address[1]
    entry_path = "/workbench?mode=workbench" if mode == "workbench" else "/start"
    url = f"http://127.0.0.1:{actual_port}{entry_path}"

    if open_browser:
        browser_exe = _find_app_browser()
        if browser_exe is not None:
            local_app = os.environ.get("LOCALAPPDATA", str(Path.home()))
            profile_dir = os.path.join(local_app, "THEIA_Studio_Profile")
            os.makedirs(profile_dir, exist_ok=True)
            subprocess.Popen(
                [
                    browser_exe,
                    f"--app={url}",
                    "--window-size=1500,940",
                    f"--user-data-dir={profile_dir}",
                    "--no-first-run",
                    "--no-default-browser-check",
                ],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
        else:
            webbrowser.open(url)
    else:
        print(f"THEIA Studio listening on {url}", flush=True)

    def _watchdog() -> None:
        while not app.shutdown_event.is_set():
            time.sleep(1.0)
            if auto_exit_idle_s > 0 and (time.monotonic() - app.last_heartbeat) > auto_exit_idle_s:
                app.shutdown_event.set()
                break
        server.shutdown()

    threading.Thread(target=_watchdog, daemon=True).start()
    threading.Thread(target=_get_morph_cache, daemon=True).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="THEIA Studio — Offline Warm-Tungsten Cost-and-Strain Workbench")
    ap.add_argument("--port", type=int, default=0, help="Local TCP port (0 = ephemeral)")
    ap.add_argument("--no-browser", action="store_true", help="Serve HTTP only without opening browser")
    ap.add_argument("--idle-exit", type=float, default=20.0, help="Auto-shutdown idle seconds (0 = disable)")
    ap.add_argument("--workbench", action="store_true", help="Open directly in the full multi-tool workbench instead of Start Here")
    args = ap.parse_args(argv)
    idle = 0.0 if args.no_browser else float(args.idle_exit)
    launch_studio(
        port=args.port,
        open_browser=not args.no_browser,
        auto_exit_idle_s=idle,
        mode="workbench" if args.workbench else "start",
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
