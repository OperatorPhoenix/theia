"""theia_dynamics.core.spokes -- Zero-Dependency Spoke Plugin Protocol & Dynamic Discovery.

Allows `theia.studio` and `theia.cli` to discover installed domain spoke repositories
dynamically without hardcoding domain imports in `theia-core`:
  1. `importlib.metadata.entry_points(group="theia_dynamics.spokes")` when installed via `pip`;
  2. `THEIA_SPOKE_MODULES` environment override (`module1:get_spoke,module2:get_spoke`);
  3. Automatic `sys.path` package scan for `theia_*/spoke.py` exporting `get_spoke()` or `SPOKE`
     (so running directly from `PYTHONPATH=releases/theia-core/src;releases/theia-<spoke>/src`
     discovers installed spokes automatically with zero build step and zero hardcoded spoke names).
"""
from __future__ import annotations

from dataclasses import dataclass
import importlib
import importlib.metadata
import os
from pathlib import Path
import re
import sys
from typing import Any, Callable, Mapping, Protocol, Sequence, runtime_checkable

from .schema import theia_check

_SAFE_ID_RE = re.compile(r"^[a-z][a-z0-9_]{1,47}$")


@dataclass(frozen=True)
class SpokeRoute:
    """HTTP route contributed by a spoke plugin to THEIA Studio."""

    path: str
    method: str  # "GET" | "POST"
    handler: Callable[[dict[str, Any]], dict[str, Any]]
    legacy_alias: str | None = None
    summary: str = ""


@dataclass(frozen=True)
class SpokeDrawerSpec:
    """Offline zero-CDN Studio right-rack drawer contributed by a spoke plugin."""

    drawer_id: str
    tab_label: str
    audience_blurb: str
    html_fragment: str
    js_fragment: str = ""
    css_fragment: str = ""
    default_preset_id: str | None = None


@dataclass(frozen=True)
class SpokeDemoSpec:
    """Theorem-backed interactive demo with mandatory honest boundary (`SIGNIFICANCE.md` guard)."""

    demo_id: str
    title: str
    audience: str
    plain_english_pitch: str
    lean_theorem_anchors: tuple[str, ...]
    honest_limit: str
    preset_id: str
    tour_steps: tuple[dict[str, Any], ...] = ()

    def to_json(self) -> dict[str, Any]:
        return {
            "demo_id": self.demo_id,
            "title": self.title,
            "audience": self.audience,
            "plain_english_pitch": self.plain_english_pitch,
            "lean_theorem_anchors": list(self.lean_theorem_anchors),
            "honest_limit": self.honest_limit,
            "preset_id": self.preset_id,
            "tour_steps": list(self.tour_steps),
        }


@dataclass(frozen=True)
class SpokeManifest:
    """Static metadata describing a pluggable THEIA domain spoke repository."""

    spoke_id: str
    package_name: str
    repo_name: str
    display_name: str
    audience: str
    summary: str
    version: str = "1.0.0"

    def validate(self) -> None:
        theia_check(
            bool(_SAFE_ID_RE.match(self.spoke_id)),
            "SPOKE-ID",
            f"Invalid spoke_id {self.spoke_id!r}",
        )

    def to_json(self) -> dict[str, Any]:
        return {
            "spoke_id": self.spoke_id,
            "package_name": self.package_name,
            "repo_name": self.repo_name,
            "display_name": self.display_name,
            "audience": self.audience,
            "summary": self.summary,
            "version": self.version,
        }


@runtime_checkable
class TheiaSpoke(Protocol):
    """Protocol implemented by every standalone `theia-*` spoke package."""

    @property
    def manifest(self) -> SpokeManifest: ...

    def presets(self) -> Mapping[str, dict[str, Any]]: ...

    def guides(self) -> Mapping[str, dict[str, Any]]: ...

    def demos(self) -> Sequence[SpokeDemoSpec]: ...

    def routes(self) -> Sequence[SpokeRoute]: ...

    def drawers(self) -> Sequence[SpokeDrawerSpec]: ...

    def run_self_check(self) -> dict[str, Any]: ...


def _coerce_spoke_obj(obj: Any) -> TheiaSpoke:
    spoke = obj() if callable(obj) and not isinstance(obj, TheiaSpoke) else obj
    theia_check(isinstance(spoke, TheiaSpoke), "SPOKE-PROTOCOL", f"{type(spoke).__name__} does not satisfy TheiaSpoke")
    spoke.manifest.validate()
    return spoke


def _load_spoke_module_target(spec: str) -> TheiaSpoke:
    if ":" in spec:
        mod_name, attr_name = spec.split(":", 1)
    else:
        mod_name, attr_name = spec, ""
    theia_check(
        ".." not in mod_name and all(part.isidentifier() for part in mod_name.split(".")),
        "SPOKE-MODULE-NAME",
        f"Refusing unsafe module specification {spec!r}",
    )
    mod = importlib.import_module(mod_name)
    if attr_name:
        target = getattr(mod, attr_name)
    elif hasattr(mod, "get_spoke"):
        target = getattr(mod, "get_spoke")
    elif hasattr(mod, "SPOKE"):
        target = getattr(mod, "SPOKE")
    else:
        theia_check(False, "SPOKE-ATTR", f"Module {mod_name} defines neither get_spoke() nor SPOKE")
        target = None
    return _coerce_spoke_obj(target)


def discover_installed_spokes() -> tuple[TheiaSpoke, ...]:
    """Discover all installed `theia-*` spoke plugins deterministically without hardcoded domain names."""
    by_id: dict[str, TheiaSpoke] = {}

    env_override = os.environ.get("THEIA_SPOKE_MODULES", "").strip()
    if env_override == "NONE":
        return ()
    if env_override:
        for item in env_override.split(","):
            tok = item.strip()
            if tok:
                sp = _load_spoke_module_target(tok)
                by_id[sp.manifest.spoke_id] = sp
        return tuple(by_id[k] for k in sorted(by_id))

    # 1. Standard importlib.metadata entry_points discovery (primary + legacy fallback)
    eps_all: list[Any] = []
    for ep_group in ("theia_dynamics.spokes", "theia_dynamics.spokes"):
        try:
            eps_all.extend(importlib.metadata.entry_points(group=ep_group))
        except Exception:
            continue
    for ep in eps_all:
        try:
            loaded = ep.load()
            sp = _coerce_spoke_obj(loaded)
            by_id[sp.manifest.spoke_id] = sp
        except Exception:
            continue

    # 2. Direct sys.path `theia_*/spoke.py` discovery for uninstalled source checkouts
    seen_pkgs: set[str] = set()
    for raw_entry in list(sys.path):
        if not raw_entry:
            continue
        base = Path(raw_entry)
        if not base.is_dir():
            continue
        try:
            children = sorted(base.iterdir(), key=lambda p: p.name)
        except OSError:
            continue
        for child in children:
            name = child.name
            if (
                name.startswith("theia_")
                and name != "theia_dynamics"
                and name.isidentifier()
                and name not in seen_pkgs
                and child.is_dir()
                and (child / "__init__.py").is_file()
                and (child / "spoke.py").is_file()
            ):
                seen_pkgs.add(name)
                sp = _load_spoke_module_target(f"{name}.spoke")
                if sp.manifest.spoke_id not in by_id:
                    by_id[sp.manifest.spoke_id] = sp

    return tuple(by_id[k] for k in sorted(by_id))
