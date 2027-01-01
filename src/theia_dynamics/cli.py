"""theia_dynamics.cli -- Standalone Command-Line Interface for THEIA Core (`theia`).

Subcommands:
  - `start-here` Launch the standalone clutter-free 'Start Here' hands-on walkthrough
  - `studio` Launch offline Warm-Tungsten THEIA Studio (opens Start Here first unless `--workbench` is passed)
  - `zoo` Inspect the 24-System Cross-Domain Representation Zoo & K* = 7 morphologies
  - `inspect` Inspect a preset or `.npz` THEIA circuit with 0-mutation exact + f32 readout
  - `stress-test` Run 3-phase Calm -> Strain -> Clear spectroscopy & tau=0 6/11 vs Delta(tau)=1+8*tau headroom sweep
  - `steer` Solve closed-form 1-step inverse steering u* or multi-hop edit synthesis
  - `quotient` Run exact lumpability / ROBDD / Cost-Strain quotient compression
  - `tomography` Run blind forest tomography & triangle K3 Hodge-curl detection
  - `spokes` List installed `theia-*` spoke plugins & cross-repo Ecosystem Directory
  - `self-check` Execute fast standalone `-B -O` core & Studio verification checks
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import importlib
import json
from pathlib import Path
import time
from typing import Any, Sequence

import numpy as np

from .core.physics import FastReconStepperF32, Physics
from .core.readout import recon_step_exact, recon_step_f32
from .core.schema import (
    THEIA_SCHEMA_VERSION,
    TheiaCircuit,
    CircuitTerm,
    build_csr_from_incoming,
    coerce_circuit,
    csr_to_exact_incoming,
    load_csr_npz,
    state_sha256_fingerprint,
    theia_check,
)
from .core.spokes import discover_installed_spokes
try:
    from .studio.core_api import (
        api_inspect,
        api_invert_one_step,
        api_spokes,
        api_step,
        api_strain_trajectory,
        api_structural_morphologies,
        api_tomography_suite,
    )
    from .studio.presets import build_all_presets, get_preset_by_id
    from .studio.server import StudioApp, launch_studio
except ModuleNotFoundError:  # pragma: no cover - allows headless py_stage verification before studio overlay
    api_inspect = api_invert_one_step = api_spokes = api_step = None  # type: ignore[assignment]
    api_strain_trajectory = api_structural_morphologies = api_tomography_suite = None  # type: ignore[assignment]
    build_all_presets = get_preset_by_id = StudioApp = launch_studio = None  # type: ignore[assignment]


def inspect_circuit(
    csr_like: Any,
    z_cur: np.ndarray,
    *,
    u_sens: np.ndarray | Sequence[float] | None = None,
    dark_rollout_steps: int = 8,
) -> dict[str, Any]:
    """Produce a `0`-mutation exact + `0`-ULP `float32` diagnostic summary for any `TheiaCircuit`."""
    t0 = time.perf_counter()
    csr: TheiaCircuit = coerce_circuit(csr_like)
    zc = np.asarray(z_cur, dtype=np.float32)
    pre_fp = state_sha256_fingerprint(zc)

    forces = recon_step_f32(csr, zc, u_sens)
    fast_check = FastReconStepperF32(csr).verify_against_recon(zc, u_sens)

    z_dark = zc.copy()
    for _ in range(max(1, int(dark_rollout_steps))):
        z_dark = recon_step_f32(csr, z_dark, None)["z_recon"]
    persisting = [int(i) for i in range(csr.n_coords) if float(z_dark[i]) >= 0.35]

    out: dict[str, Any] = {
        "schema": THEIA_SCHEMA_VERSION,
        "graph_name": csr.name,
        "n_coords": csr.n_coords,
        "n_edges": int(csr.edges.shape[0]),
        "n_sensory_pins": int(csr.sens_idx.size),
        "n_motor_pins": int(csr.mot_idx.size),
        "state_sha256": pre_fp,
        "caller_mutated": state_sha256_fingerprint(zc) != pre_fp,
        "readout_and_forces": {
            "max_force_balance_residual": float(forces["max_force_balance_residual"]),
            "max_three_channel_s_err": float(forces["max_three_channel_s_err"]),
            "max_three_channel_d_err": float(forces["max_three_channel_d_err"]),
            "fast_stepper_bit_exact": bool(fast_check["bit_exact"]),
            "fast_stepper_max_ulp": int(fast_check["max_ulp"]),
        },
        "dark_persisting_coords": persisting,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }

    try:
        mic = importlib.import_module("theia_dynamics.core.microscope")
        if hasattr(mic, "certify_dark_persistent_cores"):
            out["certified_dark_cores"] = mic.certify_dark_persistent_cores(
                csr, zc, u_sens_cur=u_sens, dark_rollout_steps=dark_rollout_steps
            )
    except ModuleNotFoundError:
        pass
    return out


def _preset_to_payload(preset_id: str) -> dict[str, Any]:
    p = get_preset_by_id(preset_id)
    return {
        "nodes": p["nodes"],
        "edges": p["edges"],
        "rate": str(p.get("rate", 1.0)),
        "schedule": p.get("schedule", "jacobi"),
    }


def run_core_self_check() -> dict[str, Any]:
    """Run a fast, `-B -O`-safe standalone verification of `theia-dynamics` physics, Studio, and CLI."""
    # 1. Exact Fraction + 0-ULP float32 quadratic latch check
    inc = [[CircuitTerm(1, 8, (0, 0))]]
    csr = build_csr_from_incoming(1, inc, sens_idx=[0], name="self_check_latch")
    plan = Physics(csr)
    z_e = [Fraction(3, 4)]
    z_f = np.array([0.75], dtype=np.float32)
    z_e_next = plan.step_exact(z_e, [Fraction(0)])
    z_f_next = plan.step_f32(z_f, np.array([0.0], dtype=np.float32))
    theia_check(z_e_next[0] > Fraction(7, 10), "SELF-CHECK-LATCH", f"Latch collapsed: {z_e_next[0]}")
    theia_check(abs(float(z_e_next[0]) - float(z_f_next[0])) < 1e-5, "SELF-CHECK-F32", "Exact vs f32 mismatch")
    recon = recon_step_exact(inc, z_e, [Fraction(0)])
    theia_check(recon["max_abs_balance_residual"] == 0, "SELF-CHECK-FAN", "Non-zero fan residual")

    # 2. Studio app in-process GET/POST smoke check
    app = StudioApp(spokes=())
    code_start, ctype_start, start_bytes = app.handle_get("/start")
    theia_check(
        code_start == 200 and "text/html" in ctype_start and b"STEP 1 OF 8" in start_bytes,
        "SELF-CHECK-START-HERE",
        "Start Here HTML failed",
    )
    code_html, ctype, html_bytes = app.handle_get("/")
    theia_check(code_html == 200 and "text/html" in ctype and len(html_bytes) > 2000, "SELF-CHECK-HTML", "Studio HTML failed")
    code_step, step_out = app.handle_post("/api/step", _preset_to_payload("memory_latch_tipping"))
    theia_check(code_step == 200 and step_out["status"] == "OK", "SELF-CHECK-STEP", "Studio /api/step failed")

    # 3. Spoke discovery & presets check
    spokes = discover_installed_spokes()
    presets = build_all_presets(spokes=spokes)
    theia_check(len(presets) >= 10, "SELF-CHECK-PRESETS", f"Expected >= 10 core presets, got {len(presets)}")

    return {
        "status": "PASS",
        "schema": THEIA_SCHEMA_VERSION,
        "latch_z_next": str(z_e_next[0]),
        "fan_residual": str(recon["max_abs_balance_residual"]),
        "n_presets": len(presets),
        "installed_spokes": [sp.manifest.spoke_id for sp in spokes],
    }


def _print_json(obj: Any) -> int:
    print(json.dumps(obj, indent=2, default=str))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="theia-dynamics",
        description="THEIA — Exact Readout, Structural Tomography, Quotient & Steering Engine for Cost-and-Strain Systems",
    )
    sub = ap.add_subparsers(dest="cmd")

    p_start = sub.add_parser("start-here", help="Launch standalone clutter-free Start-Here walkthrough")
    p_start.add_argument("--port", type=int, default=0, help="Local TCP port (0 = ephemeral)")
    p_start.add_argument("--no-browser", action="store_true", help="Serve HTTP only without opening browser")
    p_start.add_argument("--idle-exit", type=float, default=20.0, help="Idle auto-shutdown seconds (0 = disable)")

    p_studio = sub.add_parser("studio", help="Launch offline Warm-Tungsten THEIA Studio")
    p_studio.add_argument("--port", type=int, default=0, help="Local TCP port (0 = ephemeral)")
    p_studio.add_argument("--no-browser", action="store_true", help="Serve HTTP only without opening browser")
    p_studio.add_argument("--idle-exit", type=float, default=20.0, help="Idle auto-shutdown seconds (0 = disable)")
    p_studio.add_argument("--workbench", action="store_true", help="Open directly in the full multi-tool workbench instead of Start Here")

    p_zoo = sub.add_parser("zoo", help="Inspect the 24-System Cross-Domain Zoo & K* = 7 morphologies")
    p_zoo.add_argument("--sys-id", default="", help="Optional single system ID for detailed readout")
    p_zoo.add_argument("--variant", default="stressed", choices=("calm", "stressed", "matched_repair", "wrong_medicine"))

    p_insp = sub.add_parser("inspect", help="Inspect a preset or .npz THEIA circuit")
    p_insp.add_argument("--preset", default="memory_latch_tipping", help="Studio preset ID")
    p_insp.add_argument("--npz", default="", help="Optional path to saved TheiaCircuit .npz file")
    p_insp.add_argument("--steps", type=int, default=1, help="Number of ticks to step before inspecting")

    p_srt = sub.add_parser("stress-test", help="Run 3-phase Stress-Recovery Profile spectroscopy")
    p_srt.add_argument("--preset", default="stress_recovery_mimic_vs_latch", help="Studio preset ID")
    p_srt.add_argument("--mode", default="time_stress_test", choices=("time_stress_test", "headroom_section", "provenance_rank", "nested_trap_relief"))

    p_steer = sub.add_parser("steer", help="Closed-form 1-step inverse steering u*")
    p_steer.add_argument("--preset", default="memory_latch_tipping", help="Studio preset ID")
    p_steer.add_argument("--target", type=int, default=0, help="Target coordinate index")
    p_steer.add_argument("--z-target", default="1/2", help="Desired next state (exact rational string)")
    p_steer.add_argument("--positive-only", action="store_true", help="Require u >= 0")

    p_quot = sub.add_parser("quotient", help="Run exact quotient compression diagnostics")
    p_quot.add_argument("--preset", default="three_phase_ring_sequencer", help="Studio preset ID")

    p_tomo = sub.add_parser("tomography", help="Run blind forest tomography & triangle K3 curl detection")
    p_tomo.add_argument("--mode", default="forest_tomography", choices=("forest_tomography", "passive_observation", "hidden_relay_probe"))
    p_tomo.add_argument("--preset", default="blind_wire_recovery", help="Preset for passive_observation")

    sub.add_parser("spokes", help="List installed theia-* spoke plugins & Ecosystem Directory")
    sub.add_parser("self-check", help="Run fast standalone -B -O self-check")

    args = ap.parse_args(argv)
    if not args.cmd:
        ap.print_help()
        return 0

    if args.cmd == "start-here":
        idle = 0.0 if args.no_browser else float(args.idle_exit)
        launch_studio(port=args.port, open_browser=not args.no_browser, auto_exit_idle_s=idle, mode="start")
        return 0

    if args.cmd == "studio":
        idle = 0.0 if args.no_browser else float(args.idle_exit)
        launch_studio(
            port=args.port,
            open_browser=not args.no_browser,
            auto_exit_idle_s=idle,
            mode="workbench" if args.workbench else "start",
        )
        return 0

    if args.cmd == "spokes":
        return _print_json(api_spokes())

    if args.cmd == "self-check":
        return _print_json(run_core_self_check())

    if args.cmd == "zoo":
        if args.sys_id:
            return _print_json(api_structural_morphologies({"mode": "system_detail", "sys_id": args.sys_id, "variant": args.variant}))
        return _print_json(api_structural_morphologies({"mode": "overview"}))

    if args.cmd == "inspect":
        if args.npz:
            csr = load_csr_npz(Path(args.npz))
            z0 = np.zeros(csr.n_coords, dtype=np.float32)
            return _print_json(inspect_circuit(csr, z0))
        payload = _preset_to_payload(args.preset)
        step_res = api_step(dict(payload, steps=max(1, int(args.steps))))
        insp_res = api_inspect(payload)
        return _print_json({"preset": args.preset, "step": step_res, "inspect": insp_res})

    if args.cmd == "stress-test":
        payload = _preset_to_payload(args.preset)
        payload["mode"] = args.mode
        return _print_json(api_strain_trajectory(payload))

    if args.cmd == "steer":
        payload = _preset_to_payload(args.preset)
        payload["target_coord"] = int(args.target)
        payload["z_target"] = str(args.z_target)
        payload["nonnegative_only"] = bool(args.positive_only)
        return _print_json(api_invert_one_step(payload))

    if args.cmd == "quotient":
        quot = importlib.import_module("theia_dynamics.core.quotient")
        p = get_preset_by_id(args.preset)
        n = len(p["nodes"])
        inc: list[list[CircuitTerm]] = [[] for _ in range(n)]
        for e in p["edges"]:
            inc[int(e["target"])].append(CircuitTerm(int(e["sign"]), int(e["mult"]), tuple(int(f) for f in e["factors"])))
        csr = build_csr_from_incoming(n, inc, name=args.preset)
        res = quot.audit_syntactic_vs_differential_liveness(csr)
        return _print_json({"preset": args.preset, "liveness": res})

    if args.cmd == "tomography":
        if args.mode == "forest_tomography":
            return _print_json(api_tomography_suite({"mode": "forest_tomography"}))
        payload = _preset_to_payload(args.preset)
        payload["mode"] = args.mode
        return _print_json(api_tomography_suite(payload))

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
