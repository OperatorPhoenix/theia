"""THEIA — Exact Readout, Structural Tomography, Quotient & Steering Engine for Cost-and-Strain Dynamical Systems.

Standalone core package (`Python stdlib + NumPy` only). Exposes:
  - `theia_dynamics.core`: Universal THEIA circuit physics, gain-restored lifters, 4-pillar quotients,
    non-invasive microscopes (`Stress-Recovery`, 10D Morphologies, Forest Tomography, Sheaf/Hodge/Farkas), and certified repair;
  - `theia_dynamics.zoo`: 24-System Cross-Domain Representation Zoo, `K* = 7` Twins & Wrong-Medicine Lab;
  - `theia_dynamics.studio`: Warm-Tungsten Interactive Workbench & Dynamic Spoke Plugin Host.
"""
from __future__ import annotations

import importlib
from typing import Any

__version__ = "0.1.6"
__dist__ = "theia-dynamics"

from .core import (
    F32,
    FastReconStepperF32,
    GL_EXACT,
    GL_F32,
    G_EXACT,
    G_F32,
    LoopKernelDescriptor,
    NonMutationGuard,
    CIRCUIT_EDGE16_DTYPE,
    TheiaCircuit,
    CircuitTerm,
    Physics,
    SSAStmt,
    SpokeDemoSpec,
    SpokeDrawerSpec,
    SpokeManifest,
    SpokeRoute,
    TAU_EXACT,
    TAU_F32,
    THEIA_SCHEMA_VERSION,
    TheiaProgramIR,
    TheiaRefusal,
    TheiaSpoke,
    VarDecl,
    VarType,
    audit_three_channel_unmasking,
    bitwise_ulp_stats,
    bool_type,
    build_csr_from_incoming,
    clamp_unit_fraction,
    coerce_exact_fraction,
    coerce_circuit,
    csr_to_exact_incoming,
    decode_edge_meta,
    discover_installed_spokes,
    dual_fraction_f32_dict,
    edge_factors,
    encode_edge_meta,
    enum_type,
    eval_program_ir_step,
    fixed_array_type,
    format_exact_fraction,
    int_type,
    load_csr_npz,
    recon_step_exact,
    recon_step_f32,
    save_csr_npz,
    noise_deadzone_exact,
    state_sha256_fingerprint,
    term_exact,
    theia_check,
    uint_type,
)


def __getattr__(name: str) -> Any:
    if name in ("core", "zoo", "studio", "cli"):
        mod = importlib.import_module(f"{__name__}.{name}")
        globals()[name] = mod
        return mod
    from . import core as _core

    try:
        val = getattr(_core, name)
        globals()[name] = val
        return val
    except AttributeError:
        pass
    try:
        _zoo = importlib.import_module(f"{__name__}.zoo")
        if hasattr(_zoo, name):
            val = getattr(_zoo, name)
            globals()[name] = val
            return val
    except ModuleNotFoundError:
        pass
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
