"""THEIA Core Mathematical Hub (`theia.core`)."""
from __future__ import annotations

import importlib
from typing import Any

_CORE_SUBMODULES = (
    "schema",
    "readout",
    "physics",
    "cuda_stepper",
    "enclosures_and_nerve",
    "phase_and_semiconjugacy",
    "program_ir",
    "lifters",
    "quotient",
    "microscope",
    "steering_and_repair",
    "spokes",
)

from .physics import FastReconStepperF32, Physics
from .program_ir import (
    LoopKernelDescriptor,
    SSAStmt,
    TheiaProgramIR,
    VarDecl,
    VarType,
    bool_type,
    enum_type,
    eval_program_ir_step,
    fixed_array_type,
    int_type,
    uint_type,
)
from .readout import (
    audit_three_channel_unmasking,
    bitwise_ulp_stats,
    critical_load_c_star,
    dual_fraction_f32_dict,
    fixed_point_z_star,
    recon_step_exact,
    recon_step_f32,
    noise_deadzone_exact,
    shrink_tau_exact,
)
from .schema import (
    ArcheHypergraph,
    ArcheRefusal,
    F32,
    GL_EXACT,
    GL_F32,
    G_EXACT,
    G_F32,
    HyperedgeTerm,
    NonMutationGuard,
    CIRCUIT_EDGE16_DTYPE,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    TAU_F32,
    THEIA_SCHEMA_VERSION,
    TheiaRefusal,
    arche_check,
    build_csr_from_incoming,
    clamp_unit_fraction,
    coerce_exact_fraction,
    coerce_circuit,
    csr_to_exact_incoming,
    decode_edge_meta,
    edge_factors,
    encode_edge_meta,
    format_exact_fraction,
    load_csr_npz,
    save_csr_npz,
    state_sha256_fingerprint,
    term_exact,
    theia_check,
    verify_ol2_nodup,
)
from .spokes import (
    SpokeDemoSpec,
    SpokeDrawerSpec,
    SpokeManifest,
    SpokeRoute,
    TheiaSpoke,
    discover_installed_spokes,
)


def __getattr__(name: str) -> Any:
    if name in _CORE_SUBMODULES:
        mod = importlib.import_module(f"{__name__}.{name}")
        globals()[name] = mod
        return mod
    for sub in ("lifters", "quotient", "microscope", "steering_and_repair", "enclosures_and_nerve", "cuda_stepper"):
        try:
            mod = importlib.import_module(f"{__name__}.{sub}")
        except ModuleNotFoundError:
            continue
        if hasattr(mod, name):
            val = getattr(mod, name)
            globals()[name] = val
            return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
