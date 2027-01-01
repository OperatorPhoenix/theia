"""theia_dynamics.core.readout -- Thin delegation to canonical `arche_dynamics.readout`."""
from __future__ import annotations

import arche_dynamics as arche
from arche_dynamics.readout import (
    audit_three_channel_unmasking,
    bitwise_ulp_stats,
    critical_load_c_star,
    dual_fraction_f32_dict,
    fixed_point_z_star,
    noise_deadzone_exact,
    recon_step_exact,
    recon_step_f32,
    shrink_tau_exact,
)

__all__ = [
    "arche",
    "audit_three_channel_unmasking",
    "bitwise_ulp_stats",
    "critical_load_c_star",
    "dual_fraction_f32_dict",
    "fixed_point_z_star",
    "noise_deadzone_exact",
    "recon_step_exact",
    "recon_step_f32",
    "shrink_tau_exact",
]
