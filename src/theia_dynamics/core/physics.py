"""theia_dynamics.core.physics -- Thin delegation to canonical `arche_dynamics.physics`."""
from __future__ import annotations

import arche_dynamics as arche
from arche_dynamics.physics import (
    FastReconStepperF32,
    Physics,
    critical_load_c_star,
    fixed_point_z_star,
)

__all__ = [
    "FastReconStepperF32",
    "Physics",
    "arche",
    "critical_load_c_star",
    "fixed_point_z_star",
]
