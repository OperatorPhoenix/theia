"""theia_dynamics.core.phase_and_semiconjugacy -- Thin delegation to `arche_dynamics.phase_and_semiconjugacy`."""
from __future__ import annotations

import arche_dynamics.phase_and_semiconjugacy as _phase
from arche_dynamics.phase_and_semiconjugacy import *  # noqa: F401,F403

__all__ = [k for k in dir(_phase) if not k.startswith("__")]
