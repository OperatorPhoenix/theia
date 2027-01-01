"""theia_dynamics.core._quotient_gluing -- Thin delegation to `arche_dynamics._quotient_gluing`."""
from __future__ import annotations

import arche_dynamics._quotient_gluing as _qg
from arche_dynamics._quotient_gluing import *  # noqa: F401,F403

__all__ = [k for k in dir(_qg) if not k.startswith("__")]
