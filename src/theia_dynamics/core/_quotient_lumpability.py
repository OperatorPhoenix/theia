"""theia_dynamics.core._quotient_lumpability -- Thin delegation to `arche_dynamics._quotient_lumpability`."""
from __future__ import annotations

import arche_dynamics._quotient_lumpability as _ql
from arche_dynamics._quotient_lumpability import *  # noqa: F401,F403

__all__ = [k for k in dir(_ql) if not k.startswith("__")]
