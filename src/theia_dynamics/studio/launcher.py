"""theia_dynamics.studio.launcher -- Fast Desktop / Browser Launcher for THEIA Studio."""
from __future__ import annotations

import sys
from typing import Sequence

from .server import launch_studio, main

__all__ = ["launch_studio", "main"]


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
