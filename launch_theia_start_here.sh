#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="${HERE}/src:${HERE}/../theia-communities/src:${HERE}/../theia-swarms/src:${HERE}/../theia-silicon/src"
echo "Starting THEIA Start-Here Hands-On Walkthrough (100% offline)..."
exec python3 -B -O -m theia_dynamics start-here "$@"
