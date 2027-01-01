"""Demo 1: Blinking Light vs. Self-Sustaining Memory Latch vs. The Cubic Wall & CTS_10b Native Rescue.

Plain-English introduction to Saturating Hypergraph Dynamics (`theia.core` / `arche-dynamics`):
  1. Node 0 (-1, m=4, linear self-loop) blinks indefinitely at exact +/- 7/11.
  2. Node 1 (+1, m=8, quadratic self-loop) holds memory forever above its saddle-node separatrix.
  3. Node 2 (+1, m=8, single cubic self-loop) ALWAYS collapses because 8 < 108/11 (`CTS_10a` Cubic Wall),
     and duplicating `(3,3,3)` tuples to smuggle `m=10` is refused by `OL2` `Nodup` (`TheiaRefusal`).
  4. Nodes 3..8 implement `CTS_10b`'s legal native 2-copy cubic quorum: `2^3 = 8` strictly distinct
     cross-copy factor tuples at `m_unit = 2 <= 8` (`Nodup` certified!), holding memory cleanly!
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import json

import numpy as np

from theia_dynamics.core import (
    CircuitTerm,
    Physics,
    TheiaRefusal,
    build_csr_from_incoming,
    recon_step_exact,
    theia_check,
    verify_ol2_nodup,
)


def run_demo() -> dict:
    # 1. Confirm illegal duplicate-tuple smuggling `(3,3,3) + (3,3,3)` is refused fail-closed (`OL2-NODUP`)
    duplicate_smuggling_refused = False
    try:
        build_csr_from_incoming(
            4,
            [[], [], [], [CircuitTerm(+1, 8, (3, 3, 3)), CircuitTerm(+1, 2, (3, 3, 3))]],
            name="illegal_duplicate_cubic",
        )
    except TheiaRefusal:
        duplicate_smuggling_refused = True
    theia_check(duplicate_smuggling_refused, "DEMO1-NODUP-GUARD", "Duplicate (3,3,3) tuple was not refused")

    # 2. Construct legal 9-node demo with CTS_10b 2-copy 3-logical-node cubic quorum on {3,4,5} x {6,7,8}
    logical_copies = ((3, 6), (4, 7), (5, 8))
    cubic_2copy_terms = [
        CircuitTerm(+1, 2, (logical_copies[0][b0], logical_copies[1][b1], logical_copies[2][b2]))
        for b0, b1, b2 in itertools.product((0, 1), repeat=3)
    ]
    incoming = [
        [CircuitTerm(-1, 4, (0,))],         # 0: Period-2 blinker (+/- 7/11)
        [CircuitTerm(+1, 8, (1, 1))],       # 1: Quadratic memory latch (> 0.75)
        [CircuitTerm(+1, 8, (2, 2, 2))],    # 2: Single cubic wall (m=8 < 108/11 -> 0, CTS_10a)
        *[list(cubic_2copy_terms) for _ in range(6)],  # 3..8: CTS_10b 2-copy 8-distinct-tuple m_unit=2 <= 8
    ]
    csr = build_csr_from_incoming(9, incoming, sens_idx=list(range(9)), name="demo_blinking_light_memory")
    nodup_cert = verify_ol2_nodup(csr, max_mult=8, max_arity=3, positive_cone=False)
    plan = Physics(csr)

    z_exact = [Fraction(1, 2), Fraction(3, 4), Fraction(3, 4)] + [Fraction(7, 8)] * 6
    z_f32 = np.asarray([float(v) for v in z_exact], dtype=np.float32)
    u_zero = [Fraction(0)] * 9

    max_fan_residual = Fraction(0)
    for _ in range(3):
        step_rec = recon_step_exact(incoming, z_exact, u_zero)
        max_fan_residual = max(max_fan_residual, step_rec["max_abs_balance_residual"])
        z_exact = plan.step_exact(z_exact, u_zero)
    for _ in range(24):
        z_f32 = plan.step_f32(z_f32, np.zeros(9, dtype=np.float32))

    theia_check(max_fan_residual == 0, "DEMO1-FAN", f"Nonzero fan residual: {max_fan_residual}")
    theia_check(abs(abs(float(z_f32[0])) - 7.0 / 11.0) < 1e-3, "DEMO1-BLINK", f"Blinker drift: {z_f32[0]}")
    theia_check(float(z_f32[1]) > 0.75, "DEMO1-LATCH", f"Quadratic latch failed: {z_f32[1]}")
    theia_check(float(z_f32[2]) < 1e-3, "DEMO1-CUBIC-WALL", f"Cubic m=8 failed to decay: {z_f32[2]}")
    theia_check(all(float(z_f32[i]) > 0.75 for i in range(3, 9)), "DEMO1-CTS10B", f"CTS_10b 2-copy failed: {z_f32[3:]}")

    return {
        "demo": "demo_blinking_light_memory",
        "status": "PASS",
        "duplicate_smuggling_refused": duplicate_smuggling_refused,
        "nodup_verified": nodup_cert["nodup_verified"],
        "max_force_balance_residual": str(max_fan_residual),
        "exact_tick3_z": [round(float(v), 6) for v in z_exact[:4]],
        "final_z_f32": [round(float(v), 6) for v in z_f32[:4]],
        "cts10b_two_copy_min_z_f32": round(float(np.min(z_f32[3:])), 6),
        "honest_limit": (
            "Single cubic tuples with m <= 9 have no positive fixed point (CTS_10a, m >= 108/11), "
            "and OL2 Nodup forbids duplicate-tuple smuggling; native m <= 8 cubic persistence requires "
            "CTS_10b distinct-tuple 2-copy expansion."
        ),
    }


if __name__ == "__main__":
    print(json.dumps(run_demo(), indent=2))
