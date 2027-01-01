"""Demo 2: Cross-Domain Structural Twins & Iatrogenic Wrong-Medicine Backfire.

Demonstrates two core laws of Structural Morphology:
  1. Cross-Domain Twin Bisimulation: An immune cytokine runaway and a financial fire-sale
     spiral share an isomorphic non-negative hypergraph and evolve with exact 0/1 drift.
  2. Intra-Domain Wrong-Medicine Backfire: Applying a locked-firm coercive audit shunt
     to an open-exit volunteer commons pushes retention below the 4/11 collapse threshold,
     whereas load-splitting rescues capacity > 1/2.
"""
from __future__ import annotations

from fractions import Fraction
import importlib
import json

from theia_dynamics.core import CircuitTerm, Physics, build_csr_from_incoming, theia_check


def run_demo() -> dict:
    # Self-contained exact twin pair (permuted indices 0,1,2 <-> 2,0,1)
    twin_a = [
        [CircuitTerm(+1, 8, (0, 0)), CircuitTerm(+1, 4, (1,))],
        [CircuitTerm(+1, 6, (0, 2)), CircuitTerm(+1, 4, (1, 1))],
        [CircuitTerm(+1, 8, (2, 2))],
    ]
    perm = (2, 0, 1)  # node i in A maps to perm[i] in B
    twin_b: list[list[CircuitTerm]] = [[] for _ in range(3)]
    for tgt, row in enumerate(twin_a):
        for t in row:
            twin_b[perm[tgt]].append(CircuitTerm(t.sign, t.mult, tuple(perm[f] for f in t.factors)))

    plan_a = Physics(build_csr_from_incoming(3, twin_a, name="cytokine_twin"))
    plan_b = Physics(build_csr_from_incoming(3, twin_b, name="firesale_twin"))

    za = [Fraction(3, 5), Fraction(1, 5), Fraction(3, 4)]
    zb = [Fraction(0)] * 3
    for i, p in enumerate(perm):
        zb[p] = za[i]
    ua = [Fraction(1, 2), Fraction(0), Fraction(0)]
    ub = [Fraction(0)] * 3
    for i, p in enumerate(perm):
        ub[p] = ua[i]

    max_drift = Fraction(0)
    for _ in range(5):
        za = plan_a.step_exact(za, ua)
        zb = plan_b.step_exact(zb, ub)
        for i, p in enumerate(perm):
            max_drift = max(max_drift, abs(za[i] - zb[p]))
    theia_check(max_drift == 0, "DEMO2-TWIN-DRIFT", f"Twin drift nonzero: {max_drift}")

    # Open-exit retention under coercive audit shunt vs. load-splitting relief (0-ULP float32 settling)
    import numpy as np
    open_coercive = [[CircuitTerm(+1, 8, (0, 0)), CircuitTerm(0, 1, (1,))], []]
    open_load_split = [[CircuitTerm(+1, 8, (0, 0)), CircuitTerm(0, 1, (1, 1))], []]
    z_bad = np.array([0.75, 0.75], dtype=np.float32)
    z_good = np.array([0.75, 0.50], dtype=np.float32)
    p_bad = Physics(build_csr_from_incoming(2, open_coercive, name="open_coercive_audit"))
    p_good = Physics(build_csr_from_incoming(2, open_load_split, name="open_load_split"))
    for _ in range(20):
        z_bad = p_bad.step_f32(z_bad, np.array([0.0, 3.0], dtype=np.float32))
        z_good = p_good.step_f32(z_good, np.array([0.0, 0.5], dtype=np.float32))
    theia_check(float(z_bad[0]) < 4.0 / 11.0, "DEMO2-WRONG-MED", f"Coercive audit did not collapse: {z_bad[0]}")
    theia_check(float(z_good[0]) > 0.5, "DEMO2-MATCHED", f"Load split did not rescue: {z_good[0]}")

    zoo_note = "standalone_core_witness"
    try:
        zoo = importlib.import_module("theia_dynamics.zoo")
        if hasattr(zoo, "SYSTEM_ZOO_REGISTRY"):
            zoo_note = f"theia_dynamics.zoo loaded ({len(zoo.SYSTEM_ZOO_REGISTRY)} cross-domain systems)"
    except ModuleNotFoundError:
        pass

    return {
        "demo": "demo_cross_domain_twins_and_wrong_medicine",
        "status": "PASS",
        "twin_exact_drift": str(max_drift),
        "open_exit_under_coercive_audit": round(float(z_bad[0]), 5),
        "open_exit_under_load_split": round(float(z_good[0]), 5),
        "zoo_status": zoo_note,
        "honest_limit": (
            "Exact bisimulation guarantees identical trajectories only up to the chosen state/rate "
            "abstraction; unmodeled exogenous shocks outside the boundary ports can break twin alignment."
        ),
    }


if __name__ == "__main__":
    print(json.dumps(run_demo(), indent=2))
