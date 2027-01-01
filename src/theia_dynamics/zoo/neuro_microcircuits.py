"""theia_dynamics.zoo.neuro_microcircuits -- Four Standalone 6..12-Node Biophysical Neuroscience Microcircuits.

Pure saturating hypergraph circuits with zero developmental/embodied organism coupling:
  1. `build_weber_photoreceptor_microcircuit` (`MSL_4` / `R76`): `100x` glare-invariant
     Naka-Rushton Weber ratio sensing.
  2. `build_apical_basal_firewall_microcircuit` (`R30`): asymmetric Order-2 `V1 <-> PFC`
     apical-basal coincidence firewall (`0.0` top-down hallucination in the dark, strong
     amplification on real basal input).
  3. `build_two_regime_sleep_microcircuit` (`D_sleep=1/4` vs `F4a`): unequal-`m` (`m=6` vs `m=8`)
     single-shunt selective pruning vs. equal-`m=7` two-phase orthogonal quadrature revision.
  4. `build_knowledge_action_gap_microcircuit` (`R26`): internal representation 100% active
     while downstream motor output is `0.0` under a severed capability gate, restored cleanly
     when the gate opens.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.readout import recon_step_exact
from ..core.schema import CircuitTerm, build_csr_from_incoming, theia_check, verify_ol2_nodup


def build_weber_photoreceptor_microcircuit() -> dict[str, Any]:
    """6-node `100x` glare-invariant Naka-Rushton Weber photoreceptor (`MSL_4`)."""
    incoming = [
        [],
        [],
        [CircuitTerm(+1, 8, (0,))],
        [CircuitTerm(+1, 8, (1,))],
        [CircuitTerm(+1, 8, (2,)), CircuitTerm(0, 8, (3,))],
        [CircuitTerm(+1, 8, (4,))],
    ]
    csr = build_csr_from_incoming(6, incoming, sens_idx=(0, 1), mot_idx=(5,), name="neuro_weber_photoreceptor")
    verify_ol2_nodup(csr, max_mult=8, max_arity=3, positive_cone=True)
    return {"name": "weber_photoreceptor", "n_coords": 6, "incoming": incoming, "csr": csr, "theorem_anchor": "MSL_4"}


def build_apical_basal_firewall_microcircuit() -> dict[str, Any]:
    """6-node `V1 <-> PFC` apical-basal zero-hallucination coincidence firewall (`R30`)."""
    incoming = [
        [],
        [],
        [CircuitTerm(+1, 2, (0,)), CircuitTerm(+1, 8, (0, 1))],
        [CircuitTerm(+1, 8, (2,))],
        [CircuitTerm(+1, 6, (3,)), CircuitTerm(+1, 4, (1,))],
        [CircuitTerm(+1, 8, (3,))],
    ]
    csr = build_csr_from_incoming(6, incoming, sens_idx=(0, 1), mot_idx=(5,), name="neuro_apical_basal_firewall")
    verify_ol2_nodup(csr, max_mult=8, max_arity=3, positive_cone=True)
    return {"name": "apical_basal_firewall", "n_coords": 6, "incoming": incoming, "csr": csr, "theorem_anchor": "R30"}


def build_two_regime_sleep_microcircuit() -> dict[str, Any]:
    """8-node two-regime sleep consolidation microcircuit (`D_sleep=1/4` vs `F4a` equal-`m=7` quadrature)."""
    incoming = [
        [CircuitTerm(+1, 6, (0, 0)), CircuitTerm(0, 1, (2,))],
        [CircuitTerm(+1, 8, (1, 1)), CircuitTerm(0, 1, (2,))],
        [],
        [CircuitTerm(+1, 7, (3, 3)), CircuitTerm(0, 4, (6,))],
        [CircuitTerm(+1, 7, (4, 4)), CircuitTerm(+1, 4, (5, 3))],
        [],
        [],
        [CircuitTerm(+1, 8, (1,)), CircuitTerm(+1, 8, (4,))],
    ]
    csr = build_csr_from_incoming(8, incoming, sens_idx=(2, 5, 6), mot_idx=(7,), name="neuro_two_regime_sleep")
    verify_ol2_nodup(csr, max_mult=8, max_arity=3, positive_cone=True)
    return {"name": "two_regime_sleep", "n_coords": 8, "incoming": incoming, "csr": csr, "theorem_anchor": "F4a"}


def build_knowledge_action_gap_microcircuit() -> dict[str, Any]:
    """6-node Knowledge-Action Gap microcircuit (`R26`)."""
    incoming = [
        [],
        [CircuitTerm(+1, 8, (1, 1)), CircuitTerm(+1, 6, (0,))],
        [],
        [CircuitTerm(+1, 8, (1, 2))],
        [CircuitTerm(+1, 8, (3,))],
        [CircuitTerm(+1, 8, (4,))],
    ]
    csr = build_csr_from_incoming(6, incoming, sens_idx=(0, 2), mot_idx=(5,), name="neuro_knowledge_action_gap")
    verify_ol2_nodup(csr, max_mult=8, max_arity=3, positive_cone=True)
    return {"name": "knowledge_action_gap", "n_coords": 6, "incoming": incoming, "csr": csr, "theorem_anchor": "R26"}


def verify_all_neuro_microcircuits() -> dict[str, Any]:
    """Verify exact-rational physics on all 4 standalone neuroscience microcircuits."""
    F = Fraction

    w = build_weber_photoreceptor_microcircuit()
    z_lo = [F(0)] * 6
    z_hi = [F(0)] * 6
    for _ in range(3):
        z_lo = recon_step_exact(w["incoming"], z_lo, [F(2), F(1), F(0), F(0), F(0), F(0)])["z_recon"]
        z_hi = recon_step_exact(w["incoming"], z_hi, [F(20), F(10), F(0), F(0), F(0), F(0)])["z_recon"]
    weber_gap = abs(z_hi[4] - z_lo[4])
    theia_check(weber_gap < F(1, 20), "NEURO-WEBER", f"Weber contrast gap too wide: {float(weber_gap)}")

    ab = build_apical_basal_firewall_microcircuit()
    dark_out = recon_step_exact(ab["incoming"], [F(0), F(7, 8), F(0), F(0), F(0), F(0)])["z_recon"][2]
    basal_only = recon_step_exact(ab["incoming"], [F(1, 4), F(0), F(0), F(0), F(0), F(0)])["z_recon"][2]
    basal_plus_apical = recon_step_exact(ab["incoming"], [F(1, 4), F(7, 8), F(0), F(0), F(0), F(0)])["z_recon"][2]
    theia_check(dark_out == 0, "NEURO-DARK", f"Hallucination in dark: {dark_out}")
    theia_check(basal_plus_apical > basal_only, "NEURO-BOOST", "Apical boost failed")

    sl = build_two_regime_sleep_microcircuit()
    z_sl = [F(3, 4), F(3, 4), F(1, 4), F(3, 4), F(3, 4), F(0), F(3, 4), F(0)]
    for _ in range(8):
        z_sl = recon_step_exact(sl["incoming"], z_sl, [F(0), F(0), F(1, 4), F(0), F(0), F(0), F(3, 4), F(0)])["z_recon"]
        z_sl[2] = F(1, 4)
        z_sl[6] = F(3, 4)
    theia_check(z_sl[1] > F(1, 2) and z_sl[0] < z_sl[1], "NEURO-SLEEP-UNEQUAL", "Unequal-m pruning failed")
    theia_check(z_sl[4] > F(1, 2) and z_sl[3] < F(1, 5), "NEURO-SLEEP-QUAD", "Quadrature Phase-2 failed")

    ka = build_knowledge_action_gap_microcircuit()
    z_closed = [F(0), F(3, 4), F(0), F(0), F(0), F(0)]
    for _ in range(4):
        z_closed = recon_step_exact(ka["incoming"], z_closed)["z_recon"]
    theia_check(z_closed[1] > F(7, 10) and z_closed[5] == 0, "NEURO-KAG-CLOSED", "Expected 0 motor with closed key")

    z_open = [F(0), F(3, 4), F(3, 4), F(0), F(0), F(0)]
    for _ in range(4):
        z_open = recon_step_exact(ka["incoming"], z_open)["z_recon"]
        z_open[2] = F(3, 4)
    theia_check(z_open[5] > F(1, 2), "NEURO-KAG-OPEN", f"Expected active motor with open key, got {z_open[5]}")

    return {
        "n_microcircuits": 4,
        "weber_10x_gap": round(float(weber_gap), 6),
        "apical_dark_hallucination": str(dark_out),
        "apical_boost_ratio": round(float(basal_plus_apical / basal_only), 4),
        "sleep_m8_vs_m6": [round(float(z_sl[1]), 4), round(float(z_sl[0]), 4)],
        "sleep_quadrature_deep_vs_surf": [round(float(z_sl[4]), 4), round(float(z_sl[3]), 4)],
        "knowledge_action_gap_closed_motor": str(z_closed[5]),
        "knowledge_action_gap_open_motor": round(float(z_open[5]), 4),
        "status": "PASS",
    }
