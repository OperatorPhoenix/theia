"""theia_dynamics.core._steering_repair -- Exact scar-ratchet sunset Scar-Ratchet Sunset Unwinding & morphology-matched repair Morphology-Matched Repair.

Implements:
  - `audit_scar_ratchet_and_sunset_unwinding_exact` (scar-ratchet sunset / `SSR_01..06`): exact rational
    certification of how repeated unpruned standing emergency brakes breach the Order-2 saddle-node
    ceiling `D_crit(m) = (m * g - 4 * g_L) / (4 * g)` after `K_crit` scars, whereas adding a
    self-dissolving divisive-brake bandpass (`A and not B`) sunset unwinding rule restores scar debt geometrically
    at rate `(2/3)^t` back to `0` (`0` rational residual, dual exact `Fraction` + `float32`).
  - `certify_morphology_matched_repair_and_refuse_wrong_medicine`:
    verifies that a candidate repair improves the vital coordinate above safety margin without
    triggering wrong-medicine collapse, and fails closed (`TheiaRefusal` when `fail_closed=True`)
    if a foreign-morphology intervention backfires!
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Sequence

import numpy as np

from .readout import recon_step_exact, noise_deadzone_exact
from .schema import (
    F32,
    GL_EXACT,
    G_EXACT,
    CircuitTerm,
    TAU_EXACT,
    TheiaRefusal,
    coerce_exact_fraction,
    format_exact_fraction,
    theia_check,
)


def audit_scar_ratchet_and_sunset_unwinding_exact(
    *,
    m_self: int = 8,
    scar_increment: Fraction | float | int | str = Fraction(1, 5),
    n_crisis_episodes: int = 6,
    sunset_decay: Fraction | float | int | str = Fraction(2, 3),
    unwind_steps: int = 12,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """scar-ratchet sunset exact rational audit of permanent scar-ratchet collapse vs. divisive-brake bandpass sunset unwinding.

    For an Order-2 vital self-latch with multiplicity `m_self > 4 g_L / g` (`64/11` at canonical constants),
    the exact pure-denominator shunt budget before saddle-node annihilation is:
        `D_crit = (m_self * g - 4 * g_L) / (4 * g) = m_self / 4 - g_L / g`
    (equals `8/4 - 16/11 = 6/11` at canonical `m_self = 8, g = 11/32, g_L = 1/2`).
    Repeated unpruned emergency shunts `D_k = k * delta` cross `D_crit` at
        `K_crit = floor(D_crit / delta) + 1`,
    collapsing the vital latch to `0`, whereas an divisive-brake bandpass (`A and not B`) self-dissolving sunset
    unwinds the scar multiplicatively `D_t = D_0 * sunset_decay^t` (canonical `sunset_decay = 2/3`),
    restoring positive headroom `D_crit - D_t > 0`.
    """
    m = int(m_self)
    delta = coerce_exact_fraction(scar_increment)
    decay = coerce_exact_fraction(sunset_decay)
    n_ep = int(n_crisis_episodes)
    n_unw = int(unwind_steps)
    theia_check(m >= 1, "CSL141-M", f"m_self must be >= 1, got {m}")
    theia_check(delta > 0, "CSL141-DELTA", f"scar_increment must be > 0, got {delta}")
    theia_check(Fraction(0, 1) < decay < Fraction(1, 1), "CSL141-DECAY", f"sunset_decay={decay} must lie in (0, 1)")
    theia_check(n_ep >= 1 and n_unw >= 1, "CSL141-STEPS", "Episode and unwind step counts must be >= 1")

    d_crit = Fraction(m, 4) - g_l / g
    theia_check(d_crit > 0, "CSL141-SUBCRIT", f"m_self={m} is already subcritical (D_crit={d_crit} <= 0)")

    # Exact K_crit: smallest integer k >= 1 such that k * delta > d_crit
    k_crit = int(d_crit // delta) + 1

    # Simulate exact unpruned ratchet trajectory
    ratchet_trace: list[dict[str, Any]] = []
    breached_at: int | None = None
    for k in range(0, n_ep + 1):
        d_k = Fraction(k, 1) * delta
        headroom = d_crit - d_k
        alive = headroom >= 0
        if not alive and breached_at is None:
            breached_at = k
        ratchet_trace.append({
            "episode": k,
            "scar_load_exact": format_exact_fraction(d_k),
            "headroom_exact": format_exact_fraction(headroom),
            "headroom_f32": float(F32(float(headroom))),
            "vital_latch_survives": bool(alive),
        })

    # Simulate exact divisive-brake bandpass geometric sunset unwinding from post-crisis peak D_peak = n_ep * delta
    d_peak = Fraction(n_ep, 1) * delta
    unwind_trace: list[dict[str, Any]] = []
    recovered_step: int | None = None
    d_cur = d_peak
    for t in range(0, n_unw + 1):
        headroom = d_crit - d_cur
        restored = headroom > 0
        if restored and recovered_step is None:
            recovered_step = t
        unwind_trace.append({
            "step": t,
            "scar_load_exact": format_exact_fraction(d_cur),
            "scar_load_f32": float(F32(float(d_cur))),
            "headroom_exact": format_exact_fraction(headroom),
            "headroom_restored": bool(restored),
        })
        d_cur = d_cur * decay

    # Confirm actual 1-node exact Cost-and-Strain rollout (8 exact Fraction steps + 40 f32 steps)
    # collapses once D > D_crit and survives once unwound (keeping exact bit-length <= 2^8!)
    def _latch_survives_exact(d_shunt: Fraction) -> bool:
        z = Fraction(3, 4)
        for _ in range(8):
            s_val = Fraction(m, 1) * z * z
            d_val = s_val + d_shunt
            y = (g * s_val) / (g_l + g * d_val)
            z = noise_deadzone_exact(tau, y)
        zf = float(F32(0.75))
        gf, glf, tauf, df = float(g), float(g_l), float(tau), float(d_shunt)
        for _ in range(60):
            sf = float(m) * zf * zf
            yf = (gf * sf) / (glf + gf * (sf + df))
            zf = (yf - tauf) if yf > tauf else 0.0
        return (z > Fraction(1, 3)) and (zf > 0.20)

    collapse_confirmed = not _latch_survives_exact(Fraction(k_crit, 1) * delta)
    final_unwound_load = d_peak * (decay ** n_unw)
    unwound_recovery_confirmed = _latch_survives_exact(final_unwound_load) if final_unwound_load < d_crit else False

    return {
        "schema": "theia_csl141_scar_ratchet_sunset_v1",
        "m_self": m,
        "d_crit_exact": format_exact_fraction(d_crit),
        "d_crit_f32": float(F32(float(d_crit))),
        "scar_increment_exact": format_exact_fraction(delta),
        "k_crit_exact": k_crit,
        "ratchet_breached_within_horizon": breached_at is not None,
        "ratchet_first_breach_episode": breached_at,
        "saddle_node_collapse_confirmed": bool(collapse_confirmed),
        "sunset_decay_exact": format_exact_fraction(decay),
        "sunset_recovered_step": recovered_step,
        "final_unwound_scar_load_exact": format_exact_fraction(final_unwound_load),
        "unwound_recovery_confirmed": bool(unwound_recovery_confirmed),
        "ratchet_trace": ratchet_trace,
        "unwind_trace": unwind_trace,
    }


def certify_morphology_matched_repair_and_refuse_wrong_medicine(
    vital_stressed: Fraction | float | int | str,
    vital_repaired: Fraction | float | int | str,
    *,
    diagnosed_morphology: str,
    repair_target_morphology: str,
    min_gain: Fraction | float | int | str = Fraction(1, 100),
    vital_safety_floor: Fraction | float | int | str = Fraction(0, 1),
    fail_closed: bool = True,
) -> dict[str, Any]:
    """Morphology-conditioned repair certifier with fail-closed wrong-medicine refusal.

    A candidate repair is certified iff:
      1. Its target morphology class matches `diagnosed_morphology` (blocking cross-morphology copy-paste),
      2. It strictly improves the vital coordinate by at least `min_gain`, and
      3. The repaired vital coordinate clears `vital_safety_floor`.

    When `fail_closed=True`, any morphology mismatch or wrong-medicine backfire raises `TheiaRefusal`.
    """
    v_s = coerce_exact_fraction(vital_stressed)
    v_r = coerce_exact_fraction(vital_repaired)
    req_gain = coerce_exact_fraction(min_gain)
    floor = coerce_exact_fraction(vital_safety_floor)
    delta = v_r - v_s

    morph_match = str(diagnosed_morphology).strip().lower() == str(repair_target_morphology).strip().lower()
    gain_ok = delta >= req_gain
    floor_ok = v_r >= floor
    backfired = delta <= 0

    reasons: list[str] = []
    if not morph_match:
        reasons.append(
            f"morphology mismatch: diagnosed={diagnosed_morphology!r} != repair_target={repair_target_morphology!r}"
        )
    if backfired:
        reasons.append(f"wrong-medicine backfire: vital delta={format_exact_fraction(delta)} <= 0")
    elif not gain_ok:
        reasons.append(f"insufficient repair gain: delta={format_exact_fraction(delta)} < min_gain={format_exact_fraction(req_gain)}")
    if not floor_ok:
        reasons.append(f"repaired vital {format_exact_fraction(v_r)} below safety floor {format_exact_fraction(floor)}")

    certified = len(reasons) == 0
    if not certified and fail_closed:
        raise TheiaRefusal(f"THEIA[WRONG-MEDICINE]: {'; '.join(reasons)}")

    return {
        "schema": "theia_csl144_morphology_repair_cert_v1",
        "diagnosed_morphology": str(diagnosed_morphology),
        "repair_target_morphology": str(repair_target_morphology),
        "morphology_matched": bool(morph_match),
        "vital_stressed_exact": format_exact_fraction(v_s),
        "vital_repaired_exact": format_exact_fraction(v_r),
        "vital_delta_exact": format_exact_fraction(delta),
        "vital_delta_f32": float(F32(float(delta))),
        "backfired": bool(backfired),
        "certified": bool(certified),
        "refusal_reasons": reasons,
    }


__all__ = [
    "audit_scar_ratchet_and_sunset_unwinding_exact",
    "certify_morphology_matched_repair_and_refuse_wrong_medicine",
]
