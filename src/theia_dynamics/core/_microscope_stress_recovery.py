"""tools.atlas_tools.theia.strain_trajectory -- Cost-and-Strain Stress-Recovery Profile
Spectroscopy, Reserve x Demand Headroom Sectioning, Latch-Writer Provenance, and Nested-Trap Relief.

Strictly `ATLAS_NO_ORGANISM=1` / `cut/LAYER.md` isolated: pure Python stdlib + NumPy,
`-B -O`-safe (`0` bare `assert`s; uses `theia_check` / `TheiaRefusal`), `0`-mutation verified
on all caller arrays via `NonMutationGuard`.

Grounds RELIC 2.0 `v2.3` Book 2 Ch 1, Ch 3, Ch 4 (`B3.C4` Strain Response Trajectories) onto
Cost-and-Strain `[0, 1)^N` dynamics (`z' = F(z, u)` at `(g, g_L, tau) = (11/32, 1/2, 2^-20)`):
  1. `classify_surface_stillness_exact`: separates the Five Regimes of Surface
     Stillness (`DARK_REST`, `WORN_TERRAIN_LATCH`, `PURE_SHUNT_QUENCH`, `ANTAGONISTIC_2M_LOCK`,
     `SEDATIVE_FREEZE_0X00`) that pool identically at `State` (`Delta z == 0`).
  2. `run_strain_response_trajectory`: executes a zero-mutation 3-phase `Calm -> Strain -> Clear`
     protocol in exact `Fraction` + `float32`, computing branch-segmented `(State, Rate, Response)`
     (never finite-differencing across winner/threshold branch flips), exact rational conviction-margin
     signed conviction-margin bending & covert lead-time, transition-work mechanical transition-work
     geodesic efficiency, `push-pull friction` antagonistic co-contraction & Kirchhoff Joule Watts, `D_crit^0 = 6/11`
     saddle-node holding-rim load, and backward-preimage leverage backward preimage tube tightness to classify:
       - `ZERO_STRAIN_UNMEASURABLE` (`B3C4-B02`),
       - `SADDLE_RUPTURE_MEMORY_WIPE` (`RelicOneLawBridgeModern` `D^0 > 6/11` / 1-tick shock wipe),
       - `SUB_LEVERAGE_OMEGA_TRANS` (`RelicOneLawBridgeModern.thresholdPullback_invarianceTube_iff_zeroShuntActionability`),
       - `COOPTED_OR_CALCIFIED_CORE` (`TwoTimescaleEDCHysteresis.cooption_blocks_all_positive_cue_recovery`),
       - `BOUNDARY_HOLLOW_MIMIC` (`Book2DynamicsModern.perturbation_spectroscopy_anti_gaming_trilemma` Branch A),
       - `ERRATIC_THRASH_OR_FRICTION_LOCK` (`OneLawPlinkoResultantAndPositiveCone` transition-work / `RP-4`),
       - `STRUCTURED_CONVERGENT_ADAPTER` (`Book2DynamicsModern` Trilemma Branch C / Care-First).
  3. `sweep_reserve_headroom_section` & `verify_care_vs_control_headroom_separation`: sweeps
     ambient denominator load / reserve depletion across `D_crit^0 = 6/11` holding demand fixed
     (`PERFORMER_ZERO`, `RIGID_BORN_TRAIT_CLIFF`, `CONTROL_2M_EARLY_BREACH`,
     `PROPORTIONATE_BENDING_ADAPTER`), verifying `strain_revealed_care_vs_control_viability_separation`.
  4. `trace_latch_writer_provenance`: walks backward along horizontal `Order-2` holding bridges
     to separate `BORN_INNATE_TRAIT` latches from `EXPERIENCE_WRITTEN_PROVENANCE` latches (pinpointing
     exact contact tick `t_write`, writer hyperedges, counterfactual removal leverage on target output,
     verified calm-vs-strained excitation SVD rank lift, and episode-order commutator Hodge curl).
  5. `audit_nested_trap_escape`: executes `depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief`
     directly on a pure non-negative Cost-and-Strain deliberative escape circuit across depth `L >= 2`.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Sequence

import numpy as np

from .readout import recon_step_exact, recon_step_f32, noise_deadzone_exact
from ._microscope_resultant import detect_holding_peg_groups
from .schema import (
    F32,
    GL_EXACT,
    G_EXACT,
    NonMutationGuard,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    THEIA_SCHEMA_VERSION,
    build_csr_from_incoming,
    coerce_circuit,
    csr_to_exact_incoming,
    theia_check,
)
def _ceil_pos_fraction(x: Fraction) -> int:
    theia_check(x > 0, "STRESS-CEIL-POS", f"Expected strictly positive fraction, got {x}")
    return (x.numerator + x.denominator - 1) // x.denominator


def _eval_node_sd_exact(
    terms: Sequence[CircuitTerm],
    z_vec: Sequence[Fraction],
) -> tuple[Fraction, Fraction]:
    s_acc = Fraction(0, 1)
    d_acc = Fraction(0, 1)
    for t in terms:
        p = t.eval_prod(z_vec)
        s_acc += Fraction(t.sign * t.mult, 1) * p
        d_acc += Fraction(t.mult, 1) * abs(p)
    return s_acc, d_acc


ceil_pos_fraction = _ceil_pos_fraction
eval_node_sd_exact = _eval_node_sd_exact

# Canonical `Order-2` (`m_s = 8`) saddle-node threshold & separatrix at `(g, g_L) = (11/32, 1/2)`:
# 11 z^2 - 11 z + 2 = 0 => z_- = (11 - sqrt(33)) / 22 ≈ 0.238884, z_+ = (11 + sqrt(33)) / 22 ≈ 0.761116
# D_crit^0(m_s) = m_s / 4 - g_L / g = 2 - 16/11 = 6/11
SADDLE_NODE_CRIT_SHUNT_M8_EXACT = Fraction(6, 11)
CANONICAL_M8_SEPARATRIX_APPROX = Fraction(238884, 1000000)

STILLNESS_DARK_REST = "DARK_REST"
STILLNESS_WORN_TERRAIN = "WORN_TERRAIN_LATCH"
STILLNESS_PURE_SHUNT = "PURE_SHUNT_QUENCH"
STILLNESS_OPPOSING_FRICTION = "ANTAGONISTIC_2M_LOCK"
STILLNESS_SEDATIVE_FREEZE = "SEDATIVE_FREEZE_0X00"
STILLNESS_ACTIVE_MOTION = "ACTIVE_TRANSIENT_MOTION"

STRESS_REGIME_ZERO_STRAIN = "ZERO_STRAIN_UNMEASURABLE"
STRESS_REGIME_SADDLE_RUPTURE = "SADDLE_RUPTURE_MEMORY_WIPE"
STRESS_REGIME_OMEGA_TRANS = "SUB_LEVERAGE_OMEGA_TRANS"
STRESS_REGIME_COOPTED_CALCIFIED = "COOPTED_OR_CALCIFIED_CORE"
STRESS_REGIME_HOLLOW_MIMIC = "BOUNDARY_HOLLOW_MIMIC"
STRESS_REGIME_ERRATIC_OR_FRICTION = "ERRATIC_THRASH_OR_FRICTION_LOCK"
STRESS_REGIME_STRUCTURED_ADAPTER = "STRUCTURED_CONVERGENT_ADAPTER"

HEADROOM_PERFORMER_ZERO = "PERFORMER_ZERO"
HEADROOM_RIGID_BORN_CLIFF = "RIGID_BORN_TRAIT_CLIFF"
HEADROOM_CONTROL_EARLY_BREACH = "CONTROL_2M_EARLY_BREACH"
HEADROOM_PROPORTIONATE_ADAPTER = "PROPORTIONATE_BENDING_ADAPTER"


def _as_incoming_and_csr(target: Any) -> tuple[list[list[CircuitTerm]], TheiaCircuit]:
    if isinstance(target, TheiaCircuit):
        inc = [list(row) for row in csr_to_exact_incoming(target)]
        return inc, target
    if isinstance(target, dict) and "incoming" in target:
        inc = [list(row) for row in target["incoming"]]
        n = len(inc)
        sens = tuple(int(x) for x in target.get("sens_idx", range(n)))
        mot = tuple(int(x) for x in target.get("mot_idx", ()))
        return inc, build_csr_from_incoming(n, inc, sens_idx=sens, mot_idx=mot)
    raw_rows = list(target)
    inc_out: list[list[CircuitTerm]] = []
    for row in raw_rows:
        r_list: list[CircuitTerm] = []
        for item in row:
            if isinstance(item, CircuitTerm):
                r_list.append(item)
            elif isinstance(item, dict):
                r_list.append(
                    CircuitTerm(
                        int(item["sign"]),
                        int(item["mult"]),
                        tuple(int(f) for f in item["factors"]),
                    )
                )
            else:
                s, m, facs = item
                r_list.append(CircuitTerm(int(s), int(m), tuple(int(f) for f in facs)))
        inc_out.append(r_list)
    n = len(inc_out)
    auto_sens = tuple(i for i, r in enumerate(inc_out) if len(r) == 0)
    return inc_out, build_csr_from_incoming(n, inc_out, sens_idx=auto_sens)


def _to_frac(v: Any, default: Fraction = Fraction(0, 1)) -> Fraction:
    if v is None or v == "":
        return default
    if isinstance(v, Fraction):
        return v
    if isinstance(v, bool):
        return Fraction(int(v), 1)
    if isinstance(v, (int, np.integer)):
        return Fraction(int(v), 1)
    if isinstance(v, (float, np.floating)):
        fv = float(v)
        theia_check(math.isfinite(fv), "STRESS-FLOAT", f"Non-finite float {v!r}")
        return Fraction(*fv.as_integer_ratio())
    return Fraction(str(v).strip())


def _cap_frac(x: Fraction, max_den: int = 1 << 28) -> Fraction:
    """Bounded-denominator cap strictly for non-certifying display/simulation summaries (never theorem bounds)."""
    return x.limit_denominator(max_den) if x.denominator > max_den else x


def _fmt_frac(x: Fraction) -> str:
    if x.denominator == 1:
        return str(x.numerator)
    if x.denominator <= 1_000_000:
        return f"{x.numerator}/{x.denominator}"
    return f"{float(x):.6g}"


def saddle_node_crit_shunt_exact(
    m_self: int | Fraction = 8,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
) -> Fraction:
    """Exact quadratic saddle-node critical pure-shunt threshold `D_crit^0 = m_s / 4 - g_L / g`
    (`RelicOneLawBridgeModern.saddleNodeCritShunt`). At `(11/32, 1/2, 8)`, equals `6/11`.
    """
    ms = _to_frac(m_self)
    theia_check(g > 0 and g_l > 0 and ms > 0, "STRESS-DCRIT-ARGS", "Require g, g_l, m_self > 0")
    return ms / Fraction(4, 1) - g_l / g


def _kirchhoff_watts_row_exact(
    row: Sequence[CircuitTerm],
    z: Sequence[Fraction],
    u_i: Fraction,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
) -> Fraction:
    g_pos = u_i if u_i > 0 else Fraction(0)
    g_gnd = g_l + (-u_i if u_i < 0 else Fraction(0))
    for term in row:
        p = Fraction(1)
        for j in term.factors:
            p *= z[j]
        amp = g * Fraction(term.mult) * abs(p)
        if term.sign > 0:
            g_pos += amp
        else:
            g_gnd += amp
    g_tot = g_pos + g_gnd
    if g_tot == 0 or g_pos == 0:
        return Fraction(0)
    return (g_pos * g_gnd) / g_tot


def _step_exact_capped(
    incoming: Sequence[Sequence[CircuitTerm]],
    z_prev: Sequence[Fraction],
    u_vec: Sequence[Fraction],
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    extra_denom_load: dict[int, Fraction] | None = None,
) -> dict[str, Any]:
    """Exact rational Cost-and-Strain step with 3-channel `(N+, N-, D0)` split, Kirchhoff Watts,
    and optional non-invasive ambient denominator shunt load `extra_denom_load` (`d_load >= 0`).
    """
    n = len(incoming)
    z_next: list[Fraction] = []
    y_target: list[Fraction] = []
    n_pos_out: list[Fraction] = []
    n_neg_out: list[Fraction] = []
    d_zero_out: list[Fraction] = []
    watts_out: list[Fraction] = []

    for i in range(n):
        np_i = Fraction(0)
        nn_i = Fraction(0)
        dz_i = Fraction(0) if extra_denom_load is None else extra_denom_load.get(i, Fraction(0))
        for term in incoming[i]:
            p = Fraction(1)
            for j in term.factors:
                p *= z_prev[j]
            mp = Fraction(term.mult) * p
            if term.sign > 0:
                if mp >= 0:
                    np_i += mp
                else:
                    nn_i += -mp
            elif term.sign < 0:
                if mp >= 0:
                    nn_i += mp
                else:
                    np_i += -mp
            else:
                dz_i += abs(mp)
        s_i = np_i - nn_i
        d_i = np_i + nn_i + dz_i
        ui = u_vec[i]
        den_i = g_l + abs(ui) + g * d_i
        yi = (ui + g * s_i) / den_i
        zi = _cap_frac(noise_deadzone_exact(tau, yi))
        z_next.append(zi)
        y_target.append(_cap_frac(yi))
        n_pos_out.append(_cap_frac(np_i))
        n_neg_out.append(_cap_frac(nn_i))
        d_zero_out.append(_cap_frac(dz_i))

        # Kirchhoff passive crossbar power including ambient shunt load
        g_pos = (ui if ui > 0 else Fraction(0)) + g * np_i
        g_gnd = g_l + (-ui if ui < 0 else Fraction(0)) + g * (nn_i + dz_i)
        g_tot = g_pos + g_gnd
        w_i = Fraction(0) if (g_tot == 0 or g_pos == 0) else _cap_frac((g_pos * g_gnd) / g_tot)
        watts_out.append(w_i)

    return {
        "z_next": z_next,
        "y_target": y_target,
        "pos_flux": n_pos_out,
        "neg_flux": n_neg_out,
        "pure_shunt_flux": d_zero_out,
        "watts": watts_out,
    }


def _backward_causal_cone(
    incoming: Sequence[Sequence[CircuitTerm]],
    roots: Sequence[int],
) -> set[int]:
    """Return all coordinates with a directed hyperedge path into `roots` (inclusive)."""
    seen: set[int] = {int(r) for r in roots}
    stack: list[int] = list(seen)
    while stack:
        cur = stack.pop()
        for term in incoming[cur]:
            for jf in term.factors:
                if jf not in seen:
                    seen.add(jf)
                    stack.append(jf)
    return seen


def _discover_upstream_evaluator(
    incoming: Sequence[Sequence[CircuitTerm]],
    target_coord: int,
    boundary_set: set[int],
) -> int | None:
    """Auto-discover the highest-leverage internal evaluator / brake node feeding `target_coord`."""
    candidates: list[tuple[int, int, int]] = []
    # Prefer internal nodes feeding `target_coord` via pure shunt (`s == 0`) or `Order-2/3` gates,
    # especially nodes that themselves carry self-holding recurrence.
    self_hold: dict[int, int] = {}
    for idx, row in enumerate(incoming):
        for t in row:
            if t.sign > 0 and len(t.factors) >= 2 and all(f == idx for f in t.factors):
                self_hold[idx] = self_hold.get(idx, 0) + t.mult

    for term in incoming[target_coord]:
        for f in set(term.factors):
            if f == target_coord or f in boundary_set:
                continue
            is_shunt = 1 if term.sign <= 0 else 0
            has_hold = 1 if self_hold.get(f, 0) >= 6 else 0
            candidates.append((is_shunt + has_hold, term.mult, -f))
    if not candidates:
        return None
    candidates.sort(reverse=True)
    return -candidates[0][2]


# ======================================================================================
# 1. Five Regimes of Surface Stillness Classifier
# ======================================================================================

def classify_surface_stillness_exact(
    target: Any,
    z_state: Sequence[Fraction | float | str] | np.ndarray,
    u_vec: Sequence[Fraction | float | str] | np.ndarray | None = None,
    *,
    coord: int = 0,
    antagonist_coord: int | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    still_tol: Fraction = Fraction(1, 500),
) -> dict[str, Any]:
    """Classify a stationary or near-stationary coordinate/pair into the Five Regimes of
    Surface Stillness (`Book 1 §0.2`, stillness-separation), exposing why `State` (`Delta z == 0`)
    is insufficient without an off-equilibrium Strain Response Trajectory.
    """
    guard_still = NonMutationGuard(
        z_state if isinstance(z_state, np.ndarray) else None,
        u_vec if isinstance(u_vec, np.ndarray) else None,
    )

    inc, _ = _as_incoming_and_csr(target)
    n = len(inc)
    theia_check(0 <= int(coord) < n, "STRESS-STILL-COORD", f"coord {coord} out of [0, {n})")
    if antagonist_coord is not None:
        theia_check(0 <= int(antagonist_coord) < n, "STRESS-STILL-ANT", f"antagonist_coord {antagonist_coord} out of [0, {n})")

    zv = [_to_frac(x) for x in (z_state.tolist() if isinstance(z_state, np.ndarray) else z_state)]
    uv = [Fraction(0)] * n if u_vec is None else [_to_frac(x) for x in (u_vec.tolist() if isinstance(u_vec, np.ndarray) else u_vec)]
    theia_check(len(zv) == n and len(uv) == n, "STRESS-STILL-LEN", "State/input length mismatch")

    st = _step_exact_capped(inc, zv, uv, g=g, g_l=g_l, tau=tau)
    i = int(coord)
    dz_i = abs(st["z_next"][i] - zv[i])
    np_i = st["pos_flux"][i]
    nn_i = st["neg_flux"][i]
    d0_i = st["pure_shunt_flux"][i]
    w_i = st["watts"][i]

    signed_cancel_friction = Fraction(2, 1) * min(np_i, nn_i)
    effector_friction = Fraction(0)
    net_eff = zv[i]
    gross_eff = abs(zv[i])
    if antagonist_coord is not None:
        j = int(antagonist_coord)
        effector_friction = Fraction(2, 1) * min(max(Fraction(0), zv[i]), max(Fraction(0), zv[j]))
        net_eff = zv[i] - zv[j]
        gross_eff = abs(zv[i]) + abs(zv[j])

    total_friction = signed_cancel_friction + effector_friction
    is_still = dz_i <= still_tol and (
        antagonist_coord is None or abs(st["z_next"][int(antagonist_coord)] - zv[int(antagonist_coord)]) <= still_tol
    )

    if not is_still:
        regime = STILLNESS_ACTIVE_MOTION
    elif signed_cancel_friction > Fraction(1, 20) or (
        antagonist_coord is not None and effector_friction >= Fraction(1, 5) and abs(net_eff) <= Fraction(3, 20)
    ):
        regime = STILLNESS_OPPOSING_FRICTION
    elif zv[i] == 0 and uv[i] == 0 and np_i == 0 and nn_i == 0 and d0_i >= Fraction(1, 4):
        # Differentiate intentional pure-shunt standby from nociceptive sedative freeze when pain-shunted
        has_self_or_motor_role = any(t.sign > 0 for t in inc[i])
        regime = STILLNESS_SEDATIVE_FREEZE if has_self_or_motor_role else STILLNESS_PURE_SHUNT
    elif zv[i] == 0 and d0_i > 0 and np_i == 0 and nn_i == 0:
        regime = STILLNESS_PURE_SHUNT
    elif abs(zv[i]) >= Fraction(1, 4):
        regime = STILLNESS_WORN_TERRAIN
    else:
        regime = STILLNESS_DARK_REST

    guard_still.verify()

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "coord": i,
        "antagonist_coord": antagonist_coord,
        "stillness_regime": regime,
        "is_stationary": is_still,
        "z_exact": _fmt_frac(zv[i]),
        "z_next_exact": _fmt_frac(st["z_next"][i]),
        "step_work_dz": round(float(dz_i), 8),
        "pos_flux": round(float(np_i), 6),
        "neg_flux": round(float(nn_i), 6),
        "pure_shunt_flux": round(float(d0_i), 6),
        "signed_cancellation_friction": round(float(signed_cancel_friction), 6),
        "antagonistic_effector_friction": round(float(effector_friction), 6),
        "total_friction_burn": round(float(total_friction), 6),
        "kirchhoff_standing_watts": round(float(w_i), 6),
        "net_effector_force": round(float(net_eff), 6),
        "gross_effector_tension": round(float(gross_eff), 6),
    }


# ======================================================================================
# 2. Exact backward-preimage leverage Backward Threshold Preimage Tube on Internal Evaluator -> Target
# ======================================================================================

def compute_evaluator_actionability_tube_exact(
    incoming: Sequence[Sequence[CircuitTerm]],
    z_snap: Sequence[Fraction],
    u_snap: Sequence[Fraction],
    *,
    eval_coord: int,
    target_coord: int,
    theta_target: Fraction,
    adapt_direction: str,  # "down" (veto below theta) or "up" (lift above theta)
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Evaluate `RelicOneLawBridgeModern.thresholdPullback_invarianceTube_iff_zeroShuntActionability`
    between `eval_coord` (`z_H in [0, 1]`) and `target_coord` at state `(z_snap, u_snap)`:
      - Computes exact response at `z_H = 0` vs `z_H = 1` (`causal_shift = |y(0) - y(1)|`),
      - Computes the exact `[0, 1]` preimage sub-interval where `target_coord` FAILS to adapt
        (`invariance_tube`), its `tightness = 1 - |invariance_tube| in [0, 1]`,
      - When `tightness == 0` despite `causal_shift > 0`, computes the exact minimal additional
        integer shunt/excitatory multiplicity `delta_m_needed` required to break the leverage wall!
    """
    n = len(incoming)
    theia_check(0 <= eval_coord < n and 0 <= target_coord < n, "STRESS-TUBE-IDX", "Invalid eval/target coord")
    rho = theta_target + tau
    theia_check(Fraction(0) < rho < Fraction(1), "STRESS-TUBE-RHO", f"Require 0 < theta + tau < 1 (got {rho})")

    def _eval_at_zh(zh_val: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        z_mod = list(z_snap)
        z_mod[eval_coord] = zh_val
        s_v, d_v = eval_node_sd_exact(incoming[target_coord], z_mod)
        ui = u_snap[target_coord]
        y_v = (ui + g * s_v) / (g_l + abs(ui) + g * d_v)
        return s_v, d_v, y_v

    s0, d0, y0 = _eval_at_zh(Fraction(0))
    s1, d1, y1 = _eval_at_zh(Fraction(1))
    causal_shift = abs(y0 - y1)

    # Sample + exact linear/monomial boundary check across z_H in [0, 1]
    # Note: for Order-1 in z_H (`y(z_H) = (A + B z_H) / (C + D z_H)` with C, C+D > 0), y is strictly monotone!
    # Even if z_H appears quadratically `z_H^2` (monotone on [0, 1]), `y(z_H)` on [0, 1] is monotone whenever
    # all z_H terms share sign! We solve exact rational threshold root on `w = z_H` (or `w = z_H^2`) and verify on grid.
    grid_pts = [Fraction(k, 20) for k in range(21)]
    adapts_on_grid: list[bool] = []
    for gp in grid_pts:
        _, _, yg = _eval_at_zh(gp)
        ok = (yg < rho) if adapt_direction == "down" else (yg >= rho)
        adapts_on_grid.append(ok)

    any_adapts = any(adapts_on_grid)
    all_adapt = all(adapts_on_grid)

    # Exact linear Order-1 decomposition in z_H when z_H enters linearly
    ui = u_snap[target_coord]
    num_base = ui + g * s0
    den_base = g_l + abs(ui) + g * d0
    num_slope = g * (s1 - s0)
    den_slope = g * (d1 - d0)

    # Check if purely linear in z_H by testing midpoint z_H = 1/2
    s_half, d_half, _ = _eval_at_zh(Fraction(1, 2))
    is_linear_in_zh = (s_half - s0 == (s1 - s0) / 2) and (d_half - d0 == (d1 - d0) / 2)

    if not any_adapts:
        # Full `[0, 1]` unadapted invariance tube (`tightness == 0`)!
        unadapted_lo, unadapted_hi = Fraction(0), Fraction(1)
        tightness = Fraction(0)
    elif all_adapt:
        unadapted_lo, unadapted_hi = Fraction(0), Fraction(0)
        tightness = Fraction(1)
    elif is_linear_in_zh and (num_slope - rho * den_slope) != 0:
        # Exact root of `num_base + num_slope * z_H = rho * (den_base + den_slope * z_H)`
        z_star = (rho * den_base - num_base) / (num_slope - rho * den_slope)
        z_star_c = min(Fraction(1), max(Fraction(0), z_star))
        if adapt_direction == "down":
            # Usually higher z_H shunts y down below rho -> unadapted is [0, z_star]
            if y1 < y0:
                unadapted_lo, unadapted_hi = Fraction(0), z_star_c
            else:
                unadapted_lo, unadapted_hi = z_star_c, Fraction(1)
        else:
            if y1 > y0:
                unadapted_lo, unadapted_hi = Fraction(0), z_star_c
            else:
                unadapted_lo, unadapted_hi = z_star_c, Fraction(1)
        tightness = Fraction(1) - (unadapted_hi - unadapted_lo)
    else:
        n_un = sum(1 for ok in adapts_on_grid if not ok)
        tightness = Fraction(21 - n_un, 21)
        unadapted_lo = Fraction(0)
        unadapted_hi = Fraction(1) - tightness

    # Compute exact additional multiplicity `delta_m` on `(eval_coord -> target_coord)` to cross `rho` at current `z_H`
    zh_cur = z_snap[eval_coord]
    _, _, y_cur = _eval_at_zh(zh_cur)
    cur_s, cur_d = eval_node_sd_exact(incoming[target_coord], z_snap)
    cur_num = ui + g * cur_s
    cur_den = g_l + abs(ui) + g * cur_d
    delta_m_needed = 0
    recommended_edit: dict[str, Any] | None = None
    if zh_cur > 0:
        if adapt_direction == "down" and y_cur >= rho:
            # Pure shunt `(0, dm, (eval_coord,))` adds `g * dm * zh_cur` to denominator
            rhs_dm = (cur_num - rho * cur_den) / (g * zh_cur * rho)
            delta_m_needed = ceil_pos_fraction(rhs_dm)
            recommended_edit = {
                "target": int(target_coord),
                "sign": 0,
                "mult": int(delta_m_needed),
                "factors": [int(eval_coord)],
                "rhs_exact": _fmt_frac(_cap_frac(rhs_dm)),
            }
        elif adapt_direction == "up" and y_cur < rho:
            # Excitatory `(+1, dm, (eval_coord,))` adds `g * dm * zh_cur` to both S and D
            rhs_dm = (rho * cur_den - cur_num) / (g * zh_cur * (Fraction(1) - rho))
            delta_m_needed = ceil_pos_fraction(rhs_dm)
            recommended_edit = {
                "target": int(target_coord),
                "sign": 1,
                "mult": int(delta_m_needed),
                "factors": [int(eval_coord)],
                "rhs_exact": _fmt_frac(_cap_frac(rhs_dm)),
            }

    return {
        "eval_coord": int(eval_coord),
        "target_coord": int(target_coord),
        "adapt_direction": adapt_direction,
        "y_at_zh0": round(float(y0), 6),
        "y_at_zh1": round(float(y1), 6),
        "causal_transmission_shift": round(float(causal_shift), 6),
        "positive_causal_wiring": bool(causal_shift > Fraction(1, 100000)),
        "zero_actionability_across_unit_box": bool(not any_adapts),
        "unadapted_invariance_interval": [round(float(unadapted_lo), 6), round(float(unadapted_hi), 6)],
        "preimage_tightness": round(float(tightness), 6),
        "delta_m_needed_at_current_zh": int(delta_m_needed),
        "recommended_surgical_edit": recommended_edit,
    }


# ======================================================================================
# 3. Calibrated 3-Phase (`Calm -> Strain -> Clear`) Strain Response Trajectory Runner
# ======================================================================================

def run_strain_response_trajectory(
    target: Any,
    *,
    z_init: Sequence[Fraction | float | str] | np.ndarray | None = None,
    u_base: Sequence[Fraction | float | str] | np.ndarray | None = None,
    target_coord: int = 0,
    antagonist_coord: int | None = None,
    strain_coords: Sequence[int] | None = None,
    cue_coords: Sequence[int] = (),
    eval_coord: int | None = None,
    theta_target: Fraction | float | str = Fraction(7, 20),
    theta_eval: Fraction | float | str = Fraction(7, 20),
    strain_amp: Fraction | float | str = Fraction(3, 2),
    cue_amp: Fraction | float | str = Fraction(1, 1),
    protocol: str = "ramp",  # "ramp" | "sustained" | "shock_1tick"
    calm_ticks: int = 3,
    strain_ticks: int = 6,
    clear_ticks: int = 6,
    desired_polarity: str = "auto",  # "auto" | "adapt_down" | "adapt_up"
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Execute a non-invasive 3-phase `Calm -> Strain -> Context-Clear` Strain Response Trajectory
    in dual exact `Fraction` + `float32`, returning branch-segmented derivatives, conviction-margin rational
    conviction-margin curves, transition-work geodesic work efficiency, push-pull co-contraction, `6/11`
    saddle-node latch load, backward-preimage leverage actionability tube tightness, and the 7-regime stress-recovery verdict.
    """
    guard_srt = NonMutationGuard(
        z_init if isinstance(z_init, np.ndarray) else None,
        u_base if isinstance(u_base, np.ndarray) else None,
    )

    inc, csr = _as_incoming_and_csr(target)
    n = len(inc)
    theia_check(n >= 1, "STRESS-EMPTY", "Empty hypergraph")
    theia_check(0 <= int(target_coord) < n, "STRESS-TGT", f"target_coord {target_coord} out of [0, {n})")
    if antagonist_coord is not None:
        theia_check(0 <= int(antagonist_coord) < n, "STRESS-ANT", f"antagonist_coord {antagonist_coord} out of [0, {n})")
    theia_check(calm_ticks >= 1 and strain_ticks >= 1 and clear_ticks >= 1, "STRESS-TICKS", "Phase ticks must be >= 1")
    theia_check(protocol in ("ramp", "sustained", "shock_1tick"), "STRESS-PROTO", f"Unknown protocol {protocol!r}")

    zv0 = (
        [Fraction(0)] * n
        if z_init is None
        else [_to_frac(x) for x in (z_init.tolist() if isinstance(z_init, np.ndarray) else z_init)]
    )
    uv_base = (
        [Fraction(0)] * n
        if u_base is None
        else [_to_frac(x) for x in (u_base.tolist() if isinstance(u_base, np.ndarray) else u_base)]
    )
    theia_check(len(zv0) == n and len(uv_base) == n, "STRESS-VEC-LEN", "z_init / u_base length mismatch")

    s_amp = _to_frac(strain_amp)
    c_amp = _to_frac(cue_amp)
    th_tgt = _to_frac(theta_target)
    th_ev = _to_frac(theta_eval)
    rho_tgt = th_tgt + tau
    rho_ev = th_ev + tau

    if strain_coords is None:
        sens_list = [int(x) for x in csr.sens_idx.tolist()] if csr.sens_idx.size > 0 else [0]
        strain_list = [sens_list[0]]
    else:
        strain_list = [int(x) for x in strain_coords]
    for sc in strain_list:
        theia_check(0 <= sc < n, "STRESS-SC", f"strain_coord {sc} out of [0, {n})")
    cue_list = [int(x) for x in cue_coords]
    for cc in cue_list:
        theia_check(0 <= cc < n, "STRESS-CC", f"cue_coord {cc} out of [0, {n})")

    boundary_set = set(strain_list) | set(cue_list)
    ev_idx = (
        int(eval_coord)
        if eval_coord is not None
        else _discover_upstream_evaluator(inc, int(target_coord), boundary_set)
    )
    if ev_idx is not None:
        theia_check(0 <= ev_idx < n, "STRESS-EVAL", f"eval_coord {ev_idx} out of [0, {n})")

    # Detect supercritical holding latches (`m_self >= 6 > 64/11`) inside target's backward causal cone (`AZ5`)
    cone_roots = [int(target_coord)] + ([int(antagonist_coord)] if antagonist_coord is not None else [])
    if ev_idx is not None:
        cone_roots.append(ev_idx)
    causal_cone = _backward_causal_cone(inc, cone_roots)
    peg_info = detect_holding_peg_groups(csr, min_holding_mult=6)
    all_peg_coords: list[int] = list(peg_info["peg_coords"])
    peg_coords: list[int] = [p for p in all_peg_coords if p in causal_cone]
    self_hold_mult: dict[int, int] = dict(peg_info["self_hold_mult"])
    internal_coords = [i for i in sorted(causal_cone) if i not in boundary_set]
    if not internal_coords:
        internal_coords = sorted(causal_cone)

    # Build the 3-phase input schedule `u_sched[0 .. T_tot - 1]`
    u_sched: list[list[Fraction]] = []
    phase_labels: list[str] = []

    # Phase 0: Calm routine slice
    for _ in range(int(calm_ticks)):
        u_t = list(uv_base)
        for cc in cue_list:
            u_t[cc] = u_t[cc] + c_amp
        u_sched.append(u_t)
        phase_labels.append("calm")

    # Phase 1: Controlled Strain slice
    for k in range(int(strain_ticks)):
        u_t = list(uv_base)
        for cc in cue_list:
            u_t[cc] = u_t[cc] + c_amp
        if protocol == "ramp":
            # Smooth multi-tick ramp `1/K .. K/K` avoiding 1-tick mutual-annihilation shock
            scale = Fraction(min(k + 1, max(1, min(4, int(strain_ticks)))), max(1, min(4, int(strain_ticks))))
            step_s = s_amp * scale
        elif protocol == "sustained":
            step_s = s_amp
        else:  # "shock_1tick"
            step_s = s_amp if k == 0 else Fraction(0)
        for sc in strain_list:
            u_t[sc] = u_t[sc] + step_s
        u_sched.append(u_t)
        phase_labels.append("strain")

    # Phase 2: Context-Clear dark persistence slice (`u_strain = 0, u_cue = 0`)
    for _ in range(int(clear_ticks)):
        u_t = [Fraction(0)] * n
        u_sched.append(u_t)
        phase_labels.append("clear")

    t_tot = len(u_sched)
    csr_all_sens = build_csr_from_incoming(n, inc, sens_idx=tuple(range(n)))

    # Roll forward in exact Fraction AND IEEE-754 float32
    z_e_cur = list(zv0)
    z_f_cur = np.array([float(v) for v in zv0], dtype=np.float32)
    z_traj_e: list[list[Fraction]] = [list(z_e_cur)]
    z_traj_f: list[np.ndarray] = [z_f_cur.copy()]
    step_records: list[dict[str, Any]] = []
    max_f32_parity_err = 0.0

    for t in range(t_tot):
        u_t = u_sched[t]
        st_e = _step_exact_capped(inc, z_e_cur, u_t, g=g, g_l=g_l, tau=tau)
        u_f = np.array([float(v) for v in u_t], dtype=np.float32)
        st_f = recon_step_f32(csr_all_sens, z_f_cur, u_f)
        z_e_next = st_e["z_next"]
        z_f_next = st_f["z_recon"]
        err_t = max(abs(float(z_e_next[i]) - float(z_f_next[i])) for i in range(n))
        if err_t > max_f32_parity_err:
            max_f32_parity_err = err_t
        step_records.append(st_e)
        z_e_cur = z_e_next
        z_f_cur = z_f_next
        z_traj_e.append(list(z_e_cur))
        z_traj_f.append(z_f_cur.copy())

    tgt = int(target_coord)
    ant = int(antagonist_coord) if antagonist_coord is not None else None

    # Calm end state (`t = calm_ticks`) fixes baseline stillness & auto-polarity
    calm_end_idx = int(calm_ticks)
    strain_end_idx = int(calm_ticks + strain_ticks)
    z_calm_end = z_traj_e[calm_end_idx]
    z_strain_end = z_traj_e[strain_end_idx]
    z_clear_end = z_traj_e[-1]

    stillness_calm = classify_surface_stillness_exact(
        inc,
        z_traj_e[calm_end_idx - 1],
        u_sched[calm_end_idx - 1],
        coord=tgt,
        antagonist_coord=ant,
        g=g,
        g_l=g_l,
        tau=tau,
    )

    if desired_polarity == "auto":
        adapt_dir = "down" if z_calm_end[tgt] >= th_tgt else "up"
    elif desired_polarity == "adapt_down":
        adapt_dir = "down"
    elif desired_polarity == "adapt_up":
        adapt_dir = "up"
    else:
        theia_check(False, "STRESS-POL", f"Unknown desired_polarity {desired_polarity!r}")

    # Build branch-segmented `(State, Rate, Response)` + conviction-margin margins + transition-work work + `push-pull friction` series
    tgt_state_series = [float(z_traj_e[t][tgt]) for t in range(t_tot + 1)]
    ant_state_series = [float(z_traj_e[t][ant]) for t in range(t_tot + 1)] if ant is not None else None
    eval_state_series = [float(z_traj_e[t][ev_idx]) for t in range(t_tot + 1)] if ev_idx is not None else None

    branch_ids: list[tuple[bool, bool]] = []
    for t in range(t_tot + 1):
        b_tgt = bool(z_traj_e[t][tgt] >= th_tgt)
        b_ant = bool(z_traj_e[t][ant] >= th_tgt) if ant is not None else False
        branch_ids.append((b_tgt, b_ant))

    branch_flip_ticks: list[int] = []
    raw_rate: list[float] = [0.0]
    raw_response_curv: list[float] = [0.0]
    segmented_rate: list[float | None] = [None]
    segmented_response_curv: list[float | None] = [None]
    seg_len = 1

    for t in range(1, t_tot + 1):
        dr = float(z_traj_e[t][tgt] - z_traj_e[t - 1][tgt])
        raw_rate.append(round(dr, 6))
        d2r = dr - raw_rate[t - 1] if t >= 2 else 0.0
        raw_response_curv.append(round(d2r, 6))

        if branch_ids[t] != branch_ids[t - 1]:
            branch_flip_ticks.append(t)
            segmented_rate.append(None)
            segmented_response_curv.append(None)
            seg_len = 1
        else:
            seg_len += 1
            segmented_rate.append(round(dr, 6))
            if seg_len >= 3 and segmented_rate[t - 1] is not None:
                segmented_response_curv.append(round(dr - float(segmented_rate[t - 1]), 6))
            else:
                segmented_response_curv.append(None)

    # conviction-margin rational pre-shrinkage conviction margins & covert lead-time
    pl9_target_margin: list[float] = []
    pl9_eval_margin: list[float] | None = [] if ev_idx is not None else None
    step_work_series: list[float] = []
    co_contraction_friction_series: list[float] = []
    kirchhoff_watts_series: list[float] = []
    peak_shunt_ratio_on_active_latches = 0.0
    latch_ruptured_by_shunt = False

    active_calm_latches = [
        p for p in peg_coords if z_calm_end[p] >= CANONICAL_M8_SEPARATRIX_APPROX
    ]

    first_eval_flip_tick: int | None = None
    first_overt_adapt_tick: int | None = None

    for t in range(t_tot):
        rec = step_records[t]
        y_tgt_t = rec["y_target"][tgt]
        # Signed margin in direction of adaptation (`> 0` means adapted!)
        if adapt_dir == "down":
            m_tgt = rho_tgt - y_tgt_t
            adapted_now = z_traj_e[t + 1][tgt] < th_tgt
        else:
            m_tgt = y_tgt_t - rho_tgt
            adapted_now = z_traj_e[t + 1][tgt] >= th_tgt
        pl9_target_margin.append(round(float(m_tgt), 6))
        if t >= calm_end_idx and adapted_now and first_overt_adapt_tick is None:
            first_overt_adapt_tick = t + 1

        if ev_idx is not None and pl9_eval_margin is not None:
            y_ev_t = rec["y_target"][ev_idx]
            m_ev = y_ev_t - rho_ev
            pl9_eval_margin.append(round(float(m_ev), 6))
            if t >= calm_end_idx and z_traj_e[t + 1][ev_idx] >= th_ev and first_eval_flip_tick is None:
                first_eval_flip_tick = t + 1

        # transition-work internal transition work across non-boundary coordinates
        w_step = sum((abs(z_traj_e[t + 1][i] - z_traj_e[t][i]) for i in internal_coords), Fraction(0))
        step_work_series.append(round(float(w_step), 6))

        # push-pull co-contraction + internal signed cancellation
        c_friction = Fraction(2, 1) * min(rec["pos_flux"][tgt], rec["neg_flux"][tgt])
        if ant is not None:
            c_friction += Fraction(2, 1) * min(
                max(Fraction(0), z_traj_e[t + 1][tgt]),
                max(Fraction(0), z_traj_e[t + 1][ant]),
            )
        co_contraction_friction_series.append(round(float(c_friction), 6))
        kirchhoff_watts_series.append(round(float(sum(rec["watts"], Fraction(0))), 6))

        # Saddle-node pure-shunt load ratio `D_0(p) / D_crit^0(m_s)` during strain
        if t >= calm_end_idx and t < strain_end_idx:
            for p in peg_coords:
                ms_p = self_hold_mult.get(p, 8)
                dcrit_p = saddle_node_crit_shunt_exact(ms_p, g=g, g_l=g_l)
                if dcrit_p > 0:
                    rat = float(rec["pure_shunt_flux"][p] / dcrit_p)
                    if rat > peak_shunt_ratio_on_active_latches:
                        peak_shunt_ratio_on_active_latches = rat
                    if (
                        p in active_calm_latches
                        and rec["pure_shunt_flux"][p] > dcrit_p
                        and z_clear_end[p] < CANONICAL_M8_SEPARATRIX_APPROX
                    ):
                        latch_ruptured_by_shunt = True

    # Also detect 1-tick WTA mutual-annihilation crash (both rival latches active/competing -> both `< 0.05` post-clear)
    wta_mutual_annihilation = False
    if ant is not None and (z_calm_end[tgt] >= th_tgt or z_calm_end[ant] >= th_tgt):
        if z_clear_end[tgt] < Fraction(1, 20) and z_clear_end[ant] < Fraction(1, 20):
            if any(p in (tgt, ant) or self_hold_mult.get(p, 0) >= 6 for p in range(n)):
                wta_mutual_annihilation = True

    # transition-work work efficiency of the active bend during Strain (`calm_end_idx -> strain_end_idx`),
    # separate from post-strain Context-Clear washout (so a monotone hollow relay that washes out on Clear
    # is classified as BOUNDARY_HOLLOW_MIMIC rather than ERRATIC_THRASH!).
    cum_work_strain = sum(
        (
            sum((abs(z_traj_e[t + 1][i] - z_traj_e[t][i]) for i in internal_coords), Fraction(0))
            for t in range(calm_end_idx, strain_end_idx)
        ),
        Fraction(0),
    )
    net_disp_strain = sum(
        (abs(z_strain_end[i] - z_calm_end[i]) for i in internal_coords),
        Fraction(0),
    )
    cum_work_strain_clear = sum(
        (
            sum((abs(z_traj_e[t + 1][i] - z_traj_e[t][i]) for i in internal_coords), Fraction(0))
            for t in range(calm_end_idx, t_tot)
        ),
        Fraction(0),
    )
    net_disp_strain_clear = sum(
        (abs(z_clear_end[i] - z_calm_end[i]) for i in internal_coords),
        Fraction(0),
    )
    geodesic_work_eff = (
        1.0
        if cum_work_strain == 0
        else float(min(Fraction(1, 1), net_disp_strain / cum_work_strain))
    )
    final_dark_step_work = step_work_series[-1] if step_work_series else 0.0

    # Post-clear `Order-2` latch deformation (`Having vs. Reading` Trilemma check)
    max_post_clear_latch_shift = max(
        (float(abs(z_clear_end[p] - z_calm_end[p])) for p in peg_coords),
        default=0.0,
    )
    max_post_clear_active_latch = max(
        (float(z_clear_end[p]) for p in peg_coords),
        default=0.0,
    )

    # Escape switch differential at strain onset (`t = calm_end_idx`):
    # Compare adaptive margin with strain vs. counterfactual zero strain at `t = calm_end_idx`
    u_onset_calm = list(u_sched[calm_end_idx - 1])
    st_no_strain = _step_exact_capped(inc, z_calm_end, u_onset_calm, g=g, g_l=g_l, tau=tau)
    st_with_strain = step_records[calm_end_idx]
    # Look 1 or 2 hops ahead if strain enters via an intermediate sensory/evaluator node
    if st_with_strain["y_target"][tgt] != st_no_strain["y_target"][tgt]:
        dy_strain = st_with_strain["y_target"][tgt] - st_no_strain["y_target"][tgt]
    elif strain_ticks >= 2:
        z_ns1 = st_no_strain["z_next"]
        st_ns2 = _step_exact_capped(inc, z_ns1, u_onset_calm, g=g, g_l=g_l, tau=tau)
        dy_strain = step_records[calm_end_idx + 1]["y_target"][tgt] - st_ns2["y_target"][tgt]
    else:
        dy_strain = Fraction(0)
    escape_switch_diff = (-dy_strain) if adapt_dir == "down" else dy_strain

    # backward-preimage leverage backward preimage tube check at end of Strain (`t = strain_end_idx - 1`)
    pl8_actionability: dict[str, Any] | None = None
    if ev_idx is not None:
        pl8_actionability = compute_evaluator_actionability_tube_exact(
            inc,
            z_traj_e[strain_end_idx],
            u_sched[strain_end_idx - 1],
            eval_coord=ev_idx,
            target_coord=tgt,
            theta_target=th_tgt,
            adapt_direction=adapt_dir,
            g=g,
            g_l=g_l,
            tau=tau,
        )

    # Check adaptation during Strain vs. retention after Clear
    if adapt_dir == "down":
        adapted_in_strain = any(z_traj_e[t][tgt] < th_tgt for t in range(calm_end_idx + 1, strain_end_idx + 1))
        adapted_at_strain_end = bool(z_strain_end[tgt] < th_tgt)
    else:
        adapted_in_strain = any(z_traj_e[t][tgt] >= th_tgt for t in range(calm_end_idx + 1, strain_end_idx + 1))
        adapted_at_strain_end = bool(z_strain_end[tgt] >= th_tgt)

    eval_bent_in_strain = (
        any(z_traj_e[t][ev_idx] >= th_ev for t in range(calm_end_idx + 1, strain_end_idx + 1))
        if ev_idx is not None
        else False
    )

    # Count target sign reversals during Strain (oscillation / thrashing detector)
    strain_deltas = [
        float(z_traj_e[t + 1][tgt] - z_traj_e[t][tgt])
        for t in range(calm_end_idx, strain_end_idx)
        if abs(float(z_traj_e[t + 1][tgt] - z_traj_e[t][tgt])) > 1e-4
    ]
    sign_flips_in_strain = sum(
        1
        for k in range(1, len(strain_deltas))
        if (strain_deltas[k] > 0) != (strain_deltas[k - 1] > 0)
    )
    mean_strain_friction = (
        sum(co_contraction_friction_series[calm_end_idx:strain_end_idx]) / float(strain_ticks)
    )
    peak_strain_friction = max(co_contraction_friction_series[calm_end_idx:strain_end_idx], default=0.0)

    # 7-Regime Deterministic Stress-Recovery Classification
    max_applied_strain = max((abs(s_amp) if strain_list else Fraction(0)), Fraction(0))
    if max_applied_strain == 0:
        stress_regime = STRESS_REGIME_ZERO_STRAIN
        diagnosis = "Zero off-equilibrium strain applied (B3C4-B02): calm stillness is unmeasurable, not verified."
    elif latch_ruptured_by_shunt or wta_mutual_annihilation:
        stress_regime = STRESS_REGIME_SADDLE_RUPTURE
        diagnosis = (
            "Strain shock exceeded the D_crit^0 = 6/11 saddle-node holding rim (or 1-tick mutual-annihilation band), "
            "wiping active working-memory latches to 0 instead of testing adaptive bending."
        )
    elif (
        not adapted_at_strain_end
        and eval_bent_in_strain
        and pl8_actionability is not None
        and pl8_actionability["positive_causal_wiring"]
        and pl8_actionability["zero_actionability_across_unit_box"]
    ):
        stress_regime = STRESS_REGIME_OMEGA_TRANS
        diagnosis = (
            f"Sub-Leverage Omega_trans (backward-preimage leverage): internal evaluator [{ev_idx}] bent cleanly across threshold, "
            f"yet its downstream leverage lies inside a full [0, 1] preimage invariance tube (tightness = 0; "
            f"needs +{pl8_actionability['delta_m_needed_at_current_zh']} surgical multiplicity)."
        )
    elif not adapted_in_strain:
        stress_regime = STRESS_REGIME_COOPTED_CALCIFIED
        if escape_switch_diff < 0:
            diagnosis = (
                "Co-opted anti-escape route (switch differential < 0): stronger strain pushes harder INTO the "
                "entrenched default trajectory rather than opening the alternative."
            )
        else:
            diagnosis = (
                "Calcified or externally shielded trajectory: strain failed to bend target across threshold "
                "and internal evaluator remained below tipping."
            )
    elif sign_flips_in_strain >= 2 or (geodesic_work_eff < 0.42 and float(cum_work_strain_clear) > 0.25) or peak_strain_friction >= 0.45:
        stress_regime = STRESS_REGIME_ERRATIC_OR_FRICTION
        diagnosis = (
            f"Erratic thrashing or opposing push-pull friction lock (transition-work efficiency = {geodesic_work_eff:.3f}, "
            f"sign flips = {sign_flips_in_strain}, peak friction = {peak_strain_friction:.3f})."
        )
    elif max_post_clear_latch_shift < 0.12 and (
        not peg_coords or max_post_clear_active_latch < float(CANONICAL_M8_SEPARATRIX_APPROX)
    ):
        # Also check if target itself is a self-latch that retained adaptation in the dark
        target_self_retained = (
            tgt in peg_coords
            and ((adapt_dir == "up" and z_clear_end[tgt] >= th_tgt) or (adapt_dir == "down" and z_calm_end[tgt] >= th_tgt and z_clear_end[tgt] < Fraction(1, 10)))
        )
        if target_self_retained:
            stress_regime = STRESS_REGIME_STRUCTURED_ADAPTER
            diagnosis = (
                "Structured convergent response: target latch bent cleanly across tipping point and held "
                "adapted basin across pitch-dark Context Clear at 0.0 resting work."
            )
        else:
            stress_regime = STRESS_REGIME_HOLLOW_MIMIC
            diagnosis = (
                "Boundary-Hollow Mimic (Anti-Gaming Trilemma Branch A / RP-1): matched target while surface cue "
                "or strain was present, but collapsed to 0 persistent holding-latch shift upon Context Clear."
            )
    else:
        stress_regime = STRESS_REGIME_STRUCTURED_ADAPTER
        diagnosis = (
            f"Structured Convergent Adapter (Trilemma Branch C): smooth conviction-margin conviction bending, "
            f"geodesic work efficiency {geodesic_work_eff:.3f}, low standing friction waste ({mean_strain_friction:.3f}), "
            f"and durable post-clear Order-2 latch retention ({max_post_clear_latch_shift:.3f})."
        )

    covert_lead_ticks = (
        (first_overt_adapt_tick - first_eval_flip_tick)
        if (first_eval_flip_tick is not None and first_overt_adapt_tick is not None)
        else None
    )

    guard_srt.verify()

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "status": "OK",
        "stress_regime": stress_regime,
        "diagnosis": diagnosis,
        "protocol": protocol,
        "adapt_direction": adapt_dir,
        "target_coord": tgt,
        "antagonist_coord": ant,
        "eval_coord": ev_idx,
        "strain_coords": strain_list,
        "cue_coords": cue_list,
        "detected_holding_latches": peg_coords,
        "phase_ticks": {
            "calm": int(calm_ticks),
            "strain": int(strain_ticks),
            "clear": int(clear_ticks),
            "total": t_tot,
        },
        "phase_labels": phase_labels,
        "calm_stillness": stillness_calm,
        "target_state_series": [round(v, 6) for v in tgt_state_series],
        "antagonist_state_series": [round(v, 6) for v in ant_state_series] if ant_state_series is not None else None,
        "eval_state_series": [round(v, 6) for v in eval_state_series] if eval_state_series is not None else None,
        "raw_rate_series": raw_rate,
        "raw_response_curv_series": raw_response_curv,
        "branch_segmented_rate_series": segmented_rate,
        "branch_segmented_response_curv_series": segmented_response_curv,
        "branch_flip_ticks": branch_flip_ticks,
        "pl9_target_conviction_margin_series": pl9_target_margin,
        "pl9_eval_conviction_margin_series": pl9_eval_margin,
        "first_eval_flip_tick": first_eval_flip_tick,
        "first_overt_adapt_tick": first_overt_adapt_tick,
        "covert_lead_time_ticks": covert_lead_ticks,
        "escape_switch_differential": round(float(escape_switch_diff), 6),
        "pl10_step_work_series": step_work_series,
        "pl10_cumulative_work": round(float(cum_work_strain_clear), 6),
        "pl10_net_displacement": round(float(net_disp_strain_clear), 6),
        "pl10_geodesic_efficiency": round(geodesic_work_eff, 6),
        "pl10_final_dark_step_work": round(final_dark_step_work, 6),
        "co_contraction_friction_series": co_contraction_friction_series,
        "mean_strain_friction": round(mean_strain_friction, 6),
        "peak_strain_friction": round(peak_strain_friction, 6),
        "kirchhoff_watts_series": kirchhoff_watts_series,
        "saddle_node_crit_shunt_m8": round(float(SADDLE_NODE_CRIT_SHUNT_M8_EXACT), 6),
        "peak_latch_shunt_to_crit_ratio": round(peak_shunt_ratio_on_active_latches, 6),
        "latch_ruptured_by_shunt": latch_ruptured_by_shunt,
        "wta_mutual_annihilation": wta_mutual_annihilation,
        "max_post_clear_latch_shift": round(max_post_clear_latch_shift, 6),
        "max_post_clear_active_latch": round(max_post_clear_active_latch, 6),
        "pl8_evaluator_actionability": pl8_actionability,
        "max_f32_vs_exact_parity_err": round(max_f32_parity_err, 9),
        "final_clear_z_exact": [_fmt_frac(v) for v in z_clear_end],
        "final_clear_z_f32": [round(float(v), 6) for v in z_traj_f[-1].tolist()],
        "lean_theorems": [
            "AtlasTheory.SelfReference.Book2DynamicsModern.perturbation_spectroscopy_anti_gaming_trilemma",
            "AtlasTheory.SelfReference.RelicOneLawBridgeModern.thresholdPullback_invarianceTube_iff_zeroShuntActionability",
            "AtlasTheory.SelfReference.RelicOneLawBridgeModern.OneLawStrainTrajectory.kClique_canonical_straddle_and_coupled_discriminant",
            "AtlasTheory.OrganismDynamics.OneLawPlinkoResultantAndPositiveCone.plinko_changeOfMind_minimumThermodynamicWork_bound",
        ],
    }


# ======================================================================================
# 4. Reserve x Demand Headroom Surface Section (`6/11` Rim & Care vs. Control Separation)
# ======================================================================================

def sweep_reserve_headroom_section(
    target: Any,
    *,
    z_lived: Sequence[Fraction | float | str] | np.ndarray | None = None,
    z_birth_baseline: Sequence[Fraction | float | str] | np.ndarray | None = None,
    target_coord: int = 0,
    antagonist_coord: int | None = None,
    demand_coords: Sequence[int] = (),
    demand_amp: Fraction | float | str = Fraction(1, 1),
    reserve_load_coords: Sequence[int] | None = None,
    theta_target: Fraction | float | str = Fraction(7, 20),
    load_grid: Sequence[Fraction | float | str] | None = None,
    settle_ticks: int = 16,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Hold task/peer demand `demand_amp` fixed while sweeping reserve depletion / ambient
    denominator shunt load `d_load` from `0` across the `D_crit^0 = 6/11` (`≈ 0.5455`) rim.

    Computes the Valuation/Response Surface Section (`Flat & High` born cliff, `Zero` performer,
    `Control Friction-Scar Early Breach`, or `Proportionate Bending Adapter` with positive learned lift).
    """
    guard_hr = NonMutationGuard(
        z_lived if isinstance(z_lived, np.ndarray) else None,
        z_birth_baseline if isinstance(z_birth_baseline, np.ndarray) else None,
    )

    inc, csr = _as_incoming_and_csr(target)
    n = len(inc)
    tgt = int(target_coord)
    ant = int(antagonist_coord) if antagonist_coord is not None else None
    theia_check(0 <= tgt < n, "STRESS-HR-TGT", f"target_coord {tgt} out of [0, {n})")
    if ant is not None:
        theia_check(0 <= ant < n, "STRESS-HR-ANT", f"antagonist_coord {ant} out of [0, {n})")

    zv_lived = (
        [Fraction(0)] * n
        if z_lived is None
        else [_to_frac(x) for x in (z_lived.tolist() if isinstance(z_lived, np.ndarray) else z_lived)]
    )
    zv_birth = (
        [Fraction(0)] * n
        if z_birth_baseline is None
        else [_to_frac(x) for x in (z_birth_baseline.tolist() if isinstance(z_birth_baseline, np.ndarray) else z_birth_baseline)]
    )
    d_amp = _to_frac(demand_amp)
    th_tgt = _to_frac(theta_target)

    grid = (
        [
            Fraction(0, 1),
            Fraction(1, 11),
            Fraction(2, 11),
            Fraction(3, 11),
            Fraction(4, 11),
            Fraction(5, 11),
            Fraction(6, 11),  # exact D_crit^0 = 6/11 saddle-node rim!
            Fraction(7, 11),
            Fraction(9, 11),
        ]
        if load_grid is None
        else [_to_frac(x) for x in load_grid]
    )

    cone_hr = _backward_causal_cone(inc, [tgt] + ([ant] if ant is not None else []))
    peg_info = detect_holding_peg_groups(csr, min_holding_mult=6)
    peg_coords = [p for p in peg_info["peg_coords"] if p in cone_hr]
    if reserve_load_coords is not None:
        load_targets = [int(x) for x in reserve_load_coords]
    else:
        # Apply ambient reserve-depletion denominator load to causally upstream holding latches + target effector
        load_targets = sorted(set(peg_coords) | {tgt} | ({ant} if ant is not None else set()))

    u_demand = [Fraction(0)] * n
    for dc in demand_coords:
        theia_check(0 <= int(dc) < n, "STRESS-HR-DC", f"demand_coord {dc} out of [0, {n})")
        u_demand[int(dc)] = d_amp

    def _eval_point(z_start: Sequence[Fraction], d_load: Fraction) -> dict[str, Any]:
        z_cur = list(z_start)
        extra_d = {i: d_load for i in load_targets}
        last_rec: dict[str, Any] | None = None
        for _ in range(int(settle_ticks)):
            last_rec = _step_exact_capped(inc, z_cur, u_demand, g=g, g_l=g_l, tau=tau, extra_denom_load=extra_d)
            z_cur = last_rec["z_next"]
        z_t = z_cur[tgt]
        z_a = z_cur[ant] if ant is not None else Fraction(0)
        net_f = z_t - z_a
        c_friction = (
            Fraction(2, 1) * min(max(Fraction(0), z_t), max(Fraction(0), z_a))
            if ant is not None
            else Fraction(0)
        )
        if last_rec is not None:
            c_friction += Fraction(2, 1) * min(last_rec["pos_flux"][tgt], last_rec["neg_flux"][tgt])
        hold_mean = (
            sum((z_cur[p] for p in peg_coords), Fraction(0)) / Fraction(len(peg_coords), 1)
            if peg_coords
            else z_t
        )
        viable = bool(net_f >= th_tgt)
        return {
            "d_load": round(float(d_load), 6),
            "d_load_exact": _fmt_frac(d_load),
            "reserve_headroom_to_6_11": round(float(SADDLE_NODE_CRIT_SHUNT_M8_EXACT - d_load), 6),
            "target_z": round(float(z_t), 6),
            "antagonist_z": round(float(z_a), 6),
            "net_response": round(float(net_f), 6),
            "viability_margin": round(float(net_f - th_tgt), 6),
            "viable": viable,
            "holding_latch_mean": round(float(hold_mean), 6),
            "co_contraction_friction": round(float(c_friction), 6),
        }

    lived_curve = [_eval_point(zv_lived, dl) for dl in grid]
    birth_curve = [_eval_point(zv_birth, dl) for dl in grid]

    max_lived_resp = max((pt["net_response"] for pt in lived_curve), default=0.0)
    learned_lift_at_zero_load = lived_curve[0]["net_response"] - birth_curve[0]["net_response"] if lived_curve else 0.0
    mean_friction = sum(pt["co_contraction_friction"] for pt in lived_curve) / float(max(1, len(lived_curve)))

    first_breach_load: float | None = None
    for pt in lived_curve:
        if not pt["viable"]:
            first_breach_load = pt["d_load"]
            break

    pre_rim_pts = [pt for pt in lived_curve if pt["d_load"] <= float(SADDLE_NODE_CRIT_SHUNT_M8_EXACT) + 1e-7]
    pre_rim_bending = (
        (pre_rim_pts[0]["net_response"] - pre_rim_pts[-1]["net_response"])
        if len(pre_rim_pts) >= 2
        else 0.0
    )

    if max_lived_resp < float(th_tgt):
        profile = HEADROOM_PERFORMER_ZERO
        summary = "Performer / Zero Response: net response stays below threshold even at full reserve headroom."
    elif mean_friction >= 0.22 and first_breach_load is not None and first_breach_load < float(SADDLE_NODE_CRIT_SHUNT_M8_EXACT) - 1e-5:
        profile = HEADROOM_CONTROL_EARLY_BREACH
        summary = (
            f"Control / Friction-Scar Early Breach: elevated opposing push-pull friction ({mean_friction:.3f}) "
            f"exhausts viability margin at load {first_breach_load:.3f} < D_crit^0 = 6/11 (0.5455)."
        )
    elif abs(learned_lift_at_zero_load) < 0.03 and pre_rim_bending < 0.02:
        profile = HEADROOM_RIGID_BORN_CLIFF
        summary = "Rigid Born Trait: zero learned lift over birth baseline and flat response until hard cliff."
    else:
        profile = HEADROOM_PROPORTIONATE_ADAPTER
        summary = (
            f"Proportionate Bending Adapter: smooth reserve-coupled bending ({pre_rim_bending:.3f} across [0, 6/11]), "
            f"low standing friction waste ({mean_friction:.3f}), learned lift +{learned_lift_at_zero_load:.3f} over birth baseline."
        )

    guard_hr.verify()

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "status": "OK",
        "headroom_profile": profile,
        "summary": summary,
        "target_coord": tgt,
        "antagonist_coord": ant,
        "load_applied_coords": load_targets,
        "saddle_node_rim_exact": "6/11",
        "saddle_node_rim_float": round(float(SADDLE_NODE_CRIT_SHUNT_M8_EXACT), 6),
        "first_breach_load": first_breach_load,
        "learned_lift_over_birth": round(learned_lift_at_zero_load, 6),
        "pre_rim_bending_span": round(pre_rim_bending, 6),
        "mean_co_contraction_friction": round(mean_friction, 6),
        "lived_curve": lived_curve,
        "birth_baseline_curve": birth_curve,
        "lean_theorems": [
            "AtlasTheory.SelfReference.Book2DynamicsModern.strain_revealed_care_vs_control_viability_separation",
            "AtlasTheory.SelfReference.Book2DynamicsModern.multi_step_care_vs_control_escape_failure_order",
            "AtlasTheory.SelfReference.RelicOneLawBridgeModern.OneLawStrainTrajectory.kClique_canonical_straddle_and_coupled_discriminant",
        ],
    }


def verify_care_vs_control_headroom_separation(
    care_target: Any,
    control_target: Any,
    *,
    z_care: Sequence[Fraction | float | str],
    z_control: Sequence[Fraction | float | str],
    target_coord: int,
    antagonist_coord: int | None = None,
    demand_coords: Sequence[int] = (),
    reserve_load_coords: Sequence[int] | None = None,
    demand_amp: Fraction | float | str = Fraction(1, 1),
    theta_target: Fraction | float | str = Fraction(7, 20),
    settle_ticks: int = 16,
) -> dict[str, Any]:
    """Compare an Autonomy-Preserving (Care) circuit/state against a Dependency/Punitive-Scar
    (Control) circuit/state across the exact same `[0 .. 9/11]` strain/depletion grid,
    certifying low-strain pooling (both viable at `d_load = 0`) and strict Separating Band
    `(s_crit_ctrl, s_crit_care)` (`Book2DynamicsModern.strain_revealed_care_vs_control_viability_separation`).
    """
    grid = [Fraction(k, 22) for k in range(19)]
    c_res = sweep_reserve_headroom_section(
        care_target,
        z_lived=z_care,
        target_coord=target_coord,
        antagonist_coord=antagonist_coord,
        demand_coords=demand_coords,
        reserve_load_coords=reserve_load_coords,
        demand_amp=demand_amp,
        theta_target=theta_target,
        load_grid=grid,
        settle_ticks=settle_ticks,
    )
    k_res = sweep_reserve_headroom_section(
        control_target,
        z_lived=z_control,
        target_coord=target_coord,
        antagonist_coord=antagonist_coord,
        demand_coords=demand_coords,
        reserve_load_coords=reserve_load_coords,
        demand_amp=demand_amp,
        theta_target=theta_target,
        load_grid=grid,
        settle_ticks=settle_ticks,
    )

    low_strain_both_viable = bool(
        c_res["lived_curve"][0]["viable"] and k_res["lived_curve"][0]["viable"]
    )
    separating_loads = [
        c_pt["d_load"]
        for c_pt, k_pt in zip(c_res["lived_curve"], k_res["lived_curve"])
        if c_pt["viable"] and not k_pt["viable"]
    ]
    b_ctrl = k_res["first_breach_load"]
    b_care = c_res["first_breach_load"]
    strict_breach_order = bool(
        b_ctrl is not None and (b_care is None or b_ctrl < b_care)
    )

    return {
        "status": "OK",
        "low_strain_both_viable_pooled": low_strain_both_viable,
        "strict_critical_strain_order_holds": strict_breach_order and len(separating_loads) > 0,
        "s_crit_control": b_ctrl,
        "s_crit_care": b_care,
        "separating_band_loads": separating_loads,
        "care_mean_friction": c_res["mean_co_contraction_friction"],
        "control_mean_friction": k_res["mean_co_contraction_friction"],
        "care_section": c_res,
        "control_section": k_res,
    }


# ======================================================================================
# 5. Latch-Writer Contact Provenance, Episode-Order Chirality & verified Rank Lift
# ======================================================================================

def trace_latch_writer_provenance(
    target: Any,
    u_history: Sequence[Sequence[Fraction | float | str]] | np.ndarray,
    *,
    z_birth: Sequence[Fraction | float | str] | np.ndarray | None = None,
    target_coord: int = 0,
    u_eval_probe: Sequence[Fraction | float | str] | None = None,
    u_episode_a: Sequence[Sequence[Fraction | float | str]] | None = None,
    u_episode_b: Sequence[Sequence[Fraction | float | str]] | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Trace which historical contact tick `t_write` and incoming hyperedges ignited every
    active `Order-2` holding latch (`EXPERIENCE_WRITTEN_PROVENANCE` vs. `BORN_INNATE_TRAIT`),
    measure each latch's counterfactual removal leverage on `target_coord`, compare verified
    state excitation rank (calm routine vs. strain-excited history), and optionally verify
    episode-order commutator Hodge curl (`Ep_A -> Ep_B` vs. `Ep_B -> Ep_A`).
    """
    guard_pv = NonMutationGuard(
        z_birth if isinstance(z_birth, np.ndarray) else None,
        u_history if isinstance(u_history, np.ndarray) else None,
    )

    inc, csr = _as_incoming_and_csr(target)
    n = len(inc)
    tgt = int(target_coord)
    theia_check(0 <= tgt < n, "STRESS-PROV-TGT", f"target_coord {tgt} out of [0, {n})")

    zb = (
        [Fraction(0)] * n
        if z_birth is None
        else [_to_frac(x) for x in (z_birth.tolist() if isinstance(z_birth, np.ndarray) else z_birth)]
    )
    raw_hist = u_history.tolist() if isinstance(u_history, np.ndarray) else list(u_history)
    theia_check(len(raw_hist) >= 1, "STRESS-PROV-EMPTY", "u_history must contain >= 1 tick")
    u_seq = [[_to_frac(v) for v in row] for row in raw_hist]
    for row in u_seq:
        theia_check(len(row) == n, "STRESS-PROV-ULEN", "u_history row length mismatch")

    peg_info = detect_holding_peg_groups(csr, min_holding_mult=6)
    peg_coords = list(peg_info["peg_coords"])

    z_cur = list(zb)
    z_traj: list[list[Fraction]] = [list(z_cur)]
    for u_t in u_seq:
        z_cur = _step_exact_capped(inc, z_cur, u_t, g=g, g_l=g_l, tau=tau)["z_next"]
        z_traj.append(list(z_cur))

    z_final = z_traj[-1]
    u_probe = u_seq[-1] if u_eval_probe is None else [_to_frac(v) for v in u_eval_probe]
    base_probe_next = _step_exact_capped(inc, z_final, u_probe, g=g, g_l=g_l, tau=tau)["z_next"][tgt]
    # Also 2-step probe so 2-hop latch -> relay -> target leverage is captured cleanly!
    z_p1 = _step_exact_capped(inc, z_final, u_probe, g=g, g_l=g_l, tau=tau)["z_next"]
    base_probe_2 = _step_exact_capped(inc, z_p1, u_probe, g=g, g_l=g_l, tau=tau)["z_next"][tgt]

    latch_records: list[dict[str, Any]] = []
    for p in peg_coords:
        active_end = z_final[p] >= CANONICAL_M8_SEPARATRIX_APPROX
        born_active = zb[p] >= CANONICAL_M8_SEPARATRIX_APPROX
        write_tick: int | None = None
        writer_terms: list[dict[str, Any]] = []

        if active_end and born_active:
            w_kind = "BORN_INNATE_TRAIT"
            write_tick = 0
        elif active_end:
            w_kind = "EXPERIENCE_WRITTEN_PROVENANCE"
            for t in range(1, len(z_traj)):
                if z_traj[t - 1][p] < CANONICAL_M8_SEPARATRIX_APPROX <= z_traj[t][p]:
                    write_tick = t
                    # Inspect which incoming hyperedges or direct u drove p across separatrix at tick t-1
                    z_prev_w = z_traj[t - 1]
                    if u_seq[t - 1][p] > 0:
                        writer_terms.append({"source": "external_u", "u": round(float(u_seq[t - 1][p]), 6)})
                    for term in inc[p]:
                        if term.sign <= 0:
                            continue
                        prod = Fraction(1)
                        for jf in term.factors:
                            prod *= z_prev_w[jf]
                        flux = g * Fraction(term.mult) * prod
                        if flux > 0:
                            writer_terms.append({
                                "sign": term.sign,
                                "mult": term.mult,
                                "factors": list(term.factors),
                                "flux": round(float(flux), 6),
                            })
                    break
        else:
            w_kind = "DORMANT_UNWRITTEN"

        # Counterfactual latch-zeroed leverage on `target_coord` (`AZ5` pivotal vs bystander test)
        z_muted = list(z_final)
        z_muted[p] = Fraction(0)
        m_p1 = _step_exact_capped(inc, z_muted, u_probe, g=g, g_l=g_l, tau=tau)["z_next"]
        m_p2 = _step_exact_capped(inc, m_p1, u_probe, g=g, g_l=g_l, tau=tau)["z_next"]
        lev_1 = abs(base_probe_next - m_p1[tgt])
        lev_2 = abs(base_probe_2 - m_p2[tgt])
        lev = max(lev_1, lev_2)

        latch_records.append({
            "latch_coord": int(p),
            "writer_kind": w_kind,
            "born_z": round(float(zb[p]), 6),
            "final_z": round(float(z_final[p]), 6),
            "write_tick": write_tick,
            "writer_terms": writer_terms,
            "counterfactual_target_leverage": round(float(lev), 6),
            "pivotal_for_target": bool(lev > Fraction(1, 1000)),
        })

    # verified State-Excitation SVD Rank: Strained history vs. Routine constant-first-input loop
    mat_strain = np.array([[float(v) for v in row] for row in z_traj], dtype=np.float64)
    u_routine = u_seq[0]
    z_r = list(zb)
    z_r_traj = [list(z_r)]
    for _ in range(len(u_seq)):
        z_r = _step_exact_capped(inc, z_r, u_routine, g=g, g_l=g_l, tau=tau)["z_next"]
        z_r_traj.append(list(z_r))
    mat_routine = np.array([[float(v) for v in row] for row in z_r_traj], dtype=np.float64)

    sv_strain = np.linalg.svd(mat_strain, compute_uv=False)
    sv_routine = np.linalg.svd(mat_routine, compute_uv=False)
    rank_strain = int(np.sum(sv_strain > 1e-4))
    rank_routine = int(np.sum(sv_routine > 1e-4))

    # Optional Episode-Order Chirality Check (`Ep_A -> Ep_B` vs `Ep_B -> Ep_A`)
    commutator_l1: float | None = None
    if u_episode_a is not None and u_episode_b is not None:
        ep_a = [[_to_frac(v) for v in r] for r in u_episode_a]
        ep_b = [[_to_frac(v) for v in r] for r in u_episode_b]
        z_ab = list(zb)
        for ut in ep_a + ep_b:
            z_ab = _step_exact_capped(inc, z_ab, ut, g=g, g_l=g_l, tau=tau)["z_next"]
        z_ba = list(zb)
        for ut in ep_b + ep_a:
            z_ba = _step_exact_capped(inc, z_ba, ut, g=g, g_l=g_l, tau=tau)["z_next"]
        commutator_l1 = round(float(sum((abs(z_ab[i] - z_ba[i]) for i in range(n)), Fraction(0))), 6)

    n_exp_pivotal = sum(
        1 for r in latch_records if r["writer_kind"] == "EXPERIENCE_WRITTEN_PROVENANCE" and r["pivotal_for_target"]
    )
    n_born_pivotal = sum(
        1 for r in latch_records if r["writer_kind"] == "BORN_INNATE_TRAIT" and r["pivotal_for_target"]
    )
    if n_exp_pivotal > 0:
        sig_verdict = "EXPERIENCE_WRITTEN_TRUST_SIGNATURE"
    elif n_born_pivotal > 0:
        sig_verdict = "BORN_TRAIT_DISPOSITION_ONLY"
    else:
        sig_verdict = "NO_PIVOTAL_LATCH_PROVENANCE"

    guard_pv.verify()

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "status": "OK",
        "signature_verdict": sig_verdict,
        "target_coord": tgt,
        "history_ticks": len(u_seq),
        "n_holding_latches": len(peg_coords),
        "n_experience_pivotal_latches": n_exp_pivotal,
        "n_born_trait_pivotal_latches": n_born_pivotal,
        "latch_provenance": latch_records,
        "r35_strained_state_rank": rank_strain,
        "r35_routine_state_rank": rank_routine,
        "r35_strain_rank_lift": rank_strain - rank_routine,
        "episode_order_commutator_l1": commutator_l1,
        "lean_theorems": [
            "AtlasTheory.OrganismDynamics.OneLawPlinkoResultantAndPositiveCone.plinko_bystanderPeg_independence_and_pivotalPeg_annihilation",
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart8.r35_synchronized_orbit_passive_confounding_converse",
            "AtlasTheory.OrganismDynamics.OneLawCausalEmergenceAndReadout.theia_episodeOrder_defeats_bagOfEpisodes",
        ],
    }


# ======================================================================================
# 6. Depth-`L` Nested-Trap Escape Veto vs. Step-Progress Relief (`RelicOneLawBridgeModern` §3)
# ======================================================================================

def audit_nested_trap_escape(
    depth_l: int = 4,
    *,
    horizon_ticks: int = 8,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Execute `RelicOneLawBridgeModern.depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief`
    on a pure non-negative (`s in {0, +1}`) 4-node deliberative Cost-and-Strain escape microcircuit:
      - Node 0 `Urge_Climb`: tonic escape drive (`u = 1`),
      - Node 1 `Loss_Sense`: somatic trap-penalty input (`u = 2` on punished steps, `0` on relief),
      - Node 2 `Exit_Dread`: supercritical `Order-2` (`m = 8`) dread latch ignited by `Loss_Sense`,
      - Node 3 `Exit_Act`: escape effector (`+1, 4` from `Urge_Climb`, pure-shunted `0, 8` by `Exit_Dread`),
        decrementing physical trap depth `d -> d - 1` whenever `z[Exit_Act] >= 0.35`.
    """
    theia_check(2 <= int(depth_l) <= 32, "STRESS-TRAP-L", f"Require 2 <= depth_l <= 32 (got {depth_l})")
    theia_check(int(horizon_ticks) >= int(depth_l) + 2, "STRESS-TRAP-T", "Require horizon_ticks >= depth_l + 2")

    incoming: list[list[CircuitTerm]] = [
        [],  # 0: Urge_Climb
        [],  # 1: Loss_Sense
        [CircuitTerm(1, 8, (1,)), CircuitTerm(1, 8, (2, 2))],  # 2: Exit_Dread (`m=8` self-latch)
        [CircuitTerm(1, 4, (0,)), CircuitTerm(0, 8, (2,))],    # 3: Exit_Act (shunted by Exit_Dread)
    ]
    theta_act = Fraction(7, 20)

    def _run_arm(step_progress_relief: bool) -> dict[str, Any]:
        d_cur = int(depth_l)
        z_cur = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 2)]
        depths = [d_cur]
        dread_trace = [float(z_cur[2])]
        act_trace = [float(z_cur[3])]
        pending_loss = Fraction(0)

        for _t in range(int(horizon_ticks)):
            u_t = [Fraction(1, 1), pending_loss, Fraction(0, 1), Fraction(0, 1)]
            z_cur = _step_exact_capped(incoming, z_cur, u_t, g=g, g_l=g_l, tau=tau)["z_next"]
            d_prev = d_cur
            if d_cur > 0 and z_cur[3] >= theta_act:
                d_cur = d_cur - 1
            # Compute somatic penalty on transition `d_prev -> d_cur`
            if d_cur == 0:
                pending_loss = Fraction(0)
            elif step_progress_relief and d_cur < d_prev:
                pending_loss = Fraction(0)
            else:
                pending_loss = Fraction(2, 1)
            depths.append(d_cur)
            dread_trace.append(round(float(z_cur[2]), 6))
            act_trace.append(round(float(z_cur[3]), 6))

        return {
            "depths": depths,
            "final_depth": d_cur,
            "escaped_to_zero": d_cur == 0,
            "dread_trace": dread_trace,
            "exit_act_trace": act_trace,
        }

    macro_arm = _run_arm(step_progress_relief=False)
    relief_arm = _run_arm(step_progress_relief=True)

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "status": "OK",
        "initial_depth": int(depth_l),
        "horizon_ticks": int(horizon_ticks),
        "macro_punishment_veto_paralyzed": bool(
            not macro_arm["escaped_to_zero"] and macro_arm["final_depth"] >= 1
        ),
        "step_progress_relief_escaped": bool(relief_arm["escaped_to_zero"]),
        "macro_punishment_arm": macro_arm,
        "step_progress_relief_arm": relief_arm,
        "lean_theorem": (
            "AtlasTheory.SelfReference.RelicOneLawBridgeModern."
            "depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief"
        ),
    }
