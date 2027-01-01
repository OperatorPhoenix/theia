"""theia_dynamics.core._microscope_leverage -- Exact `O(1)` Cohort-Removal Identity, 2nd-Order Mobius Synergy & Backward DAG.

Implements Section 4 of `AtlasTheory.OrganismDynamics.OneLawCausalEmergenceAndReadout`:
  - `exact_cohort_removal_shift`: exact closed-form `y - y_{\\C} = g * (dS - y * dD) / (gL + |u| + g * (D - dD))`
    placing `+1`, `-1`, and `s_e = 0` denominator shunts on one unified scale without re-summing remaining edges,
  - `audit_second_order_mobius_synergy`: 4-point `muted_edges` replay separating multiplicative `Order-2/3`
    AND-conjunctions (`I > 0`) from redundant saturation-masked backup wings (`I < 0` or zero 1st-order diff),
  - `decompile_backward_leverage_dag`: cumulative-leverage backward provenance DAG (replacing raw-flux `top_k=3`
    and whole-node clamping with unified divisive leverage + `muted_edges` cohort replay).
"""
from __future__ import annotations

from typing import Any, Sequence

import numpy as np

from .readout import recon_step_f32
from .schema import (
    F32,
    GL_F32,
    G_F32,
    NonMutationGuard,
    TheiaCircuit,
    TAU_F32,
    coerce_circuit,
    decode_edge_meta,
    edge_factors,
    theia_check,
)


def _shrink_scalar(y: float, tau: float) -> float:
    if y > tau:
        return y - tau
    if y < -tau:
        return y + tau
    return 0.0


def exact_cohort_removal_shift(
    csr_like: Any,
    forces: dict[str, Any],
    target_i: int,
    cohort_edges: Sequence[int],
    *,
    g: float = float(G_F32),
    g_l: float = float(GL_F32),
    tau: float = float(TAU_F32),
) -> dict[str, Any]:
    """Compute exact single-step target & post-shrinkage shift when muting `cohort_edges` into `target_i`
    using `theia_exactCohortRemoval_identity` in `O(|C|)` arithmetic.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    i = int(target_i)
    theia_check(0 <= i < csr.n_coords, "TARGET-RANGE", f"target_i={i} out of bounds")
    e_lo, e_hi = int(csr.row_off[i]), int(csr.row_off[i + 1])
    c_set = sorted(set(int(e) for e in cohort_edges))
    for e in c_set:
        theia_check(e_lo <= e < e_hi, "COHORT-OWNER", f"Edge {e} does not target coordinate {i} ({e_lo}..{e_hi - 1})")

    u_i = float(forces["u_full"][i])
    s_i = float(forces["S"][i])
    d_i = float(forces["D"][i])
    den_i = g_l + abs(u_i) + g * d_i
    y_i = (u_i + g * s_i) / den_i

    ds_c = sum(float(forces["edge_num_flux"][e]) for e in c_set)
    dd_c = sum(float(forces["edge_am"][e]) for e in c_set)
    den_c = g_l + abs(u_i) + g * max(0.0, d_i - dd_c)
    # Exact algebraic removal identity: y - y_C = g * (dS_C - y * dD_C) / den_C
    delta_y_closed = g * (ds_c - y_i * dd_c) / den_c
    y_c = y_i - delta_y_closed
    z_i = _shrink_scalar(y_i, tau)
    z_c = _shrink_scalar(y_c, tau)
    return {
        "target_i": i,
        "cohort_edges": c_set,
        "y_intact": y_i,
        "y_removed_closed_form": y_c,
        "y_drop_intact_minus_removed": delta_y_closed,
        "z_intact": z_i,
        "z_removed_closed_form": z_c,
        "z_drop_intact_minus_removed": z_i - z_c,
        "dS_cohort": ds_c,
        "dD_cohort": dd_c,
    }


def _rollout_with_muted_edges(
    csr: TheiaCircuit,
    z_start: np.ndarray,
    u_seq: Sequence[np.ndarray | Sequence[float] | None],
    muted_edge_indices: Sequence[int],
    *,
    g: np.float32 = G_F32,
    g_l: np.float32 = GL_F32,
    tau: np.float32 = TAU_F32,
) -> tuple[np.ndarray, np.ndarray]:
    """Replay `len(u_seq)` steps with `muted_edge_indices` zeroed (`0` node clamping, preserving shared sites)."""
    mask = np.asarray(sorted(set(int(e) for e in muted_edge_indices)), dtype=np.int32) if muted_edge_indices else None
    z_cur = np.array(z_start, dtype=np.float32, copy=True)
    y_last = np.zeros(csr.n_coords, dtype=np.float32)
    for u_step in u_seq:
        res = recon_step_f32(csr, z_cur, u_step, muted_edges=mask, g=g, g_l=g_l, tau=tau)
        z_cur = res["z_recon"]
        y_last = res["y_target"]
    return y_last, z_cur


def audit_second_order_mobius_synergy(
    csr_like: Any,
    z_start: np.ndarray,
    target_i: int,
    cohort_a_edges: Sequence[int],
    cohort_b_edges: Sequence[int],
    *,
    u_seq: Sequence[np.ndarray | Sequence[float] | None] | None = None,
    use_post_shrink_z: bool = True,
    tol: float = 1e-6,
) -> dict[str, Any]:
    """4-point `muted_edges` cohort replay computing exact 2nd-order Mobius / Harsanyi synergy:
        I(A, B) = f_11 - f_10 - f_01 + f_00
    Separates `Order-2/3` multiplicative conjunctions (`I > 0`) from redundant saturation-masked
    backup wings (`I < 0` on single-step divisive compression, or `max(|d_A|, |d_B|) == 0 < |d_AB|`
    under multi-step saturating latch lock).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    steps_u = [None] if not u_seq else list(u_seq)
    ca = sorted(set(int(e) for e in cohort_a_edges))
    cb = sorted(set(int(e) for e in cohort_b_edges))
    cab = sorted(set(ca) | set(cb))

    with NonMutationGuard(z_start):
        y11, z11 = _rollout_with_muted_edges(csr, z_start, steps_u, ())
        y10, z10 = _rollout_with_muted_edges(csr, z_start, steps_u, cb)  # A present, B muted
        y01, z01 = _rollout_with_muted_edges(csr, z_start, steps_u, ca)  # A muted, B present
        y00, z00 = _rollout_with_muted_edges(csr, z_start, steps_u, cab)  # both A and B muted

    i = int(target_i)
    f11 = float(z11[i] if use_post_shrink_z else y11[i])
    f10 = float(z10[i] if use_post_shrink_z else y10[i])
    f01 = float(z01[i] if use_post_shrink_z else y01[i])
    f00 = float(z00[i] if use_post_shrink_z else y00[i])

    drop_a_alone = f11 - f01
    drop_b_alone = f11 - f10
    drop_joint = f11 - f00
    # Harsanyi / Mobius 2nd-order interaction: f11 - f10 - f01 + f00 == drop_a_alone + drop_b_alone - drop_joint
    mobius_i2 = f11 - f10 - f01 + f00
    # Knockout-collapse excess: how much larger the joint knockout drop is than the sum of single knockouts
    joint_collapse_excess = abs(drop_joint) - (abs(drop_a_alone) + abs(drop_b_alone))
    first_order_masked = (max(abs(drop_a_alone), abs(drop_b_alone)) <= tol) and (abs(drop_joint) > 10.0 * tol)

    if first_order_masked or (f11 * mobius_i2 < -tol and abs(drop_joint) > tol):
        mechanism = "REDUNDANT_SATURATION_MASKING"
    elif f11 * mobius_i2 > tol:
        mechanism = "MULTIPLICATIVE_CONJUNCTION"
    else:
        mechanism = "ADDITIVE_OR_INDEPENDENT"

    return {
        "target_i": i,
        "f_11_intact": f11,
        "f_10_mute_b": f10,
        "f_01_mute_a": f01,
        "f_00_mute_both": f00,
        "drop_mute_a": drop_a_alone,
        "drop_mute_b": drop_b_alone,
        "drop_mute_both": drop_joint,
        "mobius_second_order": mobius_i2,
        "joint_collapse_excess": joint_collapse_excess,
        "first_order_completely_masked": first_order_masked,
        "mechanism": mechanism,
    }


def decompile_backward_leverage_dag(
    csr_like: Any,
    z_history: Sequence[np.ndarray],
    u_history: Sequence[np.ndarray | Sequence[float] | None],
    target_i: int,
    *,
    horizon: int = 6,
    cumulative_coverage: float = 0.95,
    max_edges_per_node: int = 64,
    counterfactual_cohorts: bool = True,
    max_cf_cohorts: int = 8,
) -> dict[str, Any]:
    """Backward causal provenance DAG ranked by unified single-step removal leverage (`|y - y_{\\{e}}|`),
    selecting incoming hyperedges up to `cumulative_coverage` (covering distributed `F1c` concentrators,
    `±1` drivers, and `s_e = 0` pure-denominator shunts) and verifying multi-step `muted_edges` cohorts.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(z_history) >= 2, "HIST-LEN", "z_history must contain at least [z_0, z_1]")
    t_end = len(z_history) - 1
    steps = min(int(horizon), t_end)
    roff, eds = csr.row_off, csr.edges

    frontier: set[int] = {int(target_i)}
    dag_edges: list[dict[str, Any]] = []
    edge_cum_leverage: dict[int, float] = {}
    source_cohort_edges: dict[int, set[int]] = {}

    for h in range(steps):
        t_cur, t_prv = t_end - h, t_end - h - 1
        u_step = u_history[t_prv] if t_prv < len(u_history) else None
        forces = recon_step_f32(csr, z_history[t_prv], u_step)
        nxt: set[int] = set()

        for tgt in sorted(frontier):
            scored: list[tuple[float, int, dict[str, Any]]] = []
            for e in range(int(roff[tgt]), int(roff[tgt + 1])):
                if float(forces["edge_am"][e]) == 0.0:
                    continue
                rem = exact_cohort_removal_shift(csr, forces, tgt, (e,))
                lev = abs(float(rem["y_drop_intact_minus_removed"]))
                if lev <= 1e-12:
                    continue
                scored.append((lev, e, rem))
            if not scored:
                continue
            scored.sort(key=lambda t: (-t[0], t[1]))
            tot_lev = sum(t[0] for t in scored)
            acc = 0.0
            kept = 0
            for lev, e, rem in scored:
                if kept >= max_edges_per_node:
                    break
                facs = edge_factors(eds, e)
                sg = int(forces["edge_sign"][e])
                dag_edges.append(
                    {
                        "step": t_cur,
                        "target": tgt,
                        "edge_idx": e,
                        "sign_s": sg,
                        "factors": facs,
                        "exact_y_removal_shift": round(float(rem["y_drop_intact_minus_removed"]), 6),
                        "shunt_share": round(float(forces["edge_shunt_share"][e]), 6),
                    }
                )
                edge_cum_leverage[e] = edge_cum_leverage.get(e, 0.0) + lev
                for jf in facs:
                    source_cohort_edges.setdefault(jf, set()).add(e)
                    nxt.add(jf)
                acc += lev
                kept += 1
                if tot_lev > 0.0 and (acc / tot_lev) >= cumulative_coverage:
                    break
        frontier = nxt
        if not frontier:
            break

    cf_cohorts: list[dict[str, Any]] = []
    if counterfactual_cohorts and steps > 0 and source_cohort_edges:
        orig_val = float(z_history[t_end][target_i])
        u_window = [u_history[ts] if ts < len(u_history) else None for ts in range(t_end - steps, t_end)]
        ranked_sources = sorted(
            (
                (sum(edge_cum_leverage.get(e, 0.0) for e in es), src, sorted(es))
                for src, es in source_cohort_edges.items()
            ),
            key=lambda item: (-item[0], item[1]),
        )[:max_cf_cohorts]
        for score_w, src_coord, es_list in ranked_sources:
            _, z_cf = _rollout_with_muted_edges(csr, z_history[t_end - steps], u_window, es_list)
            cf_val = float(z_cf[target_i])
            cf_cohorts.append(
                {
                    "source_coord": src_coord,
                    "muted_edge_cohort": es_list,
                    "cumulative_leverage": round(score_w, 6),
                    "orig_target": round(orig_val, 6),
                    "cf_target": round(cf_val, 6),
                    "delta_target": round(cf_val - orig_val, 6),
                }
            )

    return {
        "target_i": int(target_i),
        "target_value": round(float(z_history[t_end][target_i]), 6),
        "horizon_steps": steps,
        "cumulative_coverage": cumulative_coverage,
        "dag_edges": dag_edges,
        "upstream_roots": sorted(frontier),
        "cohort_counterfactual_replay": cf_cohorts,
    }


def audit_core_rigidity_and_disinhibition(
    csr_like: Any,
    z_cur: np.ndarray,
    core_coords: Sequence[int],
    *,
    g: float = float(G_F32),
    g_l: float = float(GL_F32),
    tau: float = float(TAU_F32),
    test_external_amplitude: float = 65536.0,
    probe_steps: int = 12,
) -> dict[str, Any]:
    """Audit external-amplitude opposing-write rigidity ceilings (`theia_externalAmplitude_monomial_strictlyLtOne`
    & `theia_externalAmplitude_coreRigidity_shielding`) alongside the exact internal pure-denominator
    disinhibition pulse required to unlock an entrenched core (`theia_internalDisinhibition_shuntOverride_unlocksCore`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    c_set = {int(c) for c in core_coords}
    theia_check(len(c_set) > 0, "CORE-EMPTY", "core_coords must be non-empty")
    for c in c_set:
        theia_check(0 <= c < csr.n_coords, "CORE-OOB", f"core coord {c} out of range")

    roff, eds = csr.row_off, csr.edges
    with NonMutationGuard(z_cur):
        zc = np.array(z_cur, dtype=np.float32, copy=True)
        forces = recon_step_f32(csr, zc, None)

        per_node: list[dict[str, Any]] = []
        all_shielded = True
        max_unlock_d0 = 0.0
        for i in sorted(c_set):
            sgn_i = 1.0 if float(zc[i]) >= 0.0 else -1.0
            s_core = 0.0
            d_core = 0.0
            m_core = 0
            m_opp = 0
            d0_live = float(forces["pure_shunt_flux"][i])
            for e in range(int(roff[i]), int(roff[i + 1])):
                sg, mult = decode_edge_meta(eds["meta"][e])
                if sg == 0:
                    continue
                facs = edge_factors(eds, e)
                if all(jf in c_set for jf in facs):
                    s_core += sgn_i * float(forces["edge_num_flux"][e])
                    d_core += float(forces["edge_am"][e])
                    if len(facs) >= 2:
                        m_core += mult
                else:
                    m_opp += mult

            # All-time `[1/2, 1)` basin shielding check evaluated at the `y = 1/2` basin floor
            # (`S_core(1/2) = D_core(1/2) = m_core / 4`, `theia_externalAmplitude_coreRigidity_shielding`):
            s_floor = 0.25 * float(m_core) if m_core > 0 else s_core
            d_floor = 0.25 * float(m_core) if m_core > 0 else d_core
            lhs = (0.5 + tau) * (g_l + g * (d_floor + d0_live + float(m_opp)))
            rhs = g * (s_floor - float(m_opp))
            shielded = bool(rhs >= lhs and abs(float(zc[i])) >= 0.5)
            if not shielded:
                all_shielded = False
            eff_m = m_core if m_core > 0 else int(round(d_core))
            d0_unlock = max(0.0, (float(eff_m) / 4.0) - (g_l / g))
            if d0_unlock > max_unlock_d0:
                max_unlock_d0 = d0_unlock

            per_node.append(
                {
                    "coord": i,
                    "z_cur": round(float(zc[i]), 6),
                    "s_core_aligned": round(s_core, 6),
                    "d_core": round(d_core, 6),
                    "d0_live": round(d0_live, 6),
                    "m_core_order2": m_core,
                    "m_opp_ceiling_any_external_u": m_opp,
                    "shield_margin_rhs_minus_lhs": round(rhs - lhs, 6),
                    "shielded_against_unbounded_external_u": shielded,
                    "d0_internal_unlock_threshold": round(d0_unlock, 6),
                }
            )

        n_sens = int(csr.sens_idx.size)
        u_loud = np.full(n_sens, -abs(float(test_external_amplitude)), dtype=np.float32)
        z_loud = zc.copy()
        max_realized_opp = 0.0
        for _ in range(max(1, int(probe_steps))):
            f_step = recon_step_f32(csr, z_loud, u_loud if n_sens > 0 else None)
            for i in c_set:
                opp_i = 0.0
                for e in range(int(roff[i]), int(roff[i + 1])):
                    sg, _ = decode_edge_meta(eds["meta"][e])
                    if sg != 0 and not all(jf in c_set for jf in edge_factors(eds, e)):
                        opp_i += abs(float(f_step["edge_num_flux"][e]))
                if opp_i > max_realized_opp:
                    max_realized_opp = opp_i
            z_loud = f_step["z_recon"]

        loud_preserved_signs = all(
            (float(z_loud[i]) * float(zc[i]) > 0.0) and (abs(float(z_loud[i])) >= 0.5 - 1e-4)
            for i in c_set
            if abs(float(zc[i])) > 1e-4
        )

        d0_pulse = F32(max_unlock_d0 + 0.5)
        g32, gl32, tau32 = F32(g), F32(g_l), F32(tau)
        z_dis = zc.copy()
        for _ in range(max(4, int(probe_steps))):
            f_st = recon_step_f32(csr, z_dis, None)
            d_vec = f_st["D"].copy()
            for i in c_set:
                d_vec[i] = F32(d_vec[i] + d0_pulse)
            y_t = np.divide(F32(g32 * f_st["S"]), F32(gl32 + F32(g32 * d_vec)), dtype=np.float32)
            z_nxt = np.zeros_like(y_t)
            pm = y_t > tau32
            nm = y_t < F32(-tau32)
            z_nxt[pm] = F32(y_t[pm] - tau32)
            z_nxt[nm] = F32(y_t[nm] + tau32)
            z_dis = z_nxt
        max_core_after_disinhibition = max(abs(float(z_dis[i])) for i in c_set)

    return {
        "core_coords": sorted(c_set),
        "all_shielded_against_unbounded_external_u": all_shielded,
        "max_internal_unlock_d0": round(max_unlock_d0, 6),
        "tested_external_amplitude": float(test_external_amplitude),
        "max_realized_opposing_write": round(max_realized_opp, 6),
        "core_survived_extreme_external_amplitude": bool(loud_preserved_signs),
        "max_core_abs_after_internal_disinhibition": round(max_core_after_disinhibition, 6),
        "per_node": per_node,
    }
