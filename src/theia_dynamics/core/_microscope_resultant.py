"""theia_dynamics.core._microscope_resultant -- Space-Time Resultant Decision Locus Tracer, 4-View Decomposer & Zero-Shortcut Audits.

Implements `AtlasTheory.OrganismDynamics.OneLawPlinkoResultantAndPositiveCone` and
the coupled Plinko resultant specification (§1, §5, §6, §7.2):
  - `audit_nonnegative_and_basin_motifs` (`AZ2`): static `[0, 1)^N` non-negative motif & conservative
    Decision-Basin fork audit (`S_L + S_R == m * x`) + extreme-veto negative-overshoot / Renshaw-paralysis probe,
  - `audit_zero_tag_consequence_firewall` (`AZ1`): refuses direct consequence-to-peg teleportation buses
    and certifies `0.0` structural deformation under intermediate chart-chute cuts,
  - `decompose_four_causal_views`: projects `z(0..T)` into Discrete Signals, Kinetic Pulses, Collective Waves,
    and the Space-Time Resultant Decision Locus,
  - `trace_spacetime_resultant_locus` (`AZ5`): recursive backward kinetic + pivotal-peg pullback stitching
    disjoint pulses (`gamma_1 cap gamma_2 == empty`) across horizontal peg-holding bridges with full
    trajectory counterfactual verification of pivotal vs. bystander pegs,
  - `compute_single_step_preimage_intervals` & `trace_trajectory_input_constraints` (preimage-actionability): exact closed-form
    half-space & trajectory preimage tubes `[z_min, z_max] subset [0, 1)` separating tight conjunctive
    predicates and divisive veto ceilings from unconstrained `[0, 1)` invariances (`tightness == 0`),
  - `analyze_peg_tipping_points` (conviction-margin): exhaustive `[0, 1)` holding-peg "change-of-mind" regime sweeps,
    tipping thresholds `p*` (single action, hesitation dead-zone, or simultaneous multi-wire chord), and
    conviction margins `|p_obs - p*|`.
"""
from __future__ import annotations

from collections import deque
from typing import Any, Mapping, Sequence

import numpy as np

from ._microscope_leverage import _rollout_with_muted_edges
from .readout import recon_step_f32
from .schema import (
    F32,
    GL_F32,
    G_F32,
    NonMutationGuard,
    TheiaCircuit,
    TAU_F32,
    THEIA_SCHEMA_VERSION,
    coerce_circuit,
    decode_edge_meta,
    edge_factors,
    theia_check,
)


def detect_holding_peg_groups(
    csr_like: Any,
    *,
    min_holding_mult: int = 1,
) -> dict[str, Any]:
    """Identify coordinates carrying `Order-2/3` self-holding or mutual-dyad/triad holding recurrence.

    Pass `min_holding_mult=6` (`> m_crit = 64/11 ≈ 5.818`) on full cortical connectomes to separate
    true supercritical holding latches (`m >= 6`) from subcritical `Order-2/3` coincidence gates (`m <= 5`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    n, roff, eds = csr.n_coords, csr.row_off, csr.edges
    min_m = max(1, int(min_holding_mult))
    boundary = set(int(x) for x in csr.sens_idx.tolist()) | set(int(x) for x in csr.mot_idx.tolist())

    self_hold_mult: dict[int, int] = {}
    pair_hold_mult: dict[tuple[int, int], int] = {}
    for i in range(n):
        if i in boundary:
            continue
        for e in range(int(roff[i]), int(roff[i + 1])):
            sg, mult = decode_edge_meta(eds["meta"][e])
            if sg <= 0:
                continue
            facs = edge_factors(eds, e)
            if len(facs) >= 2:
                if all(jf == i for jf in facs):
                    self_hold_mult[i] = self_hold_mult.get(i, 0) + mult
                else:
                    for jf in set(facs):
                        if jf != i and jf not in boundary:
                            pair_hold_mult[(jf, i)] = pair_hold_mult.get((jf, i), 0) + mult

    peg_partner_group: dict[int, set[int]] = {
        i: {i} for i, tot_m in self_hold_mult.items() if tot_m >= min_m
    }
    for (a, b), m_ab in pair_hold_mult.items():
        if m_ab >= min_m and pair_hold_mult.get((b, a), 0) >= min_m:
            grp = peg_partner_group.get(a, {a}) | peg_partner_group.get(b, {b})
            for u in grp:
                peg_partner_group[u] = grp

    peg_coords = sorted(peg_partner_group.keys())
    return {
        "peg_coords": peg_coords,
        "self_hold_mult": self_hold_mult,
        "peg_groups": {i: sorted(grp) for i, grp in peg_partner_group.items()},
    }


def audit_nonnegative_and_basin_motifs(
    csr_like: Any,
    *,
    test_veto_level: float = 0.99,
    test_drive_level: float = 0.85,
) -> dict[str, Any]:
    """Static & adversarial verification of Theorem 1.3 (`[0, 1)^N` Non-Negative Invariance) and
    Corollary 1.4 (Conservative Decision-Basin Forks `S_L + S_R == m * x`, `AZ2`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    n, roff, eds = csr.n_coords, csr.row_off, csr.edges
    faults: list[dict[str, Any]] = []

    # Track `(src_x, peg_p, mult)` on `x * (1 - p)` chutes and `(src_x, peg_p, mult)` on `x * p` chutes
    deflect_on_edges: dict[tuple[int, int], list[tuple[int, int]]] = {}
    shunt_cancel_chutes: list[dict[str, Any]] = []

    for i in range(n):
        pos_terms: dict[tuple[int, ...], int] = {}
        neg_terms: dict[tuple[int, ...], int] = {}
        for e in range(int(roff[i]), int(roff[i + 1])):
            sg, mult = decode_edge_meta(eds["meta"][e])
            if sg == 0:
                continue
            key = tuple(sorted(edge_factors(eds, e)))
            if sg > 0:
                pos_terms[key] = pos_terms.get(key, 0) + mult
                if len(key) == 2 and key[0] != key[1]:
                    deflect_on_edges.setdefault((key[0], key[1]), []).append((i, mult))
                    deflect_on_edges.setdefault((key[1], key[0]), []).append((i, mult))
            else:
                neg_terms[key] = neg_terms.get(key, 0) + mult

        if not neg_terms:
            continue

        rem_pos = dict(pos_terms)
        for n_key, n_mult in sorted(neg_terms.items()):
            matched = False
            # Motif 3: Quadratic disruption square `(+m, (a, a)) + (-2*m, (a, b)) + (+m, (b, b))`
            if len(n_key) == 2 and n_key[0] != n_key[1] and (n_mult % 2 == 0):
                a, b = n_key
                half_m = n_mult // 2
                if rem_pos.get((a, a), 0) >= half_m and rem_pos.get((b, b), 0) >= half_m:
                    rem_pos[(a, a)] -= half_m
                    rem_pos[(b, b)] -= half_m
                    matched = True
            # Motif 2a: `Order-2` shunt-cancellation `(+m_p, (x,)) + (-m_n, (x, p))` with `m_p >= m_n`
            if not matched and len(n_key) == 2:
                a, b = n_key
                for x_cand, p_cand in ((a, b), (b, a)):
                    if rem_pos.get((x_cand,), 0) >= n_mult:
                        rem_pos[(x_cand,)] -= n_mult
                        shunt_cancel_chutes.append(
                            {"chute_coord": i, "stream_coord": x_cand, "peg_coord": p_cand, "mult": n_mult}
                        )
                        matched = True
                        break
            # Motif 2b: `Order-3` shunt-cancellation `(+m_p, (a, c)) + (-m_n, (a, c, b))` with `m_p >= m_n`
            if not matched and len(n_key) == 3:
                a, b, c = n_key
                for base_pair, _veto in (((a, b), c), ((a, c), b), ((b, c), a)):
                    if rem_pos.get(base_pair, 0) >= n_mult:
                        rem_pos[base_pair] -= n_mult
                        matched = True
                        break

            if not matched:
                faults.append(
                    {
                        "code": "NEGATIVE_CONE_ESCAPE_RISK",
                        "coord": i,
                        "neg_factors": list(n_key),
                        "neg_mult": n_mult,
                        "detail": "Negative numerator term lacks dominating non-negative cancellation or square partner",
                    }
                )

    # Match conservative Decision-Basin forks (`Chute L: m * x * (1 - p)` paired with `Chute R: m * x * p`)
    conservative_forks: list[dict[str, Any]] = []
    for item in shunt_cancel_chutes:
        x_c, p_c, m_c, l_c = item["stream_coord"], item["peg_coord"], item["mult"], item["chute_coord"]
        partners = [
            r_c for r_c, r_m in deflect_on_edges.get((x_c, p_c), ()) if r_c != l_c and r_m == m_c
        ]
        if partners:
            conservative_forks.append(
                {
                    "stream_coord": x_c,
                    "peg_coord": p_c,
                    "chute_default": l_c,
                    "chute_deflected": partners[0],
                    "mult": m_c,
                }
            )

    # Adversarial extreme-veto probe (`peg = test_veto_level, stream = 0.0` and `stream = test_drive_level`)
    z_adv_zero = np.zeros(n, dtype=np.float32)
    z_adv_load = np.zeros(n, dtype=np.float32)
    for item in shunt_cancel_chutes:
        z_adv_zero[item["peg_coord"]] = F32(test_veto_level)
        z_adv_load[item["peg_coord"]] = F32(test_veto_level)
        z_adv_load[item["stream_coord"]] = F32(test_drive_level)
    if not shunt_cancel_chutes and n > 0:
        z_adv_zero[:] = F32(test_veto_level)

    step_zero = recon_step_f32(csr, z_adv_zero, None)["z_recon"]
    step_load = recon_step_f32(csr, z_adv_load, None)["z_recon"]
    min_post_step = float(min(np.min(step_zero), np.min(step_load))) if n > 0 else 0.0
    if min_post_step < -1e-9:
        neg_coords = sorted(
            set(np.flatnonzero(step_zero < F32(-1e-9)).astype(int).tolist())
            | set(np.flatnonzero(step_load < F32(-1e-9)).astype(int).tolist())
        )
        faults.append(
            {
                "code": "ADVERSARIAL_VETO_NEGATIVE_OVERSHOOT",
                "coords": neg_coords,
                "min_z": min_post_step,
                "detail": "Extreme inhibition pushed post-step state negative (triggers Renshaw |-y| peer paralysis)",
            }
        )

    max_fork_conservation_err = 0.0
    for fk in conservative_forks:
        for p_val in (0.0, 0.35, 0.80, float(test_veto_level)):
            s_l = fk["mult"] * float(test_drive_level) * (1.0 - p_val)
            s_r = fk["mult"] * float(test_drive_level) * p_val
            err = abs((s_l + s_r) - (fk["mult"] * float(test_drive_level)))
            if err > max_fork_conservation_err:
                max_fork_conservation_err = err

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "holds": len(faults) == 0,
        "n_faults": len(faults),
        "faults": faults,
        "n_shunt_cancel_motifs": len(shunt_cancel_chutes),
        "n_conservative_basin_forks": len(conservative_forks),
        "conservative_forks": conservative_forks,
        "min_adversarial_post_step_z": round(min_post_step, 8),
        "max_fork_force_conservation_error": max_fork_conservation_err,
    }


def audit_zero_tag_consequence_firewall(
    csr_like: Any,
    consequence_coords: Sequence[int],
    structural_peg_coords: Sequence[int],
    *,
    intermediate_cut_coords: Sequence[int] | None = None,
    u_sequence: Sequence[np.ndarray | Sequence[float] | None] | None = None,
) -> dict[str, Any]:
    """Verify Gate `AZ1` (Zero-Tag / Zero-Teleportation Consequence Firewall):
      1. Every consequence entry coordinate must be a sensory boundary pin (`in csr.sens_idx`),
      2. Zero direct hyperedges from `consequence_coords` may target `structural_peg_coords` (banning
         global reward/modulator broadcast buses teleporting straight to deep pegs),
      3. When `intermediate_cut_coords` and `u_sequence` are provided, muting all edges exiting
         `intermediate_cut_coords` must drop structural peg deformation from `z(0) = 0` to `0.0`.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    roff, eds = csr.row_off, csr.edges
    sens_set = {int(x) for x in csr.sens_idx.tolist()}
    conseq_set = {int(x) for x in consequence_coords}
    peg_set = {int(x) for x in structural_peg_coords}
    faults: list[dict[str, Any]] = []

    non_sensory_conseq = sorted(c for c in conseq_set if c not in sens_set)
    if non_sensory_conseq:
        faults.append(
            {
                "code": "NON_SENSORY_CONSEQUENCE_PORT",
                "coords": non_sensory_conseq,
                "detail": "Consequence signals must enter exclusively through sensory boundary pins",
            }
        )

    teleport_edges: list[dict[str, Any]] = []
    for p_i in sorted(peg_set):
        theia_check(0 <= p_i < csr.n_coords, "PEG-OOB", f"Peg coord {p_i} out of bounds")
        for e in range(int(roff[p_i]), int(roff[p_i + 1])):
            facs = edge_factors(eds, e)
            hit = sorted(set(facs) & conseq_set)
            if hit:
                sg, mult = decode_edge_meta(eds["meta"][e])
                teleport_edges.append({"peg_coord": p_i, "edge_idx": e, "consequence_factors": hit, "sign": sg, "mult": mult})

    if teleport_edges:
        faults.append(
            {
                "code": "ILLEGAL_CONSEQUENCE_TELEPORTATION",
                "edges": teleport_edges,
                "detail": "Consequence port wires directly to structural peg (smuggled global modulator/tag bus)",
            }
        )

    cut_verified: bool | None = None
    intact_max_peg = 0.0
    cut_max_peg = 0.0
    if intermediate_cut_coords is not None and u_sequence is not None and len(u_sequence) > 0:
        cut_set = {int(x) for x in intermediate_cut_coords}
        cut_edges: list[int] = []
        for i in range(csr.n_coords):
            for e in range(int(roff[i]), int(roff[i + 1])):
                if any(jf in cut_set for jf in edge_factors(eds, e)):
                    cut_edges.append(e)
        z0 = np.zeros(csr.n_coords, dtype=np.float32)
        _, z_intact = _rollout_with_muted_edges(csr, z0, u_sequence, ())
        _, z_cut = _rollout_with_muted_edges(csr, z0, u_sequence, cut_edges)
        if peg_set:
            p_arr = np.asarray(sorted(peg_set), dtype=np.int32)
            intact_max_peg = float(np.max(np.abs(z_intact[p_arr])))
            cut_max_peg = float(np.max(np.abs(z_cut[p_arr])))
        cut_verified = cut_max_peg == 0.0
        if not cut_verified:
            faults.append(
                {
                    "code": "CONSEQUENCE_BYPASS_SURVIVED_CHART_CUT",
                    "cut_max_peg": cut_max_peg,
                    "detail": "Structural peg deformed despite severing intermediate chart corridors",
                }
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "holds": len(faults) == 0,
        "n_faults": len(faults),
        "faults": faults,
        "n_teleport_edges": len(teleport_edges),
        "cut_verified": cut_verified,
        "intact_max_structural_peg": round(intact_max_peg, 6),
        "cut_max_structural_peg": round(cut_max_peg, 6),
    }


def _recon_single_coord_muted_f32(
    csr: TheiaCircuit,
    z_prev: np.ndarray,
    u_step: np.ndarray | Sequence[float] | None,
    coord_i: int,
    muted_coords: set[int],
) -> float:
    """`0.0`-ULP single-coordinate IEEE-754 `float32` counterfactual step (`O(deg_in)` instead of `O(N)`!)."""
    roff, eds = csr.row_off, csr.edges
    s_acc = F32(0.0)
    d_acc = F32(0.0)
    for ep in range(int(roff[coord_i]), int(roff[coord_i + 1])):
        j0 = int(eds["j0"][ep])
        if j0 in muted_coords:
            continue
        p = F32(z_prev[j0])
        j1 = int(eds["j1"][ep])
        if j1 >= 0:
            if j1 in muted_coords:
                continue
            p = F32(np.multiply(p, F32(z_prev[j1]), dtype=np.float32))
            j2 = int(eds["j2"][ep])
            if j2 >= 0:
                if j2 in muted_coords:
                    continue
                p = F32(np.multiply(p, F32(z_prev[j2]), dtype=np.float32))
        if p == F32(0.0):
            continue
        meta = int(eds["meta"][ep])
        sg = (meta & 0xF) - 1
        mult_f = F32(meta >> 4)
        mp = F32(np.multiply(mult_f, p, dtype=np.float32))
        if sg > 0:
            s_acc = F32(np.add(s_acc, mp, dtype=np.float32))
        elif sg < 0:
            s_acc = F32(np.subtract(s_acc, mp, dtype=np.float32))
        am = F32(np.multiply(mult_f, np.abs(p), dtype=np.float32))
        d_acc = F32(np.add(d_acc, am, dtype=np.float32))

    ui = F32(0.0)
    if u_step is not None and csr.sens_idx.size > 0:
        us = np.asarray(u_step, dtype=np.float32)
        if us.size == csr.n_coords:
            ui = F32(us[coord_i])
        else:
            hits = np.flatnonzero(csr.sens_idx == coord_i)
            if hits.size > 0:
                ui = F32(us[int(hits[0])])
    if ui == F32(0.0) and d_acc == F32(0.0):
        return 0.0
    num = F32(np.add(ui, np.multiply(G_F32, s_acc, dtype=np.float32), dtype=np.float32))
    den = F32(
        np.add(
            np.add(GL_F32, np.abs(ui), dtype=np.float32),
            np.multiply(G_F32, d_acc, dtype=np.float32),
            dtype=np.float32,
        )
    )
    y = F32(np.divide(num, den, dtype=np.float32))
    if y > TAU_F32:
        return float(np.subtract(y, TAU_F32, dtype=np.float32))
    if y < -TAU_F32:
        return float(np.add(y, TAU_F32, dtype=np.float32))
    return 0.0


def trace_spacetime_resultant_locus(
    csr_like: Any,
    z_history: Sequence[np.ndarray],
    u_history: Sequence[np.ndarray | Sequence[float] | None] | None,
    target_coord: int,
    *,
    decision_step: int | None = None,
    chart_map: Mapping[int, str] | None = None,
    peg_coords: Sequence[int] | None = None,
    actuation_floor: float = 0.05,
    pivotal_drop_ratio: float = 0.50,
    min_kinetic_flux_share: float = 0.05,
    verify_counterfactuals: bool = True,
    max_pivotal_rollouts: int | None = None,
    max_bystander_rollouts: int | None = None,
) -> dict[str, Any]:
    """Reconstruct the Space-Time Resultant Decision Locus `L*(target_coord, T)` (`Theorem 6.1`, `AZ5`)
    by recursive backward kinetic + pivotal-peg pullback across disjoint pulses (`gamma_1 cap gamma_2 == empty`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(z_history) >= 2, "RESULTANT-HIST", "z_history must contain at least 2 frames [z_0, ..., z_T]")
    t_dec = (len(z_history) - 1) if decision_step is None else int(decision_step)
    theia_check(1 <= t_dec < len(z_history), "RESULTANT-STEP", f"decision_step={t_dec} outside 1..{len(z_history) - 1}")
    tgt_root = int(target_coord)
    theia_check(0 <= tgt_root < csr.n_coords, "RESULTANT-TARGET", f"target_coord={tgt_root} out of range")

    u_seq = [None] * (len(z_history) - 1) if u_history is None else list(u_history)
    peg_info = detect_holding_peg_groups(csr)
    peg_set = set(peg_info["peg_coords"]) if peg_coords is None else {int(p) for p in peg_coords}
    peg_groups: dict[int, set[int]] = {
        p: set(peg_info["peg_groups"].get(p, [p])) for p in peg_set
    }
    roff, eds = csr.row_off, csr.edges

    with NonMutationGuard(*[arr for arr in z_history if isinstance(arr, np.ndarray)]):
        z_arrs = [np.asarray(z, dtype=np.float32) for z in z_history[: t_dec + 1]]
        step_forces = [recon_step_f32(csr, z_arrs[t], u_seq[t] if t < len(u_seq) else None) for t in range(t_dec)]

        visited_st: set[tuple[int, int]] = {(tgt_root, t_dec)}
        queue: deque[tuple[int, int, int]] = deque([(tgt_root, t_dec, 0)])  # (coord, step, peg_hop_depth)
        node_peg_depth: dict[tuple[int, int], int] = {(tgt_root, t_dec): 0}

        kinetic_links: list[dict[str, Any]] = []
        pivotal_peg_bridges: list[dict[str, Any]] = []
        recorded_bridges: set[tuple[int, int, int]] = set()  # (peg, t_act, t_hit)
        pivotal_peg_set: set[int] = set()

        def _trace_pivotal_peg(p_cand: int, deflected_i: int, t_hit: int, drop_frac: float, next_depth: int) -> None:
            pivotal_peg_set.add(p_cand)
            t_act = t_hit
            p_peak = float(z_arrs[t_hit][p_cand])
            while t_act > 0 and float(z_arrs[t_act - 1][p_cand]) >= max(actuation_floor, 0.35 * p_peak):
                t_act -= 1
            for ts_hold in range(t_act, t_hit + 1):
                visited_st.add((p_cand, ts_hold))

            b_key = (p_cand, t_act, t_hit)
            if b_key in recorded_bridges:
                return
            recorded_bridges.add(b_key)
            actuators: list[int] = []
            upstream_pegs: list[tuple[int, int]] = []
            if t_act > 0:
                f_act = step_forces[t_act - 1]
                p_grp = peg_groups.get(p_cand, {p_cand})
                for g_mem in sorted(p_grp):
                    z_act_val = float(z_arrs[t_act][g_mem])
                    for ep in range(int(roff[g_mem]), int(roff[g_mem + 1])):
                        if float(f_act["edge_num_flux"][ep]) > 0.0:
                            efacs = edge_factors(eds, ep)
                            if not all(jf in p_grp for jf in efacs):
                                for jf in efacs:
                                    if jf in p_grp:
                                        continue
                                    actuators.append(jf)
                                    if jf in peg_set and float(z_arrs[t_act - 1][jf]) > actuation_floor:
                                        u_a = u_seq[t_act - 1] if (t_act - 1) < len(u_seq) else None
                                        z_cf_g = _recon_single_coord_muted_f32(
                                            csr, z_arrs[t_act - 1], u_a, g_mem, peg_groups.get(jf, {jf})
                                        )
                                        df_up = (z_act_val - z_cf_g) / max(abs(z_act_val), 1e-12)
                                        if df_up >= pivotal_drop_ratio:
                                            upstream_pegs.append((jf, g_mem))
                                            continue
                                    st_node = (jf, t_act - 1)
                                    if st_node not in visited_st or next_depth > node_peg_depth.get(st_node, -1):
                                        visited_st.add(st_node)
                                        node_peg_depth[st_node] = max(next_depth, node_peg_depth.get(st_node, 0))
                                        queue.append((jf, t_act - 1, next_depth))
            src_chart = chart_map.get(actuators[0], "unknown") if (chart_map and actuators) else (
                chart_map.get(p_cand, "unknown") if chart_map else "unlabeled"
            )
            dst_chart = chart_map.get(deflected_i, "unknown") if chart_map else "unlabeled"
            pivotal_peg_bridges.append(
                {
                    "peg_coord": p_cand,
                    "deflected_coord": deflected_i,
                    "t_actuated": t_act,
                    "t_deflected": t_hit,
                    "hold_duration_ticks": t_hit - t_act,
                    "single_step_drop_fraction": round(drop_frac, 6),
                    "actuator_coords": sorted(set(actuators)),
                    "source_chart": src_chart,
                    "target_chart": dst_chart,
                }
            )
            for up_peg, defl_g in upstream_pegs:
                _trace_pivotal_peg(up_peg, defl_g, t_act - 1, 1.0, next_depth + 1)

        while queue:
            cur_i, t_cur, cur_depth = queue.popleft()
            if t_cur <= 0:
                continue
            t_prv = t_cur - 1
            f_prv = step_forces[t_prv]
            z_cur_val = float(z_arrs[t_cur][cur_i])
            if abs(z_cur_val) <= 1e-12:
                continue

            e_lo, e_hi = int(roff[cur_i]), int(roff[cur_i + 1])
            pos_edges: list[tuple[int, float, list[int]]] = []
            tot_pos = 0.0
            for e in range(e_lo, e_hi):
                fl = float(f_prv["edge_num_flux"][e])
                if fl > 0.0:
                    facs = edge_factors(eds, e)
                    pos_edges.append((e, fl, facs))
                    tot_pos += fl

            for e, fl, facs in pos_edges:
                if tot_pos > 0.0 and (fl / tot_pos) < min_kinetic_flux_share:
                    continue
                peg_facs = [jf for jf in facs if jf in peg_set and jf not in peg_groups.get(cur_i, set())]
                kin_facs = [jf for jf in facs if jf not in peg_facs]

                # Test candidate peg factors for single-step counterfactual pivotality at `(cur_i, t_cur)`
                for p_cand in sorted(set(peg_facs)):
                    if float(z_arrs[t_prv][p_cand]) <= actuation_floor:
                        continue
                    u_prv = u_seq[t_prv] if t_prv < len(u_seq) else None
                    z_cf_step = _recon_single_coord_muted_f32(
                        csr, z_arrs[t_prv], u_prv, cur_i, peg_groups.get(p_cand, {p_cand})
                    )
                    drop_frac = (z_cur_val - z_cf_step) / max(abs(z_cur_val), 1e-12)
                    if drop_frac >= pivotal_drop_ratio:
                        _trace_pivotal_peg(p_cand, cur_i, t_prv, drop_frac, cur_depth + 1)

                # Enqueue kinetic parents `(k_i, t_prv)` along the current chart chute
                for k_i in sorted(set(kin_facs)):
                    if k_i == cur_i and cur_i in peg_set:
                        continue
                    kinetic_links.append(
                        {
                            "t_from": t_prv,
                            "t_to": t_cur,
                            "src": k_i,
                            "dst": cur_i,
                            "edge_idx": e,
                            "flux": round(fl, 6),
                        }
                    )
                    st_k = (k_i, t_prv)
                    if st_k not in visited_st or cur_depth > node_peg_depth.get(st_k, -1):
                        visited_st.add(st_k)
                        node_peg_depth[st_k] = max(cur_depth, node_peg_depth.get(st_k, 0))
                        queue.append((k_i, t_prv, cur_depth))

        # Partition kinetic-only subgraph into connected pulse components `gamma_1, ..., gamma_r`
        kin_nodes: set[tuple[int, int]] = {( tgt_root, t_dec )} if tgt_root not in peg_set else set()
        kin_undir: dict[tuple[int, int], set[tuple[int, int]]] = {}
        for lnk in kinetic_links:
            u_n = (int(lnk["src"]), int(lnk["t_from"]))
            v_n = (int(lnk["dst"]), int(lnk["t_to"]))
            kin_nodes.update((u_n, v_n))
            kin_undir.setdefault(u_n, set()).add(v_n)
            kin_undir.setdefault(v_n, set()).add(u_n)
        # Also include standalone kinetic actuator roots that entered via sensory drive
        for (c_i, ts_i) in visited_st:
            if c_i not in peg_set:
                kin_nodes.add((c_i, ts_i))

        seen_kn: set[tuple[int, int]] = set()
        pulse_segments: list[dict[str, Any]] = []
        for kn in sorted(kin_nodes, key=lambda pair: (pair[1], pair[0])):
            if kn in seen_kn:
                continue
            comp: list[tuple[int, int]] = []
            dq = deque([kn])
            seen_kn.add(kn)
            while dq:
                cur = dq.popleft()
                comp.append(cur)
                for nb in kin_undir.get(cur, ()):
                    if nb not in seen_kn:
                        seen_kn.add(nb)
                        dq.append(nb)
            coords_c = sorted({c for c, _ in comp})
            times_c = [t for _, t in comp]
            charts_c = sorted({chart_map[c] for c in coords_c if chart_map and c in chart_map})
            pulse_segments.append(
                {
                    "pulse_index": len(pulse_segments),
                    "t_start": min(times_c),
                    "t_end": max(times_c),
                    "coords": coords_c,
                    "charts": charts_c,
                    "n_spacetime_points": len(comp),
                }
            )

        coord_sets = [set(seg["coords"]) for seg in pulse_segments]
        pairwise_coord_disjoint = len(coord_sets) >= 2 and all(
            len(coord_sets[a] & coord_sets[b]) == 0
            for a in range(len(coord_sets))
            for b in range(a + 1, len(coord_sets))
        )

        # Full-rollout `0..t_dec` counterfactual verification (`AZ5`): pivotal vs. active bystander pegs
        pivotal_cf_results: list[dict[str, Any]] = []
        bystander_cf_results: list[dict[str, Any]] = []
        orig_decision_val = float(z_arrs[t_dec][tgt_root])
        if verify_counterfactuals:
            u_prefix = [u_seq[t] if t < len(u_seq) else None for t in range(t_dec)]
            piv_list = sorted(pivotal_peg_set)
            if max_pivotal_rollouts is not None and len(piv_list) > int(max_pivotal_rollouts):
                max_drop_by_peg: dict[int, float] = {}
                for br in pivotal_peg_bridges:
                    pc = int(br["peg_coord"])
                    max_drop_by_peg[pc] = max(max_drop_by_peg.get(pc, 0.0), float(br["single_step_drop_fraction"]))
                piv_list.sort(key=lambda pc: max_drop_by_peg.get(pc, 0.0), reverse=True)
                piv_list = piv_list[: max(0, int(max_pivotal_rollouts))]
            for p_piv in piv_list:
                p_grp = peg_groups.get(p_piv, {p_piv})
                act_edges = [
                    ep
                    for g_mem in sorted(p_grp)
                    for ep in range(int(roff[g_mem]), int(roff[g_mem + 1]))
                    if not all(jf in p_grp for jf in edge_factors(eds, ep))
                ]
                _, z_cf = _rollout_with_muted_edges(csr, z_arrs[0], u_prefix, act_edges)
                cf_val = float(z_cf[tgt_root])
                pivotal_cf_results.append(
                    {
                        "peg_coord": p_piv,
                        "muted_actuation_edges": act_edges,
                        "intact_target": round(orig_decision_val, 6),
                        "counterfactual_target": round(cf_val, 6),
                        "drop": round(orig_decision_val - cf_val, 6),
                        "causally_necessary": (orig_decision_val - cf_val) >= pivotal_drop_ratio * max(abs(orig_decision_val), 1e-12),
                    }
                )

            # Active bystander pegs: pegs that exceeded `actuation_floor` during `0..t_dec` outside `pivotal_peg_set`
            active_bystanders = [
                p_b
                for p_b in sorted(peg_set - pivotal_peg_set)
                if any(float(z_arrs[t][p_b]) > actuation_floor for t in range(t_dec + 1))
            ]
            if max_bystander_rollouts is not None and len(active_bystanders) > int(max_bystander_rollouts):
                active_bystanders.sort(
                    key=lambda p_b: max(float(z_arrs[t][p_b]) for t in range(t_dec + 1)),
                    reverse=True,
                )
                active_bystanders = active_bystanders[: max(0, int(max_bystander_rollouts))]
            for p_bys in active_bystanders:
                p_grp = peg_groups.get(p_bys, {p_bys})
                act_edges = [
                    ep
                    for g_mem in sorted(p_grp)
                    for ep in range(int(roff[g_mem]), int(roff[g_mem + 1]))
                    if not all(jf in p_grp for jf in edge_factors(eds, ep))
                ]
                _, z_cf = _rollout_with_muted_edges(csr, z_arrs[0], u_prefix, act_edges)
                cf_val = float(z_cf[tgt_root])
                bystander_cf_results.append(
                    {
                        "peg_coord": p_bys,
                        "intact_target": round(orig_decision_val, 6),
                        "counterfactual_target": round(cf_val, 6),
                        "abs_delta": round(abs(orig_decision_val - cf_val), 8),
                        "decision_invariant": abs(orig_decision_val - cf_val) <= 1e-5,
                    }
                )

        charts_traversed = (
            sorted({chart_map[c] for (c, _) in visited_st if chart_map and c in chart_map})
            if chart_map
            else []
        )
        max_peg_hops = max(node_peg_depth.values(), default=0)

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "target_coord": tgt_root,
        "decision_step": t_dec,
        "decision_value": round(orig_decision_val, 6),
        "n_locus_spacetime_nodes": len(visited_st),
        "locus_coords": sorted({c for c, _ in visited_st}),
        "charts_traversed": charts_traversed,
        "internal_peg_hop_depth": max_peg_hops,
        "n_kinetic_pulse_segments": len(pulse_segments),
        "disjoint_pulse_stitching": bool(pairwise_coord_disjoint and len(pivotal_peg_bridges) >= 1),
        "kinetic_pulse_segments": pulse_segments,
        "pivotal_peg_bridges": pivotal_peg_bridges,
        "kinetic_links": kinetic_links,
        "counterfactual_pivotal_pegs": pivotal_cf_results,
        "counterfactual_bystander_pegs": bystander_cf_results,
        "all_pivotal_pegs_verified": all(r["causally_necessary"] for r in pivotal_cf_results),
        "all_bystander_pegs_invariant": all(r["decision_invariant"] for r in bystander_cf_results),
    }


def decompose_four_causal_views(
    csr_like: Any,
    z_history: Sequence[np.ndarray],
    u_history: Sequence[np.ndarray | Sequence[float] | None] | None = None,
    *,
    target_coord: int | None = None,
    decision_step: int | None = None,
    chart_map: Mapping[int, str] | None = None,
    wave_delta_floor: float = 0.05,
    verify_counterfactuals: bool = True,
    max_pivotal_rollouts: int | None = None,
    max_bystander_rollouts: int | None = None,
) -> dict[str, Any]:
    """Simultaneously project a Cost-and-Strain trajectory `z(0..T)` into its Four Exact Causal Views:
      1. Discrete Signals (`0`-ULP step parity, force-balance, non-negative `[0, 1)^N` bounds),
      2. Kinetic Pulses (per-chart ball drops),
      3. Collective Waves (propagating disequilibrium & `12x`-window divisive shunt fronts),
      4. The Space-Time Resultant Decision Locus `L*(y_v, T)`.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(z_history) >= 2, "VIEWS-HIST", "z_history must contain at least 2 frames")
    u_seq = [None] * (len(z_history) - 1) if u_history is None else list(u_history)

    with NonMutationGuard(*[arr for arr in z_history if isinstance(arr, np.ndarray)]):
        z_arrs = [np.asarray(z, dtype=np.float32) for z in z_history]
        max_ulp = 0
        max_fan_res = 0.0
        min_z = float(min(float(np.min(z)) for z in z_arrs)) if csr.n_coords > 0 else 0.0
        max_z = float(max(float(np.max(z)) for z in z_arrs)) if csr.n_coords > 0 else 0.0

        wave_frames: list[dict[str, Any]] = []
        pruning_window_lo = 1.0 / 22.0
        pruning_window_hi = 6.0 / 11.0

        for t in range(len(z_arrs) - 1):
            u_t = u_seq[t] if t < len(u_seq) else None
            st = recon_step_f32(csr, z_arrs[t], u_t, z_observed=z_arrs[t + 1])
            max_ulp = max(max_ulp, int(st.get("max_ulp_diff", 0)))
            max_fan_res = max(max_fan_res, float(st["max_force_balance_residual"]))

            dz = np.abs(z_arrs[t + 1].astype(np.float64) - z_arrs[t].astype(np.float64))
            front_coords = np.flatnonzero(dz > float(wave_delta_floor)).astype(int).tolist()
            shunt_vec = st["pure_shunt_flux"].astype(np.float64)
            in_12x_window = np.flatnonzero(
                (shunt_vec > pruning_window_lo) & (shunt_vec < pruning_window_hi)
            ).astype(int).tolist()
            if front_coords or in_12x_window:
                wave_frames.append(
                    {
                        "step": t + 1,
                        "front_size": len(front_coords),
                        "front_coords": front_coords,
                        "n_in_12x_pruning_window": len(in_12x_window),
                    }
                )

        tgt = (
            int(target_coord)
            if target_coord is not None
            else (int(csr.mot_idx[0]) if csr.mot_idx.size > 0 else (csr.n_coords - 1))
        )
        resultant = trace_spacetime_resultant_locus(
            csr,
            z_arrs,
            u_seq,
            tgt,
            decision_step=decision_step,
            chart_map=chart_map,
            verify_counterfactuals=verify_counterfactuals,
            max_bystander_rollouts=max_bystander_rollouts,
        )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "discrete_signals_view": {
            "n_steps": len(z_arrs) - 1,
            "max_ulp_diff": max_ulp,
            "max_force_balance_residual": max_fan_res,
            "min_z": round(min_z, 8),
            "max_z": round(max_z, 8),
            "nonnegative_invariant_holds": min_z >= -1e-9 and max_z < 1.0,
        },
        "kinetic_pulses_view": {
            "n_pulse_segments_in_resultant": resultant["n_kinetic_pulse_segments"],
            "segments": resultant["kinetic_pulse_segments"],
        },
        "collective_waves_view": {
            "n_active_wave_steps": len(wave_frames),
            "pruning_window_rational": [round(1.0 / 22.0, 6), round(6.0 / 11.0, 6)],
            "wave_frames": wave_frames,
        },
        "resultant_locus_view": resultant,
    }


def _extract_u_coord_f32(
    csr: TheiaCircuit,
    u_step: np.ndarray | Sequence[float] | None,
    coord_i: int,
) -> np.float32:
    if u_step is None or csr.sens_idx.size == 0:
        return F32(0.0)
    us = np.asarray(u_step, dtype=np.float32)
    if us.size == csr.n_coords:
        return F32(us[coord_i])
    hits = np.flatnonzero(csr.sens_idx == coord_i)
    if hits.size > 0:
        return F32(us[int(hits[0])])
    return F32(0.0)


def _eval_single_coord_var_f32(
    csr: TheiaCircuit,
    z_prev: np.ndarray,
    u_step: np.ndarray | Sequence[float] | None,
    coord_i: int,
    var_coord: int,
    var_values: np.ndarray,
) -> np.ndarray:
    """Evaluate `coord_i`'s next-step IEEE-754 `float32` value across `var_values` (`[M]`) placed at
    `z_prev[var_coord]` in exact CSR slot summation order (`0.0`-ULP parity with `recon_step_f32`).
    """
    roff, eds = csr.row_off, csr.edges
    vals = np.asarray(var_values, dtype=np.float32)
    m_len = int(vals.size)
    s_acc = np.zeros(m_len, dtype=np.float32)
    d_acc = np.zeros(m_len, dtype=np.float32)

    for ep in range(int(roff[coord_i]), int(roff[coord_i + 1])):
        j0 = int(eds["j0"][ep])
        p = vals.copy() if j0 == var_coord else np.full(m_len, F32(z_prev[j0]), dtype=np.float32)
        j1 = int(eds["j1"][ep])
        if j1 >= 0:
            f1 = vals if j1 == var_coord else F32(z_prev[j1])
            p = np.multiply(p, f1, dtype=np.float32)
            j2 = int(eds["j2"][ep])
            if j2 >= 0:
                f2 = vals if j2 == var_coord else F32(z_prev[j2])
                p = np.multiply(p, f2, dtype=np.float32)
        nz = p != F32(0.0)
        if not np.any(nz):
            continue
        meta = int(eds["meta"][ep])
        sg = (meta & 0xF) - 1
        mult_f = F32(meta >> 4)
        mp = np.multiply(mult_f, p[nz], dtype=np.float32)
        if sg > 0:
            s_acc[nz] = np.add(s_acc[nz], mp, dtype=np.float32)
        elif sg < 0:
            s_acc[nz] = np.subtract(s_acc[nz], mp, dtype=np.float32)
        am = np.multiply(mult_f, np.abs(p[nz]), dtype=np.float32)
        d_acc[nz] = np.add(d_acc[nz], am, dtype=np.float32)

    ui = _extract_u_coord_f32(csr, u_step, coord_i)
    out = np.zeros(m_len, dtype=np.float32)
    act = (ui != F32(0.0)) | (d_acc != F32(0.0))
    if not np.any(act):
        return out
    num = np.add(ui, np.multiply(G_F32, s_acc[act], dtype=np.float32), dtype=np.float32)
    den = np.add(
        np.add(GL_F32, np.abs(ui), dtype=np.float32),
        np.multiply(G_F32, d_acc[act], dtype=np.float32),
        dtype=np.float32,
    )
    y = np.divide(num, den, dtype=np.float32)
    out[act] = np.where(
        y > TAU_F32,
        np.subtract(y, TAU_F32, dtype=np.float32),
        np.where(y < F32(-TAU_F32), np.add(y, TAU_F32, dtype=np.float32), F32(0.0)),
    ).astype(np.float32)
    return out


def _classify_unit_intervals(
    subintervals: list[list[float]],
    observed_val: float,
) -> dict[str, Any]:
    if not subintervals:
        return {
            "admissible_subintervals": [],
            "hull_interval": None,
            "admissible_width": 0.0,
            "constraint_tightness": 1.0,
            "constraint_role": "infeasible",
            "margin_to_boundary": 0.0,
        }
    width = float(min(1.0, max(0.0, sum(max(0.0, hi - lo) for lo, hi in subintervals))))
    tightness = float(min(1.0, max(0.0, 1.0 - width)))
    lo0, hi_last = float(subintervals[0][0]), float(subintervals[-1][1])
    if width >= 0.995:
        role = "invariant_unconstrained"
    elif len(subintervals) == 1 and lo0 > 0.005 and hi_last >= 0.995:
        role = "lower_bounded_driver"
    elif len(subintervals) == 1 and lo0 <= 0.005 and hi_last < 0.995:
        role = "upper_bounded_veto"
    else:
        role = "band_pass_window"

    internal_bounds: list[float] = []
    for lo, hi in subintervals:
        if lo > 0.001:
            internal_bounds.append(float(lo))
        if hi < 0.999:
            internal_bounds.append(float(hi))
    margin = (
        round(min(abs(float(observed_val) - b) for b in internal_bounds), 6)
        if internal_bounds
        else 1.0
    )
    return {
        "admissible_subintervals": [[round(lo, 6), round(hi, 6)] for lo, hi in subintervals],
        "hull_interval": [round(lo0, 6), round(hi_last, 6)],
        "admissible_width": round(width, 6),
        "constraint_tightness": round(tightness, 6),
        "constraint_role": role,
        "margin_to_boundary": margin,
    }


def _extract_passing_subintervals_1d(
    grid: np.ndarray,
    passes: np.ndarray,
    refine_eval_fn: Any,
    refine_iters: int,
) -> list[list[float]]:
    """Build refined `[lo, hi]` intervals in `[0, 1]` from boolean samples `passes` over `grid`."""
    m_len = int(grid.size)
    trans_idx = [k for k in range(m_len - 1) if bool(passes[k]) != bool(passes[k + 1])]
    refined_roots: dict[int, float] = {}
    if trans_idx:
        lo_arr = np.asarray([float(grid[k]) for k in trans_idx], dtype=np.float32)
        hi_arr = np.asarray([float(grid[k + 1]) for k in trans_idx], dtype=np.float32)
        lo_pass = np.asarray([bool(passes[k]) for k in trans_idx], dtype=bool)
        for _ in range(max(1, int(refine_iters))):
            mid = np.multiply(F32(0.5), np.add(lo_arr, hi_arr, dtype=np.float32), dtype=np.float32)
            mid_pass = np.asarray(refine_eval_fn(mid), dtype=bool)
            same = mid_pass == lo_pass
            lo_arr = np.where(same, mid, lo_arr)
            hi_arr = np.where(same, hi_arr, mid)
        roots = np.multiply(F32(0.5), np.add(lo_arr, hi_arr, dtype=np.float32), dtype=np.float32)
        for idx_t, k_grid in enumerate(trans_idx):
            refined_roots[k_grid] = float(roots[idx_t])

    subintervals: list[list[float]] = []
    cur_lo: float | None = 0.0 if bool(passes[0]) else None
    for k in range(m_len - 1):
        p_k = bool(passes[k])
        p_next = bool(passes[k + 1])
        if p_k == p_next:
            continue
        r_val = refined_roots[k]
        if p_k and not p_next:
            if cur_lo is not None:
                subintervals.append([cur_lo, r_val])
                cur_lo = None
        else:
            cur_lo = r_val
    if cur_lo is not None:
        subintervals.append([cur_lo, 1.0])
    return subintervals


def compute_single_step_preimage_intervals(
    csr_like: Any,
    z_prev: np.ndarray,
    target_coord: int,
    *,
    threshold: float = 0.20,
    u_step: np.ndarray | Sequence[float] | None = None,
    candidate_factors: Sequence[int] | None = None,
    grid_points: int = 129,
    refine_iters: int = 18,
) -> dict[str, Any]:
    """Compute exact single-step ceteris-paribus input preimage intervals `[z_min, z_max] subset [0, 1)`
    for incoming factors of `target_coord` (preimage-actionabilitya` `plinko_stepThreshold_preimageHalfspace_iff` and
    preimage-actionabilityb` `plinko_inputPreimage_conjunctiveTight_vs_invarianceTube`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    coord_i = int(target_coord)
    theia_check(0 <= coord_i < csr.n_coords, "PREIMAGE-TARGET", f"target_coord={coord_i} out of bounds")
    thr = float(threshold)
    theia_check(0.0 < thr < 1.0, "PREIMAGE-THR", f"threshold={thr} must lie in (0, 1)")
    n_grid = max(9, int(grid_points))

    roff, eds = csr.row_off, csr.edges
    with NonMutationGuard(z_prev):
        z_arr = np.asarray(z_prev, dtype=np.float32)
        theia_check(z_arr.shape == (csr.n_coords,), "PREIMAGE-Z-SHAPE", f"z_prev shape {z_arr.shape} != ({csr.n_coords},)")
        y_obs = float(
            _eval_single_coord_var_f32(
                csr, z_arr, u_step, coord_i, coord_i, np.asarray([z_arr[coord_i]], dtype=np.float32)
            )[0]
        )

        if candidate_factors is None:
            fac_list = sorted(
                {
                    jf
                    for ep in range(int(roff[coord_i]), int(roff[coord_i + 1]))
                    for jf in edge_factors(eds, ep)
                }
            )
        else:
            fac_list = [int(c) for c in candidate_factors]
            for jf in fac_list:
                theia_check(0 <= jf < csr.n_coords, "PREIMAGE-FACTOR-OOB", f"factor {jf} out of bounds")

        base_grid = np.linspace(0.0, 0.999999, n_grid, dtype=np.float32)
        ui_val = float(_extract_u_coord_f32(csr, u_step, coord_i))
        rho = thr + float(TAU_F32)
        g64, gl64 = float(G_F32), float(GL_F32)
        thr_f32 = F32(thr)

        factor_profiles: list[dict[str, Any]] = []
        for j_var in fac_list:
            z_obs_j = float(z_arr[j_var])
            z_clip_j = F32(min(0.999999, max(0.0, z_obs_j)))
            grid = np.unique(np.concatenate([base_grid, np.asarray([z_clip_j], dtype=np.float32)]))
            outs = _eval_single_coord_var_f32(csr, z_arr, u_step, coord_i, j_var, grid)
            passes = outs >= thr_f32
            subs = _extract_passing_subintervals_1d(
                grid,
                passes,
                lambda mids, jv=j_var: _eval_single_coord_var_f32(csr, z_arr, u_step, coord_i, jv, mids) >= thr_f32,
                refine_iters,
            )

            # Closed-form linear half-space root (preimage-actionabilitya`) when `j_var` enters incoming terms with degree <= 1
            is_linear_nonneg = bool(np.all(z_arr >= F32(0.0)))
            s0 = d0 = s1 = d1 = 0.0
            if is_linear_nonneg:
                for ep in range(int(roff[coord_i]), int(roff[coord_i + 1])):
                    facs = edge_factors(eds, ep)
                    cnt = sum(1 for jf in facs if jf == j_var)
                    if cnt > 1:
                        is_linear_nonneg = False
                        break
                    sg, mult = decode_edge_meta(eds["meta"][ep])
                    other_p = 1.0
                    for jf in facs:
                        if jf != j_var:
                            other_p *= float(z_arr[jf])
                    if cnt == 0:
                        s0 += float(sg * mult) * other_p
                        d0 += float(mult) * abs(other_p)
                    else:
                        s1 += float(sg * mult) * other_p
                        d1 += float(mult) * abs(other_p)

            analytic_bound: float | None = None
            if is_linear_nonneg:
                alpha = g64 * (s1 - rho * d1)
                beta = ui_val + g64 * s0 - rho * (gl64 + abs(ui_val) + g64 * d0)
                if abs(alpha) > 1e-12:
                    analytic_bound = round(-beta / alpha, 6)

            cls = _classify_unit_intervals(subs, z_obs_j)
            factor_profiles.append(
                {
                    "factor_coord": j_var,
                    "observed_z": round(z_obs_j, 6),
                    "analytic_linear_bound": analytic_bound,
                    **cls,
                }
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "target_coord": coord_i,
        "threshold": thr,
        "observed_output": round(y_obs, 6),
        "observed_clears_threshold": bool(y_obs >= thr),
        "n_factors": len(factor_profiles),
        "n_tightly_constrained": sum(1 for p in factor_profiles if p["constraint_tightness"] >= 0.15),
        "n_invariant_unconstrained": sum(
            1 for p in factor_profiles if p["constraint_role"] == "invariant_unconstrained"
        ),
        "factors": factor_profiles,
    }


def _prepare_slot_schedule(csr: TheiaCircuit) -> dict[str, Any]:
    """Precompute slot-ordered CSR row/edge index tables for `0.0`-ULP batched `[B, N]` stepping."""
    n = csr.n_coords
    roff, eds = csr.row_off, csr.edges
    n_edges = int(eds.shape[0])
    deg = roff[1:] - roff[:-1]
    max_deg = int(deg.max()) if n > 0 else 0
    j0 = eds["j0"]
    j1 = eds["j1"]
    j2 = eds["j2"]
    meta = eds["meta"]
    sign_s = (meta & 0xF).astype(np.int32) - 1
    mult = (meta >> 4).astype(np.float32)

    slots: list[tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = []
    for d in range(max_deg):
        rows = np.flatnonzero(deg > d)
        eidx = roff[rows] + d
        sg = sign_s[eidx]
        pos = sg > 0
        neg = sg < 0
        slots.append((rows, eidx, rows[pos], eidx[pos], rows[neg], eidx[neg]))

    return {
        "n": n,
        "n_edges": n_edges,
        "j0": j0,
        "j1": j1,
        "j2": j2,
        "m1": j1 >= 0,
        "m2": j2 >= 0,
        "mult": mult,
        "slots": slots,
    }


def _step_batch_f32(
    sched: Mapping[str, Any],
    z_batch: np.ndarray,
    u_full_batch: np.ndarray,
) -> np.ndarray:
    """Advance `[B, N]` `float32` state batch one synchronous Cost-and-Strain tick in exact CSR slot order."""
    b_sz, n = z_batch.shape
    n_edges = int(sched["n_edges"])
    s_acc = np.zeros((b_sz, n), dtype=np.float32)
    d_acc = np.zeros((b_sz, n), dtype=np.float32)

    if n_edges > 0:
        p = z_batch[:, sched["j0"]].astype(np.float32, copy=True)
        m1, m2 = sched["m1"], sched["m2"]
        if np.any(m1):
            p[:, m1] = np.multiply(p[:, m1], z_batch[:, sched["j1"][m1]], dtype=np.float32)
        if np.any(m2):
            p[:, m2] = np.multiply(p[:, m2], z_batch[:, sched["j2"][m2]], dtype=np.float32)
        mp = np.multiply(p, sched["mult"][None, :], dtype=np.float32)
        am = np.multiply(np.abs(p), sched["mult"][None, :], dtype=np.float32)

        for rows, eidx, r_pos, e_pos, r_neg, e_neg in sched["slots"]:
            if r_pos.size > 0:
                nz_p = p[:, e_pos] != F32(0.0)
                if np.any(nz_p):
                    s_acc[:, r_pos] = np.where(
                        nz_p,
                        np.add(s_acc[:, r_pos], mp[:, e_pos], dtype=np.float32),
                        s_acc[:, r_pos],
                    )
            if r_neg.size > 0:
                nz_n = p[:, e_neg] != F32(0.0)
                if np.any(nz_n):
                    s_acc[:, r_neg] = np.where(
                        nz_n,
                        np.subtract(s_acc[:, r_neg], mp[:, e_neg], dtype=np.float32),
                        s_acc[:, r_neg],
                    )
            nz_d = p[:, eidx] != F32(0.0)
            if np.any(nz_d):
                d_acc[:, rows] = np.where(
                    nz_d,
                    np.add(d_acc[:, rows], am[:, eidx], dtype=np.float32),
                    d_acc[:, rows],
                )

    num = np.add(u_full_batch, np.multiply(G_F32, s_acc, dtype=np.float32), dtype=np.float32)
    den = np.add(
        np.add(GL_F32, np.abs(u_full_batch), dtype=np.float32),
        np.multiply(G_F32, d_acc, dtype=np.float32),
        dtype=np.float32,
    )
    act = (u_full_batch != F32(0.0)) | (d_acc != F32(0.0))
    y = np.zeros((b_sz, n), dtype=np.float32)
    if np.any(act):
        y[act] = np.divide(num[act], den[act], dtype=np.float32)
    return np.where(
        y > TAU_F32,
        np.subtract(y, TAU_F32, dtype=np.float32),
        np.where(y < F32(-TAU_F32), np.add(y, TAU_F32, dtype=np.float32), F32(0.0)),
    ).astype(np.float32)


def _expand_u_sequence_full_f32(
    csr: TheiaCircuit,
    u_seq: Sequence[np.ndarray | Sequence[float] | None],
    t_dec: int,
) -> np.ndarray:
    """Materialize `[t_dec, N]` `float32` boundary input array from `u_seq`."""
    u_mat = np.zeros((t_dec, csr.n_coords), dtype=np.float32)
    for t in range(min(t_dec, len(u_seq))):
        ut = u_seq[t]
        if ut is None:
            continue
        arr = np.asarray(ut, dtype=np.float32)
        if arr.size == csr.n_coords:
            u_mat[t] = arr
        elif csr.sens_idx.size > 0:
            theia_check(
                arr.size == int(csr.sens_idx.size),
                "U-HIST-SHAPE",
                f"u_history[{t}] size {arr.size} != sens_idx size {csr.sens_idx.size}",
            )
            u_mat[t, csr.sens_idx] = arr
    return u_mat


def _rollout_clamped_specs_f32(
    sched: Mapping[str, Any],
    z_arrs: Sequence[np.ndarray],
    u_full_mat: np.ndarray,
    specs: Sequence[tuple[tuple[int, ...], int, int, float, bool]],
    target_coords: Sequence[int],
    *,
    chunk_size: int = 128,
) -> np.ndarray:
    """Evaluate `specs` = `[(coords_tuple, t_start, t_end, val_f, is_u_clamp), ...]` up to `t_dec = len(u_full_mat)`
    and return `float32[len(specs), len(target_coords)]` at `t_dec`.
    """
    t_dec, n = u_full_mat.shape
    tgt_idx = np.asarray(list(target_coords), dtype=np.int32)
    total = len(specs)
    out = np.zeros((total, int(tgt_idx.size)), dtype=np.float32)
    if total == 0:
        return out

    for off in range(0, total, max(1, int(chunk_size))):
        sub = specs[off : off + max(1, int(chunk_size))]
        b_sz = len(sub)
        t_min_start = min(max(0, int(s[1])) for s in sub)
        z_b = np.repeat(z_arrs[t_min_start][None, :], b_sz, axis=0).astype(np.float32, copy=True)
        # Reset trajectories whose clamp starts later to exact recorded state at their `t_start`
        start_by_b = [max(0, int(s[1])) for s in sub]
        for t in range(t_min_start, t_dec):
            u_b = np.repeat(u_full_mat[t : t + 1, :], b_sz, axis=0)
            for bi, (c_tup, ts0, ts1, v_f, is_u) in enumerate(sub):
                if t < ts0:
                    continue
                if t == ts0 and ts0 > t_min_start:
                    z_b[bi] = z_arrs[ts0]
                if ts0 <= t < ts1:
                    fv = F32(v_f)
                    if is_u:
                        for c_i in c_tup:
                            u_b[bi, c_i] = fv
                    else:
                        for c_i in c_tup:
                            z_b[bi, c_i] = fv
            z_b = _step_batch_f32(sched, z_b, u_b)
            for bi in range(b_sz):
                if t + 1 <= start_by_b[bi]:
                    z_b[bi] = z_arrs[t + 1]
        out[off : off + b_sz] = z_b[:, tgt_idx]
    return out


def analyze_peg_tipping_points(
    csr_like: Any,
    z_history: Sequence[np.ndarray],
    u_history: Sequence[np.ndarray | Sequence[float] | None] | None,
    target_coords: Sequence[int],
    *,
    peg_coords: Sequence[int] | None = None,
    peg_windows: Mapping[int, tuple[int, int]] | None = None,
    target_labels: Mapping[int, str] | None = None,
    decision_step: int | None = None,
    threshold: float = 0.20,
    grid_points: int = 25,
    refine_iters: int = 12,
    chunk_size: int = 128,
) -> dict[str, Any]:
    """Map the exhaustive `[0, 1)` Change-of-Mind regime bar, exact tipping thresholds `p*`, and
    conviction margin `|p_obs - p*|` for holding pegs across a decision rollout (`conviction-margin law`,
    `plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(z_history) >= 2, "TIPPING-HIST", "z_history must contain at least 2 frames")
    t_dec = (len(z_history) - 1) if decision_step is None else int(decision_step)
    theia_check(1 <= t_dec < len(z_history), "TIPPING-STEP", f"decision_step={t_dec} out of bounds")
    thr = float(threshold)
    theia_check(0.0 < thr < 1.0, "TIPPING-THR", f"threshold={thr} must lie in (0, 1)")
    targets = [int(tc) for tc in target_coords]
    theia_check(len(targets) >= 1, "TIPPING-TARGETS", "target_coords must be non-empty")
    for tc in targets:
        theia_check(0 <= tc < csr.n_coords, "TIPPING-TARGET-OOB", f"target {tc} out of bounds")

    labels = {
        tc: (str(target_labels[tc]) if (target_labels is not None and tc in target_labels) else f"z[{tc}]")
        for tc in targets
    }
    u_seq = [None] * (len(z_history) - 1) if u_history is None else list(u_history)
    peg_info = detect_holding_peg_groups(csr)
    pegs_list = (
        sorted(int(p) for p in peg_info["peg_coords"])
        if peg_coords is None
        else [int(p) for p in peg_coords]
    )
    for pc in pegs_list:
        theia_check(0 <= pc < csr.n_coords, "TIPPING-PEG-OOB", f"peg {pc} out of bounds")

    def _sig_label(act_tup: tuple[int, ...]) -> str:
        if not act_tup:
            return "none (hesitate)"
        return "+".join(labels[tc] for tc in act_tup)

    with NonMutationGuard(*[arr for arr in z_history if isinstance(arr, np.ndarray)]):
        z_arrs = [np.asarray(z, dtype=np.float32) for z in z_history[: t_dec + 1]]
        u_full_mat = _expand_u_sequence_full_f32(csr, u_seq, t_dec)
        sched = _prepare_slot_schedule(csr)

        intact_vals = {tc: float(z_arrs[t_dec][tc]) for tc in targets}
        intact_active = tuple(tc for tc in targets if intact_vals[tc] >= thr)
        thr_f32 = F32(thr)
        n_grid = max(9, int(grid_points))
        base_grid = np.linspace(0.0, 0.9999, n_grid, dtype=np.float32)

        peg_meta: list[dict[str, Any]] = []
        coarse_specs: list[tuple[tuple[int, ...], int, int, float, bool]] = []
        for pc in pegs_list:
            grp = tuple(sorted(set(int(g) for g in peg_info["peg_groups"].get(pc, [pc]))))
            if peg_windows is not None and pc in peg_windows:
                w0, w1 = peg_windows[pc]
                ts0 = max(0, min(t_dec - 1, int(w0)))
                ts1 = max(ts0 + 1, min(t_dec, int(w1)))
            elif t_dec == 1:
                ts0, ts1 = 0, 1
            else:
                act_ts = [t for t in range(t_dec) if float(z_arrs[t][pc]) >= 0.05]
                ts0 = act_ts[0] if act_ts else 0
                ts1 = t_dec
            obs_slice = [float(z_arrs[t][pc]) for t in range(ts0, ts1)]
            p_obs = float(sum(obs_slice) / max(1, len(obs_slice)))
            p_peak = float(max(obs_slice)) if obs_slice else 0.0
            grid_p = np.unique(
                np.concatenate([base_grid, np.asarray([F32(min(0.9999, max(0.0, p_obs)))], dtype=np.float32)])
            )
            off0 = len(coarse_specs)
            for gv in grid_p:
                coarse_specs.append((grp, ts0, ts1, float(gv), False))
            peg_meta.append(
                {
                    "peg_coord": pc,
                    "group": grp,
                    "ts0": ts0,
                    "ts1": ts1,
                    "p_obs": p_obs,
                    "p_peak": p_peak,
                    "grid": grid_p,
                    "off0": off0,
                    "off1": len(coarse_specs),
                }
            )

        coarse_out = _rollout_clamped_specs_f32(
            sched, z_arrs, u_full_mat, coarse_specs, targets, chunk_size=chunk_size
        )

        # Collect regime transitions across all pegs and refine simultaneously via batched bisection
        transitions: list[dict[str, Any]] = []
        peg_sigs: list[list[tuple[int, ...]]] = []
        for idx_p, pm in enumerate(peg_meta):
            out_p = coarse_out[pm["off0"] : pm["off1"]]
            sigs: list[tuple[int, ...]] = [
                tuple(targets[j] for j in range(len(targets)) if out_p[k, j] >= thr_f32)
                for k in range(out_p.shape[0])
            ]
            peg_sigs.append(sigs)
            grid_p = pm["grid"]
            for k in range(len(sigs) - 1):
                if sigs[k] != sigs[k + 1]:
                    transitions.append(
                        {
                            "peg_idx": idx_p,
                            "k": k,
                            "lo": float(grid_p[k]),
                            "hi": float(grid_p[k + 1]),
                            "sig_lo": sigs[k],
                        }
                    )

        if transitions:
            for _ in range(max(1, int(refine_iters))):
                mid_specs = [
                    (
                        peg_meta[tr["peg_idx"]]["group"],
                        peg_meta[tr["peg_idx"]]["ts0"],
                        peg_meta[tr["peg_idx"]]["ts1"],
                        0.5 * (tr["lo"] + tr["hi"]),
                        False,
                    )
                    for tr in transitions
                ]
                mid_out = _rollout_clamped_specs_f32(
                    sched, z_arrs, u_full_mat, mid_specs, targets, chunk_size=chunk_size
                )
                for ti, tr in enumerate(transitions):
                    mid_v = 0.5 * (tr["lo"] + tr["hi"])
                    sig_m = tuple(targets[j] for j in range(len(targets)) if mid_out[ti, j] >= thr_f32)
                    if sig_m == tr["sig_lo"]:
                        tr["lo"] = mid_v
                    else:
                        tr["hi"] = mid_v

        trans_by_peg: dict[int, dict[int, float]] = {}
        for tr in transitions:
            trans_by_peg.setdefault(tr["peg_idx"], {})[tr["k"]] = 0.5 * (tr["lo"] + tr["hi"])

        peg_profiles: list[dict[str, Any]] = []
        for idx_p, pm in enumerate(peg_meta):
            sigs = peg_sigs[idx_p]
            roots_p = trans_by_peg.get(idx_p, {})
            regimes: list[dict[str, Any]] = []
            cur_lo = 0.0
            cur_sig = sigs[0]
            tipping_pts: list[float] = []
            for k in range(len(sigs) - 1):
                if sigs[k] != sigs[k + 1]:
                    r_star = float(roots_p[k])
                    tipping_pts.append(round(r_star, 5))
                    regimes.append(
                        {
                            "p_lo": round(cur_lo, 5),
                            "p_hi": round(r_star, 5),
                            "width": round(max(0.0, r_star - cur_lo), 5),
                            "active_targets": list(cur_sig),
                            "regime_label": _sig_label(cur_sig),
                            "is_chord": len(cur_sig) >= 2,
                            "is_hesitation": len(cur_sig) == 0,
                        }
                    )
                    cur_lo = r_star
                    cur_sig = sigs[k + 1]
            regimes.append(
                {
                    "p_lo": round(cur_lo, 5),
                    "p_hi": 1.0,
                    "width": round(max(0.0, 1.0 - cur_lo), 5),
                    "active_targets": list(cur_sig),
                    "regime_label": _sig_label(cur_sig),
                    "is_chord": len(cur_sig) >= 2,
                    "is_hesitation": len(cur_sig) == 0,
                }
            )

            p_obs = pm["p_obs"]
            obs_reg_idx = 0
            for ri, rg in enumerate(regimes):
                if rg["p_lo"] - 1e-7 <= p_obs <= rg["p_hi"] + 1e-7:
                    obs_reg_idx = ri
                    break

            can_flip = len(regimes) > 1
            nearest_tp: float | None = None
            conviction = 1.0
            flip_dir = "invariant"
            flip_outcome = _sig_label(intact_active)
            if can_flip:
                cand_flips: list[tuple[float, float, str, str]] = []
                if obs_reg_idx > 0:
                    tp_l = float(regimes[obs_reg_idx]["p_lo"])
                    cand_flips.append((abs(p_obs - tp_l), tp_l, "-", str(regimes[obs_reg_idx - 1]["regime_label"])))
                if obs_reg_idx + 1 < len(regimes):
                    tp_r = float(regimes[obs_reg_idx]["p_hi"])
                    cand_flips.append((abs(p_obs - tp_r), tp_r, "+", str(regimes[obs_reg_idx + 1]["regime_label"])))
                if cand_flips:
                    cand_flips.sort(key=lambda t: t[0])
                    conviction = round(cand_flips[0][0], 5)
                    nearest_tp = round(cand_flips[0][1], 5)
                    flip_dir = cand_flips[0][2]
                    flip_outcome = cand_flips[0][3]

            peg_profiles.append(
                {
                    "peg_coord": pm["peg_coord"],
                    "group_coords": list(pm["group"]),
                    "clamp_window": [pm["ts0"], pm["ts1"]],
                    "observed_peg_val": round(p_obs, 5),
                    "peak_peg_val": round(pm["p_peak"], 5),
                    "observed_regime_label": str(regimes[obs_reg_idx]["regime_label"]),
                    "can_change_mind": can_flip,
                    "tipping_points": tipping_pts,
                    "nearest_tipping_point": nearest_tp,
                    "conviction_margin": conviction,
                    "mind_change_direction": flip_dir,
                    "mind_change_outcome": flip_outcome,
                    "has_chord_regime": any(bool(rg["is_chord"]) for rg in regimes),
                    "has_hesitation_regime": any(bool(rg["is_hesitation"]) for rg in regimes),
                    "regimes": regimes,
                }
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "decision_step": t_dec,
        "threshold": thr,
        "target_coords": targets,
        "intact_active_targets": list(intact_active),
        "intact_regime_label": _sig_label(intact_active),
        "n_pegs_analyzed": len(peg_profiles),
        "n_mind_changing_pegs": sum(1 for p in peg_profiles if p["can_change_mind"]),
        "pegs": peg_profiles,
    }


def trace_trajectory_input_constraints(
    csr_like: Any,
    z_history: Sequence[np.ndarray],
    u_history: Sequence[np.ndarray | Sequence[float] | None] | None,
    target_coord: int,
    *,
    candidate_coords: Sequence[int] | None = None,
    decision_step: int | None = None,
    threshold: float = 0.20,
    grid_points: int = 21,
    refine_iters: int = 10,
    chunk_size: int = 128,
) -> dict[str, Any]:
    """Compute multi-step trajectory admissible ranges `[v_min, v_max] subset [0, 1]` and
    `constraint_tightness = 1 - width` across sensory receptors (`u_i` sweep) and upstream internal
    locus coordinates (`z_i` clamp sweep) keeping `z[target_coord](t_dec) >= threshold` (preimage-actionability).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(z_history) >= 2, "TRAJ-PRE-HIST", "z_history must contain at least 2 frames")
    t_dec = (len(z_history) - 1) if decision_step is None else int(decision_step)
    theia_check(1 <= t_dec < len(z_history), "TRAJ-PRE-STEP", f"decision_step={t_dec} out of bounds")
    tgt = int(target_coord)
    theia_check(0 <= tgt < csr.n_coords, "TRAJ-PRE-TGT", f"target_coord={tgt} out of bounds")
    thr = float(threshold)
    theia_check(0.0 < thr < 1.0, "TRAJ-PRE-THR", f"threshold={thr} must lie in (0, 1)")

    u_seq = [None] * (len(z_history) - 1) if u_history is None else list(u_history)
    sens_set = {int(x) for x in csr.sens_idx.tolist()}

    with NonMutationGuard(*[arr for arr in z_history if isinstance(arr, np.ndarray)]):
        z_arrs = [np.asarray(z, dtype=np.float32) for z in z_history[: t_dec + 1]]
        u_full_mat = _expand_u_sequence_full_f32(csr, u_seq, t_dec)
        sched = _prepare_slot_schedule(csr)

        if candidate_coords is None:
            cands = [
                int(c)
                for c in csr.sens_idx.tolist()
                if float(np.max(np.abs(u_full_mat[:, int(c)]))) > 1e-6
            ][:16]
        else:
            cands = [int(c) for c in candidate_coords if int(c) != tgt]
            for ci in cands:
                theia_check(0 <= ci < csr.n_coords, "TRAJ-PRE-CAND-OOB", f"coord {ci} out of bounds")

        n_grid = max(9, int(grid_points))
        thr_f32 = F32(thr)
        intact_out = float(z_arrs[t_dec][tgt])

        cand_meta: list[dict[str, Any]] = []
        coarse_specs: list[tuple[tuple[int, ...], int, int, float, bool]] = []
        for ci in cands:
            is_sens = ci in sens_set
            if is_sens:
                u_col = u_full_mat[:, ci]
                act_t = np.flatnonzero(np.abs(u_col) > F32(1e-6))
                ts0 = int(act_t[0]) if act_t.size > 0 else 0
                ts1 = (int(act_t[-1]) + 1) if act_t.size > 0 else t_dec
                obs_v = float(np.mean(u_col[ts0:ts1])) if ts1 > ts0 else 0.0
                hi_cap = 1.0
            else:
                z_col = np.asarray([float(z_arrs[t][ci]) for t in range(t_dec)], dtype=np.float32)
                act_t = np.flatnonzero(z_col > F32(0.01))
                ts0 = int(act_t[0]) if act_t.size > 0 else 0
                ts1 = (int(act_t[-1]) + 1) if act_t.size > 0 else t_dec
                obs_v = float(np.mean(z_col[ts0:ts1])) if ts1 > ts0 else 0.0
                hi_cap = 0.9999

            base_g = np.linspace(0.0, hi_cap, n_grid, dtype=np.float32)
            grid_c = np.unique(
                np.concatenate([base_g, np.asarray([F32(min(hi_cap, max(0.0, obs_v)))], dtype=np.float32)])
            )
            off0 = len(coarse_specs)
            for gv in grid_c:
                coarse_specs.append(((ci,), ts0, ts1, float(gv), is_sens))
            cand_meta.append(
                {
                    "coord": ci,
                    "is_sensory": is_sens,
                    "ts0": ts0,
                    "ts1": ts1,
                    "obs_v": obs_v,
                    "grid": grid_c,
                    "off0": off0,
                    "off1": len(coarse_specs),
                }
            )

        coarse_out = _rollout_clamped_specs_f32(
            sched, z_arrs, u_full_mat, coarse_specs, (tgt,), chunk_size=chunk_size
        )[:, 0]

        transitions: list[dict[str, Any]] = []
        cand_passes: list[np.ndarray] = []
        for idx_c, cm in enumerate(cand_meta):
            p_arr = coarse_out[cm["off0"] : cm["off1"]] >= thr_f32
            cand_passes.append(p_arr)
            gc = cm["grid"]
            for k in range(int(p_arr.size) - 1):
                if bool(p_arr[k]) != bool(p_arr[k + 1]):
                    transitions.append(
                        {
                            "cand_idx": idx_c,
                            "k": k,
                            "lo": float(gc[k]),
                            "hi": float(gc[k + 1]),
                            "lo_pass": bool(p_arr[k]),
                        }
                    )

        if transitions:
            for _ in range(max(1, int(refine_iters))):
                mid_specs = [
                    (
                        (cand_meta[tr["cand_idx"]]["coord"],),
                        cand_meta[tr["cand_idx"]]["ts0"],
                        cand_meta[tr["cand_idx"]]["ts1"],
                        0.5 * (tr["lo"] + tr["hi"]),
                        cand_meta[tr["cand_idx"]]["is_sensory"],
                    )
                    for tr in transitions
                ]
                mid_p = (
                    _rollout_clamped_specs_f32(
                        sched, z_arrs, u_full_mat, mid_specs, (tgt,), chunk_size=chunk_size
                    )[:, 0]
                    >= thr_f32
                )
                for ti, tr in enumerate(transitions):
                    mid_v = 0.5 * (tr["lo"] + tr["hi"])
                    if bool(mid_p[ti]) == tr["lo_pass"]:
                        tr["lo"] = mid_v
                    else:
                        tr["hi"] = mid_v

        roots_by_cand: dict[int, dict[int, float]] = {}
        for tr in transitions:
            roots_by_cand.setdefault(tr["cand_idx"], {})[tr["k"]] = 0.5 * (tr["lo"] + tr["hi"])

        profiles: list[dict[str, Any]] = []
        for idx_c, cm in enumerate(cand_meta):
            p_arr = cand_passes[idx_c]
            rmap = roots_by_cand.get(idx_c, {})
            subs: list[list[float]] = []
            cur_lo: float | None = 0.0 if bool(p_arr[0]) else None
            for k in range(int(p_arr.size) - 1):
                pk, pnext = bool(p_arr[k]), bool(p_arr[k + 1])
                if pk == pnext:
                    continue
                rv = rmap[k]
                if pk and not pnext:
                    if cur_lo is not None:
                        subs.append([cur_lo, rv])
                        cur_lo = None
                else:
                    cur_lo = rv
            if cur_lo is not None:
                subs.append([cur_lo, 1.0])

            cls = _classify_unit_intervals(subs, cm["obs_v"])
            profiles.append(
                {
                    "coord": cm["coord"],
                    "is_sensory_pin": cm["is_sensory"],
                    "sweep_quantity": "u_boundary" if cm["is_sensory"] else "z_state",
                    "active_window": [cm["ts0"], cm["ts1"]],
                    "observed_level": round(cm["obs_v"], 6),
                    **cls,
                }
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "target_coord": tgt,
        "decision_step": t_dec,
        "threshold": thr,
        "intact_decision_value": round(intact_out, 6),
        "n_candidates": len(profiles),
        "n_tightly_constrained": sum(1 for p in profiles if p["constraint_tightness"] >= 0.15),
        "n_invariant_unconstrained": sum(
            1 for p in profiles if p["constraint_role"] == "invariant_unconstrained"
        ),
        "constraints": profiles,
    }


_WORK_Q24_SCALE_F32: np.float32 = F32(16777216.0)
_WORK_Q24_SCALE_F64: float = 16777216.0


def recon_internal_transition_work_q24(
    csr_like: Any,
    z_prev: np.ndarray,
    z_next: np.ndarray,
) -> dict[str, Any]:
    """Compute exact `0.0`-ULP `Q8.24` (`uint64`) internal state-displacement work
    `∑_{i ∉ sens_idx} round_even_f32(|z_next[i] - z_prev[i]| * 2^24)` matching `kern_ol1_step`
    and `kern_ol1_step_batched` bit-identically (transition-worka`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    with NonMutationGuard(z_prev, z_next):
        zp = np.asarray(z_prev, dtype=np.float32)
        zn = np.asarray(z_next, dtype=np.float32)
        theia_check(
            zp.shape == (csr.n_coords,) and zn.shape == (csr.n_coords,),
            "WORK-Z-SHAPE",
            f"Expected ({csr.n_coords},), got {zp.shape} vs {zn.shape}",
        )
        internal_mask = np.ones(csr.n_coords, dtype=bool)
        if csr.sens_idx.size > 0:
            internal_mask[csr.sens_idx] = False
        delta = np.abs(np.subtract(zn[internal_mask], zp[internal_mask], dtype=np.float32))
        scaled = np.multiply(delta, _WORK_Q24_SCALE_F32, dtype=np.float32)
        q24_vec = np.rint(scaled).astype(np.uint64)
        tot_q24 = int(np.sum(q24_vec, dtype=np.uint64))
        n_mov = int(np.count_nonzero(q24_vec))
        max_d = float(np.max(delta)) if delta.size > 0 else 0.0

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "work_q24": tot_q24,
        "work_units": tot_q24 / _WORK_Q24_SCALE_F64,
        "n_internal_coords": int(np.count_nonzero(internal_mask)),
        "n_moving_internal_coords": n_mov,
        "max_internal_delta": round(max_d, 8),
    }


def compute_trajectory_metabolic_ledger(
    csr_like: Any,
    z_trajectory: Sequence[np.ndarray],
    u_sequence: Sequence[np.ndarray | Sequence[float] | None] | None = None,
    *,
    chart_map: Mapping[int, str] | None = None,
    sleep_steps: Sequence[int] | None = None,
    peg_tipping_report: Mapping[str, Any] | None = None,
    settled_peg_floor: float = 0.35,
) -> dict[str, Any]:
    """Non-invasively decompose a trajectory's internal transition-work thermodynamics (transition-worka–transition-workc`):
      - transition-worka` stationary audit: separates settled worn-terrain latches (`z >= settled_peg_floor`,
        `0` work) and unrecruited dormant reserve (`z == 0`, `0` work) from moving coordinates (`|Δz| > 0`).
      - transition-workb` waking vs. sleep & oscillation audit: separates waking transition work from sleep
        consolidation/washout work (`0` free sleep reset) and separates net endpoint displacement
        `∑ |z(T) - z(0)|` from oscillatory/pulse-return friction.
      - transition-workc` thermodynamic tipping barriers: annotates `analyze_peg_tipping_points` entries with
        their exact minimum internal transition-work cost `|p* - z_p|` required to flip the decision.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(len(z_trajectory) >= 2, "METABOLIC-LEN", "Require >= 2 trajectory frames")
    with NonMutationGuard(*z_trajectory):
        z_arrs = [np.asarray(z, dtype=np.float32) for z in z_trajectory]
        for idx, za in enumerate(z_arrs):
            theia_check(za.shape == (csr.n_coords,), "METABOLIC-SHAPE", f"Frame {idx} shape != ({csr.n_coords},)")

        n_steps = len(z_arrs) - 1
        internal_mask = np.ones(csr.n_coords, dtype=bool)
        if csr.sens_idx.size > 0:
            internal_mask[csr.sens_idx] = False
        int_indices = np.flatnonzero(internal_mask)

        if sleep_steps is not None:
            sleep_set = {int(s) for s in sleep_steps}
        elif u_sequence is not None:
            sleep_set = set()
            for t in range(min(n_steps, len(u_sequence))):
                ut = u_sequence[t]
                if ut is None or not bool(np.any(np.asarray(ut, dtype=np.float32) != F32(0.0))):
                    sleep_set.add(t)
        else:
            sleep_set = set()

        total_q24 = 0
        waking_q24 = 0
        sleep_q24 = 0
        coord_cum_work = np.zeros(csr.n_coords, dtype=np.float64)
        per_step: list[dict[str, Any]] = []

        for t in range(n_steps):
            zp, zn = z_arrs[t], z_arrs[t + 1]
            delta_int = np.abs(np.subtract(zn[internal_mask], zp[internal_mask], dtype=np.float32))
            q24_vec = np.rint(np.multiply(delta_int, _WORK_Q24_SCALE_F32, dtype=np.float32)).astype(np.uint64)
            step_q24 = int(np.sum(q24_vec, dtype=np.uint64))
            total_q24 += step_q24
            is_slp = t in sleep_set
            if is_slp:
                sleep_q24 += step_q24
            else:
                waking_q24 += step_q24
            coord_cum_work[int_indices] += q24_vec.astype(np.float64) / _WORK_Q24_SCALE_F64

            mot_act = float(np.sum(zn[csr.mot_idx])) if csr.mot_idx.size > 0 else 0.0
            per_step.append(
                {
                    "step": t + 1,
                    "is_sleep": is_slp,
                    "work_q24": step_q24,
                    "work_units": round(step_q24 / _WORK_Q24_SCALE_F64, 6),
                    "n_moving_internal": int(np.count_nonzero(q24_vec)),
                    "motor_sum": round(mot_act, 6),
                }
            )

        # Stationary worn terrain vs dormant reserve (transition-worka`)
        stationary_int = int_indices[coord_cum_work[int_indices] == 0.0]
        z0_stat = z_arrs[0][stationary_int] if stationary_int.size > 0 else np.zeros(0, dtype=np.float32)
        n_worn_terrain_free = int(np.count_nonzero(z0_stat >= F32(settled_peg_floor)))
        n_dormant_free = int(np.count_nonzero(z0_stat == F32(0.0)))

        # Net displacement vs oscillatory / return friction (transition-workb`)
        net_disp_int = np.abs(np.subtract(z_arrs[-1][internal_mask], z_arrs[0][internal_mask], dtype=np.float32))
        net_q24 = int(
            np.sum(np.rint(np.multiply(net_disp_int, _WORK_Q24_SCALE_F32, dtype=np.float32)).astype(np.uint64), dtype=np.uint64)
        )
        total_units = total_q24 / _WORK_Q24_SCALE_F64
        net_units = max(0.0, min(total_units, net_q24 / _WORK_Q24_SCALE_F64))
        osc_units = max(0.0, total_units - net_units)

        chart_work: dict[str, float] = {}
        if chart_map is not None:
            for ci in int_indices:
                cname = str(chart_map.get(int(ci), "UNMAPPED"))
                chart_work[cname] = chart_work.get(cname, 0.0) + float(coord_cum_work[ci])
        chart_breakdown = [
            {"chart": ck, "work_units": round(wv, 6), "share": round(wv / total_units, 6) if total_units > 0 else 0.0}
            for ck, wv in sorted(chart_work.items(), key=lambda kv: kv[1], reverse=True)
        ]

        tipping_barriers: list[dict[str, Any]] = []
        if peg_tipping_report is not None:
            for p_entry in peg_tipping_report.get("pegs", ()):
                pc = int(p_entry["peg_coord"])
                if not bool(internal_mask[pc]):
                    continue
                margin = float(p_entry.get("conviction_margin", 1.0))
                can_flip = bool(p_entry.get("can_change_mind", False))
                tipping_barriers.append(
                    {
                        "peg_coord": pc,
                        "can_change_mind": can_flip,
                        "observed_peg_z": float(
                            p_entry.get("observed_peg_val", p_entry.get("observed_peg_z", 0.0))
                        ),
                        "nearest_tipping_z": p_entry.get(
                            "nearest_tipping_point", p_entry.get("nearest_tipping_z")
                        ),
                        "min_single_peg_work_to_flip": round(margin, 6) if can_flip else None,
                        "observed_peg_trajectory_work": round(float(coord_cum_work[pc]), 6),
                    }
                )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "n_steps": n_steps,
        "total_work_q24": total_q24,
        "total_work_units": round(total_units, 6),
        "waking_work_units": round(waking_q24 / _WORK_Q24_SCALE_F64, 6),
        "sleep_work_units": round(sleep_q24 / _WORK_Q24_SCALE_F64, 6),
        "net_displacement_work_units": round(net_units, 6),
        "oscillatory_or_pulse_return_work_units": round(osc_units, 6),
        "n_internal_coords": int(int_indices.size),
        "n_stationary_worn_terrain_zero_cost": n_worn_terrain_free,
        "n_stationary_dormant_zero_cost": n_dormant_free,
        "n_active_moving_internal_coords": int(int_indices.size - stationary_int.size),
        "chart_work_breakdown": chart_breakdown,
        "tipping_work_barriers": tipping_barriers,
        "per_step": per_step,
    }
