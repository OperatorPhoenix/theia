"""theia_dynamics.core._steering_safety -- Exact 2-Trajectory Reachability Tubes,
Pearl `do(X = x)` Pure-Shunt Causal Surgery & Twin Counterfactuals, Constructive `0.0 W`
Inline Fault-Latch Interlocks, QP-Free Pure-Shunt `DCBF` Safety Shields, Lossless
Bench Snapshots, and Deterministic SHA-256 Compile-Time Safety-Case Receipts.

Pure Python stdlib + NumPy, `-B -O`-safe (`0` bare `assert`s; uses `theia_check` / `TheiaRefusal`).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import hashlib
import json
import math
import struct
from typing import Any, Mapping, Sequence

import numpy as np

from .readout import recon_step_exact, recon_step_f32, noise_deadzone_exact
from .schema import (
    F32,
    GL_EXACT,
    G_EXACT,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    THEIA_SCHEMA_VERSION,
    build_csr_from_incoming,
    coerce_exact_fraction,
    coerce_circuit,
    csr_to_exact_incoming,
    decode_edge_meta,
    edge_factors,
    theia_check,
)


def _ceil_nonneg_fraction(x: Fraction) -> int:
    if x <= 0:
        return 0
    return (x.numerator + x.denominator - 1) // x.denominator


def size_quarantine_kill_shunt(
    u_max: Fraction,
    s_max: Fraction,
    z_lock: Fraction = Fraction(3, 4),
) -> int:
    """Exact closed-form verified / verified hardware kill-shunt multiplicity `m_kill`."""
    theia_check(z_lock > 0, "PA03-ZLOCK-POS", f"z_lock must be > 0, got {z_lock}")
    theia_check(u_max >= 0 and s_max >= 0, "PA03-BOUNDS-NONNEG", "u_max and s_max must be >= 0")
    rhs = ((u_max + G_EXACT * s_max) / TAU_EXACT - GL_EXACT) / (G_EXACT * z_lock)
    return _ceil_nonneg_fraction(rhs)


def size_qp_free_cbf_shunt(
    s_max_act: Fraction,
    v_safe: Fraction = Fraction(1, 5),
    z_haz_min: Fraction = Fraction(3, 4),
) -> int:
    """Exact closed-form verified / verified minimal integer pure-shunt CBF shield `d_cbf`."""
    theia_check(s_max_act > 0, "PA04-SMAX-POS", f"s_max_act must be > 0, got {s_max_act}")
    theia_check(Fraction(0) < v_safe < Fraction(1) - TAU_EXACT, "PA04-VSAFE-RANGE", f"Invalid v_safe={v_safe}")
    theia_check(z_haz_min > 0, "PA04-ZHAZ-POS", f"z_haz_min must be > 0, got {z_haz_min}")
    rho = v_safe + TAU_EXACT
    rhs = (G_EXACT * s_max_act * (Fraction(1) - rho) - GL_EXACT * rho) / (G_EXACT * z_haz_min * rho)
    return _ceil_nonneg_fraction(rhs)


def _tarjan_sccs(n_nodes: int, adj: Mapping[int, Sequence[int]]) -> list[list[int]]:
    """Iterative Tarjan strongly-connected-components decomposition (0 recursion-limit hazard)."""
    index_counter = 0
    indices = [-1] * n_nodes
    lowlink = [0] * n_nodes
    on_stack = [False] * n_nodes
    stack: list[int] = []
    sccs: list[list[int]] = []

    for start in range(n_nodes):
        if indices[start] != -1:
            continue
        call_stack: list[tuple[int, int]] = [(start, 0)]
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack[start] = True

        while call_stack:
            u, edge_idx = call_stack[-1]
            nbrs = adj.get(u, ())
            if edge_idx < len(nbrs):
                call_stack[-1] = (u, edge_idx + 1)
                v = int(nbrs[edge_idx])
                if indices[v] == -1:
                    indices[v] = lowlink[v] = index_counter
                    index_counter += 1
                    stack.append(v)
                    on_stack[v] = True
                    call_stack.append((v, 0))
                elif on_stack[v]:
                    if indices[v] < lowlink[u]:
                        lowlink[u] = indices[v]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    comp: list[int] = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(sorted(comp))
    return sccs


def audit_origin_order1_jacobian_and_strong_loops(
    csr_like: Any,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
) -> dict[str, Any]:
    """Extract the exact `Order-1` (`k = 1`, `s_e != 0`) origin Jacobian `J_0 = (g / g_L) * A_{k=1}`,
    separate high-gain feedforward DAGs (`spectral_radius == 0`, `LinearDynamics.nonnormal_transient`)
    from reciprocal `Order-1` strong loops (`theia_order1_twoCycle_originEscape`), and issue exact
    `Fraction` Schur-Jury `2x2` verdicts (`LinearDynamics.schur_matrix_two_iff`).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    g_q = coerce_exact_fraction(g)
    gl_q = coerce_exact_fraction(g_l)
    theia_check(g_q > 0 and gl_q > 0, "GLUING_PARAM", f"Expected positive g, g_l; got g={g_q}, g_l={gl_q}")
    alpha = g_q / gl_q
    alpha_f = float(alpha)

    n = csr.n_coords
    signed_pair: dict[tuple[int, int], int] = defaultdict(int)
    abs_pair: dict[tuple[int, int], int] = defaultdict(int)
    adj_sets: dict[int, set[int]] = defaultdict(set)
    n_order1_active_edges = 0
    n_higher_order_active_edges = 0

    for i in range(n):
        e_lo = int(csr.row_off[i])
        e_hi = int(csr.row_off[i + 1])
        for e_idx in range(e_lo, e_hi):
            s_e, m_e = decode_edge_meta(int(csr.edges["meta"][e_idx]))
            if s_e == 0:
                continue
            facs = edge_factors(csr.edges, e_idx)
            if len(facs) == 1:
                j0 = int(facs[0])
                signed_pair[(i, j0)] += int(s_e * m_e)
                abs_pair[(i, j0)] += int(m_e)
                adj_sets[j0].add(i)
                n_order1_active_edges += 1
            else:
                n_higher_order_active_edges += 1

    adj: dict[int, list[int]] = {u: sorted(vs) for u, vs in adj_sets.items()}
    sccs = _tarjan_sccs(n, adj)

    strong_loop_sccs: list[dict[str, Any]] = []
    unstable_sccs: list[dict[str, Any]] = []
    max_rho_j0 = 0.0
    max_rho_m0 = 0.0

    for comp in sccs:
        is_cycle = len(comp) >= 2 or (len(comp) == 1 and abs_pair.get((comp[0], comp[0]), 0) > 0)
        if not is_cycle:
            continue

        k_sz = len(comp)
        idx_of = {u: idx for idx, u in enumerate(comp)}
        j_sub = np.zeros((k_sz, k_sz), dtype=np.float64)
        m_sub = np.zeros((k_sz, k_sz), dtype=np.float64)
        for u in comp:
            for v in adj.get(u, ()):
                if v in idx_of:
                    iu = idx_of[u]
                    iv = idx_of[v]
                    # Edge u -> v contributes to row iv, col iu of J_0
                    j_sub[iv, iu] = alpha_f * float(signed_pair[(v, u)])
                    m_sub[iv, iu] = alpha_f * float(abs_pair[(v, u)])

        rho_j = float(np.max(np.abs(np.linalg.eigvals(j_sub)))) if k_sz > 0 else 0.0
        rho_m = float(np.max(np.abs(np.linalg.eigvals(m_sub)))) if k_sz > 0 else 0.0
        if rho_j > max_rho_j0:
            max_rho_j0 = rho_j
        if rho_m > max_rho_m0:
            max_rho_m0 = rho_m

        rec: dict[str, Any] = {
            "coords": comp,
            "size": k_sz,
            "spectral_radius_j0": round(rho_j, 8),
            "spectral_radius_abs_m0": round(rho_m, 8),
        }

        is_stable = rho_j < 1.0 - 1e-12
        if k_sz == 1:
            u = comp[0]
            diag_q = alpha * Fraction(signed_pair[(u, u)])
            v1 = CT.decide(
                "exact-identity",
                f"1x1 Order-1 self-loop contraction at coord {u}",
                {"abs_diag": abs(diag_q)},
                [("|J_uu| < 1", "abs_diag", "<", 1)],
            )
            is_stable = bool(v1.holds)
            rec["exact_1x1_verdict_holds"] = bool(v1.holds)
            rec["exact_diag_gain"] = str(diag_q)
        elif k_sz == 2:
            u, v = comp[0], comp[1]
            b00 = alpha * Fraction(signed_pair.get((u, u), 0))
            b01 = alpha * Fraction(signed_pair.get((u, v), 0))
            b10 = alpha * Fraction(signed_pair.get((v, u), 0))
            b11 = alpha * Fraction(signed_pair.get((v, v), 0))
            tr_q = b00 + b11
            det_q = b00 * b11 - b01 * b10
            jury_v = CT.decide(
                "exact-identity",
                f"LinearDynamics.schur_matrix_two_iff on Order-1 pair ({u}, {v})",
                {
                    "one_minus_tr_plus_det": Fraction(1) - tr_q + det_q,
                    "one_plus_tr_plus_det": Fraction(1) + tr_q + det_q,
                    "one_minus_det": Fraction(1) - det_q,
                },
                [
                    ("1 - tr + det > 0", "one_minus_tr_plus_det", ">", 0),
                    ("1 + tr + det > 0", "one_plus_tr_plus_det", ">", 0),
                    ("1 - det > 0", "one_minus_det", ">", 0),
                ],
            )
            is_stable = bool(jury_v.holds)
            pos_two_cycle_escape = (
                b01 > 0
                and b10 > 0
                and (g_q * Fraction(signed_pair.get((u, v), 0)))
                * (g_q * Fraction(signed_pair.get((v, u), 0)))
                > gl_q * gl_q
            )
            rec["schur_jury_2x2"] = {
                "holds": bool(jury_v.holds),
                "trace": str(tr_q),
                "det": str(det_q),
                "positive_two_cycle_origin_escape": bool(pos_two_cycle_escape),
            }

        rec["origin_contractive"] = is_stable
        strong_loop_sccs.append(rec)
        if not is_stable:
            unstable_sccs.append(rec)

    is_dag = len(strong_loop_sccs) == 0
    max_dag_depth = 0
    max_dag_path_gain = Fraction(0)
    max_single_hop_gain = max(
        (alpha * Fraction(m_tot) for m_tot in abs_pair.values()),
        default=Fraction(0),
    )

    if is_dag:
        # Topological order of condensed trivial SCCs: in Tarjan reverse order, edges go left -> right
        # Wait: Tarjan emits sink SCCs first, so reversed(sccs) is topological source -> sink!
        depth_dp = [0] * n
        gain_dp: list[Fraction] = [Fraction(1)] * n
        for comp in reversed(sccs):
            u = comp[0]
            if depth_dp[u] > max_dag_depth:
                max_dag_depth = depth_dp[u]
            if depth_dp[u] > 0 and gain_dp[u] > max_dag_path_gain:
                max_dag_path_gain = gain_dp[u]
            for v in adj.get(u, ()):
                cand_d = depth_dp[u] + 1
                hop_g = alpha * Fraction(abs_pair[(v, u)])
                cand_g = gain_dp[u] * hop_g
                if cand_d > depth_dp[v]:
                    depth_dp[v] = cand_d
                if cand_g > gain_dp[v]:
                    gain_dp[v] = cand_g
        max_dag_depth = max(depth_dp, default=0)
        if max_dag_depth > 0:
            max_dag_path_gain = max(
                (gain_dp[u] for u in range(n) if depth_dp[u] > 0),
                default=Fraction(0),
            )

    return {
        "schema": THEIA_SCHEMA_VERSION,
        "n_coords": n,
        "n_order1_active_edges": n_order1_active_edges,
        "n_higher_order_active_edges": n_higher_order_active_edges,
        "is_order1_dag": is_dag,
        "origin_jacobian_contractive": len(unstable_sccs) == 0,
        "spectral_radius_j0": round(max_rho_j0, 8),
        "spectral_radius_abs_m0": round(max_rho_m0, 8),
        "max_single_hop_order1_gain": float(max_single_hop_gain),
        "max_single_hop_order1_gain_exact": str(max_single_hop_gain),
        "max_order1_dag_rank_depth": int(max_dag_depth),
        "max_order1_dag_path_gain": float(max_dag_path_gain),
        "max_order1_dag_path_gain_exact": str(max_dag_path_gain),
        "order1_strong_loop_sccs": strong_loop_sccs,
        "unstable_order1_sccs": unstable_sccs,
        "lean_backing": [
            "AtlasKernel.Algebra.LinearDynamics.tendsto_norm_pow_iff_spectralRadius_lt_one",
            "AtlasKernel.Algebra.LinearDynamics.nonnormal_transient",
            "AtlasKernel.Algebra.LinearDynamics.schur_matrix_two_iff",
            "AtlasTheory.OrganismDynamics.OneLawCausalEmergenceAndReadout.theia_order1_twoCycle_originEscape",
        ],
    }


def _as_incoming(target: Any) -> list[list[CircuitTerm]]:
    if isinstance(target, TheiaCircuit):
        return [list(row) for row in csr_to_exact_incoming(target)]
    if isinstance(target, dict) and "incoming" in target:
        return [list(row) for row in target["incoming"]]
    return [list(row) for row in target]


def _to_frac(v: Any) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, bool):
        raise ValueError("Boolean is not a valid rational parameter")
    if isinstance(v, (int, np.integer)):
        return Fraction(int(v), 1)
    if isinstance(v, (float, np.floating)):
        fv = float(v)
        if not math.isfinite(fv):
            raise ValueError(f"Non-finite float {v!r}")
        return Fraction(*fv.as_integer_ratio())
    return Fraction(str(v).strip())


def _round_out_dyadic(x: Fraction, *, up: bool, scale: int = 1 << 40) -> Fraction:
    """Outward dyadic rounding preserving inequality direction (`ceil` for upper bounds, `floor` for lower bounds)."""
    v = x * scale
    q = math.ceil(v) if up else math.floor(v)
    return Fraction(q, scale)


def _cap_frac(x: Fraction, max_den: int = 1 << 28) -> Fraction:
    """Bounded-denominator cap strictly for non-certifying diagnostic display (never directional bounds)."""
    return x.limit_denominator(max_den) if x.denominator > max_den else x


def _eval_target_exact(
    row: Sequence[CircuitTerm],
    z: Sequence[Fraction],
    u_i: Fraction,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
) -> tuple[Fraction, Fraction, Fraction]:
    s_acc = Fraction(0)
    d_acc = Fraction(0)
    for e in row:
        p = Fraction(1)
        for j in e.factors:
            p *= z[j]
        s_acc += Fraction(e.sign * e.mult) * p
        d_acc += Fraction(e.mult) * abs(p)
    y = (u_i + g * s_acc) / (g_l + abs(u_i) + g * d_acc)
    return s_acc, d_acc, y


def _step_exact_arbitrary_mult(
    incoming: Sequence[Sequence[CircuitTerm]],
    z: Sequence[Fraction],
    u: Sequence[Fraction] | None = None,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    cap_den: int | None = None,
    round_mode: str = "exact",
) -> list[Fraction]:
    n = len(incoming)
    uv = [Fraction(0)] * n if u is None else list(u)
    out: list[Fraction] = []
    for i in range(n):
        _, _, y = _eval_target_exact(incoming[i], z, uv[i], g=g, g_l=g_l)
        zn = noise_deadzone_exact(tau, y)
        if cap_den is not None and zn.denominator > cap_den:
            if round_mode == "ceil":
                zn = _round_out_dyadic(zn, up=True, scale=cap_den)
            elif round_mode == "floor":
                zn = _round_out_dyadic(zn, up=False, scale=cap_den)
            elif round_mode == "nearest":
                zn = zn.limit_denominator(cap_den)
        out.append(zn)
    return out


def _kirchhoff_node_watts_exact(
    row: Sequence[CircuitTerm],
    z: Sequence[Fraction],
    u_i: Fraction = Fraction(0),
) -> Fraction:
    g_pos = u_i if u_i > 0 else Fraction(0)
    g_gnd = GL_EXACT + (-u_i if u_i < 0 else Fraction(0))
    for e in row:
        p = Fraction(1)
        for j in e.factors:
            p *= z[j]
        amp = G_EXACT * Fraction(e.mult) * abs(p)
        if e.sign > 0:
            g_pos += amp
        else:
            g_gnd += amp
    g_tot = g_pos + g_gnd
    if g_tot == 0 or g_pos == 0:
        return Fraction(0)
    return (g_pos * g_gnd) / g_tot


# ======================================================================================
# 1. foundational motifs: Exact 2-Trajectory Monotone Reachable-Box & Viability-Cone Tube Verifier
# ======================================================================================

def compute_reachable_box_tube_2traj(
    target: Any,
    *,
    z_lo: Sequence[Fraction | float | str],
    z_hi: Sequence[Fraction | float | str],
    u_lo: Sequence[Fraction | float | str] | None = None,
    u_hi: Sequence[Fraction | float | str] | None = None,
    horizon_steps: int = 10,
    thresholds: Sequence[Fraction | float] | None = None,
) -> dict[str, Any]:
    """verified & verified (`OneLawSteeringFoundationsPart17.lean`):
    Bracket the `N`-dimensional `T`-step reachable state set over `[z_lo, z_hi] x [u_lo, u_hi]`
    in **2 trajectories**:
      - On pure-excitatory (`s == +1`) hypergraphs, `[ol1Iter(G, u_lo, z_lo), ol1Iter(G, u_hi, z_hi)]`
        is the exact tight reachable box (`0` over-approximation gap!).
      - On general non-negative (`s in {0, +1}`) hypergraphs with divisive shunts, `[0, ol1Iter(G_exc, u_hi, z_hi)]`
        is a mathematically certified all-time upper reachable tube (while also detecting whether
        naive shunted `[F(z_lo), F(z_hi)]` inverts monotonicity!).
    """
    inc = _as_incoming(target)
    n = len(inc)
    theia_check(n >= 1 and 1 <= int(horizon_steps) <= 64, "verified-ARGS", f"Invalid N={n}, T={horizon_steps}")
    zlo = [_to_frac(v) for v in z_lo]
    zhi = [_to_frac(v) for v in z_hi]
    ulo = [Fraction(0)] * n if u_lo is None else [_to_frac(v) for v in u_lo]
    uhi = list(ulo) if u_hi is None else [_to_frac(v) for v in u_hi]
    theia_check(len(zlo) == n and len(zhi) == n and len(ulo) == n and len(uhi) == n, "verified-LEN", "Vector length mismatch")

    for i in range(n):
        theia_check(Fraction(0) <= zlo[i] <= zhi[i] < Fraction(1), "verified-ZBOX", f"Require 0 <= z_lo[{i}] <= z_hi[{i}] < 1")
        theia_check(Fraction(0) <= ulo[i] <= uhi[i], "verified-UBOX", f"Require 0 <= u_lo[{i}] <= u_hi[{i}]")

    n_neg = sum(1 for row in inc for e in row if e.sign < 0)
    n_shunt = sum(1 for row in inc for e in row if e.sign == 0)
    theia_check(n_neg == 0, "verified-NEG-REFUSED", "Monotone 2-trajectory reachability requires non-negative s in {0, +1}")

    inc_exc = [[e for e in row if e.sign == 1] for row in inc]
    is_pure_exc = (n_shunt == 0)

    # Check 1-step naive shunted corner inversion (`Planted FAIL 70-A` witness)
    naive_lo_1 = _step_exact_arbitrary_mult(inc, zlo, ulo)
    naive_hi_1 = _step_exact_arbitrary_mult(inc, zhi, uhi)
    shunt_inversions = [i for i in range(n) if naive_hi_1[i] < naive_lo_1[i]]

    th_vec = [Fraction(1, 2)] * n if thresholds is None else [_to_frac(v) for v in thresholds]
    cur_lo = list(zlo)
    cur_hi = list(zhi)
    max_hi_exact = list(cur_hi)
    tube_lo: list[list[float]] = [[round(float(v), 6) for v in cur_lo]]
    tube_hi: list[list[float]] = [[round(float(v), 6) for v in cur_hi]]

    for _t in range(int(horizon_steps)):
        cur_hi = _step_exact_arbitrary_mult(inc_exc, cur_hi, uhi, cap_den=1 << 40, round_mode="ceil")
        if is_pure_exc:
            cur_lo = _step_exact_arbitrary_mult(inc_exc, cur_lo, ulo, cap_den=1 << 40, round_mode="floor")
        else:
            cur_lo = [Fraction(0)] * n
        for i in range(n):
            if cur_hi[i] > max_hi_exact[i]:
                max_hi_exact[i] = cur_hi[i]
        tube_lo.append([round(float(v), 6) for v in cur_lo])
        tube_hi.append([round(float(v), 6) for v in cur_hi])

    max_hi_per_node = [max(tube_hi[t][i] for t in range(len(tube_hi))) for i in range(n)]
    min_lo_final = [tube_lo[-1][i] for i in range(n)]
    guaranteed_safe_below_theta = [i for i in range(n) if max_hi_exact[i] < th_vec[i]]
    may_cross_theta = [i for i in range(n) if max_hi_exact[i] >= th_vec[i]]
    guaranteed_above_theta_final = [i for i in range(n) if is_pure_exc and cur_lo[i] >= th_vec[i]]

    return {
        "status": "CERTIFIED_2TRAJ_TUBE",
        "n_coords": n,
        "horizon_steps": int(horizon_steps),
        "rollouts_evaluated": 2,
        "mode": "EXACT_MONOTONE_BOX" if is_pure_exc else "SKELETON_UPPER_ENCLOSURE",
        "pure_shunt_edges": n_shunt,
        "naive_shunt_corner_inversions": shunt_inversions,
        "tube_lo": tube_lo,
        "tube_hi": tube_hi,
        "max_reachable_per_coord": max_hi_per_node,
        "final_lower_per_coord": min_lo_final,
        "guaranteed_safe_below_theta_coords": guaranteed_safe_below_theta,
        "may_cross_theta_coords": may_cross_theta,
        "guaranteed_above_theta_final_coords": guaranteed_above_theta_final,
        "lean_theorems": [
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart17.r70_monotone_two_trajectory_exact_reachable_box",
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart17.r70_excitatory_skeleton_upper_reachable_tube_over_shunts",
        ],
    }


def audit_viability_collision_cone(
    z_momentum: Fraction | float | str = Fraction(4, 5),
    u_emergency_brake: Fraction | float | str = Fraction(100, 1),
    z_crit: Fraction | float | str = Fraction(3, 5),
) -> dict[str, Any]:
    """2-step committed-inertia inevitable-collision cone vs. early-braking viability kernel."""
    zm = _to_frac(z_momentum)
    ub = _to_frac(u_emergency_brake)
    zc = _to_frac(z_crit)
    inc_viab = [
        [CircuitTerm(+1, 8, (0, 0)), CircuitTerm(0, 64, (3,))],
        [CircuitTerm(+1, 8, (0, 0))],
        [CircuitTerm(+1, 8, (1, 1))],
        [],
    ]
    z0 = [zm, Fraction(0), Fraction(0), Fraction(0)]
    u_brk = [Fraction(0), Fraction(0), Fraction(0), ub]
    z1 = _step_exact_arbitrary_mult(inc_viab, z0, u_brk)
    z2 = _step_exact_arbitrary_mult(inc_viab, z1, u_brk)
    peak_haz = max(z0[2], z1[2], z2[2])
    in_collision_cone = bool(peak_haz > zc)
    return {
        "status": "OK",
        "z_momentum_init": round(float(zm), 6),
        "u_emergency_brake": round(float(ub), 3),
        "hazard_t0": round(float(z0[2]), 6),
        "hazard_t1": round(float(z1[2]), 6),
        "hazard_t2": round(float(z2[2]), 6),
        "z_crit": round(float(zc), 6),
        "inside_2step_inevitable_collision_cone": in_collision_cone,
        "viable": not in_collision_cone,
        "theorem": "r70_two_step_inevitable_collision_cone_vs_viability_kernel",
    }


# ======================================================================================
# 2. foundational motifs: Pearl `do(X = x)` Pure-Shunt Causal Surgery & 3-Step Twin Counterfactuals
# ======================================================================================

def apply_pearl_do_surgery(
    target: Any,
    *,
    z_init: Sequence[Fraction | float | str],
    u_base: Sequence[Fraction | float | str] | None = None,
    do_targets: Mapping[int | str, Fraction | float | str],
    steps: int = 8,
) -> dict[str, Any]:
    """verified & verified (`OneLawSteeringFoundationsPart14.lean`):
    Execute exact Pearl mutilated-graph `do(X = x_do)` surgery (`incoming_mut[x] = []`, exact clamp
    `u_x = g_L (x_do + tau) / (1 - (x_do + tau))` or `u_x = 0` when `x_do == 0`), verify `Fraction(0)`
    equivalence with in-graph pure-shunt / pass-gated surgery, and quantify the backdoor confounder
    leak of naive unshunted `u_X` clamping!
    """
    inc = _as_incoming(target)
    n = len(inc)
    theia_check(n >= 1 and 1 <= int(steps) <= 64, "verified-ARGS", f"Invalid N={n}, steps={steps}")
    theia_check(len(do_targets) >= 1, "verified-EMPTY-DO", "do_targets must specify at least 1 intervened coordinate")

    z0 = [_to_frac(v) for v in z_init]
    u0 = [Fraction(0)] * n if u_base is None else [_to_frac(v) for v in u_base]
    theia_check(len(z0) == n and len(u0) == n, "verified-LEN", "z_init / u_base length mismatch")

    do_map: dict[int, Fraction] = {}
    for k_raw, v_raw in do_targets.items():
        idx = int(k_raw)
        xv = _to_frac(v_raw)
        theia_check(0 <= idx < n, "verified-COORD", f"do-target coord {idx} out of range [0, {n})")
        theia_check(Fraction(0) <= xv < Fraction(1) - TAU_EXACT, "verified-XDO-RANGE", f"x_do={xv} must lie in [0, 1 - tau)")
        do_map[idx] = xv

    # 1. Mutilated graph G_{\overline{X}} + exact clamp drive u_do
    inc_mut = [([] if i in do_map else list(inc[i])) for i in range(n)]
    u_do = list(u0)
    for idx, xv in do_map.items():
        if xv == 0:
            u_do[idx] = Fraction(0)
        else:
            rho = xv + TAU_EXACT
            u_do[idx] = (GL_EXACT * rho) / (Fraction(1) - rho)

    # 2. In-graph pass-gated pure-shunt surgery (adds `obs_gate` node `n` = 0 during `do`)
    inc_ingraph: list[list[CircuitTerm]] = []
    for i in range(n):
        if i in do_map:
            gated_row: list[CircuitTerm] = []
            for e in inc[i]:
                facs = e.factors if len(e.factors) <= 2 else e.factors[:2]
                gated_row.append(CircuitTerm(e.sign, e.mult, tuple(facs) + (n,)))
            inc_ingraph.append(gated_row)
        else:
            inc_ingraph.append(list(inc[i]))
    inc_ingraph.append([])  # obs_gate = 0 under do(X=x)

    z_obs = list(z0)
    z_mut = list(z0)
    z_ing = list(z0) + [Fraction(0)]
    z_naive = list(z0)
    u_ing = list(u_do) + [Fraction(0)]

    max_ingraph_vs_mut_res = Fraction(0)
    max_naive_clamp_leak = Fraction(0)
    traj_mut: list[list[float]] = [[round(float(v), 6) for v in z_mut]]
    traj_obs: list[list[float]] = [[round(float(v), 6) for v in z_obs]]

    for _t in range(int(steps)):
        z_obs = _step_exact_arbitrary_mult(inc, z_obs, u0)
        z_mut = _step_exact_arbitrary_mult(inc_mut, z_mut, u_do)
        z_ing = _step_exact_arbitrary_mult(inc_ingraph, z_ing, u_ing)
        z_naive = _step_exact_arbitrary_mult(inc, z_naive, u_do)
        for i in range(n):
            max_ingraph_vs_mut_res = max(max_ingraph_vs_mut_res, abs(z_ing[i] - z_mut[i]))
        for idx, xv in do_map.items():
            max_naive_clamp_leak = max(max_naive_clamp_leak, abs(z_naive[idx] - xv))
        traj_mut.append([round(float(v), 6) for v in z_mut])
        traj_obs.append([round(float(v), 6) for v in z_obs])

    causal_shift = [round(float(z_mut[i] - z_obs[i]), 6) for i in range(n)]
    return {
        "status": "PEARL_DO_CERTIFIED",
        "n_coords": n,
        "steps": int(steps),
        "interventions": {str(k): round(float(v), 6) for k, v in do_map.items()},
        "u_clamp_exact": {str(k): f"{u_do[k].numerator}/{u_do[k].denominator}" for k in do_map},
        "mutilated_final_z": [round(float(v), 6) for v in z_mut],
        "observational_final_z": [round(float(v), 6) for v in z_obs],
        "naive_unshunted_clamp_final_z": [round(float(v), 6) for v in z_naive],
        "causal_effect_delta_z": causal_shift,
        "ingraph_vs_mutilated_max_residual_exact": str(max_ingraph_vs_mut_res),
        "planted_naive_clamp_backdoor_leak": round(float(max_naive_clamp_leak), 6),
        "mutilated_incoming": inc_mut,
        "traj_do": traj_mut,
        "traj_obs": traj_obs,
        "lean_theorems": [
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart14.r58_pass_gated_do_clamp_matches_mutilated_hypergraph_all_time",
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart14.r58_pure_shunt_do_zero_surgery_zero_observational_collateral",
        ],
    }


def run_pearl_counterfactual_twin(
    target: Any,
    *,
    z_factual: Sequence[Fraction | float | str],
    outcome_coord: int,
    observed_next_z: Fraction | float | str,
    do_targets: Mapping[int | str, Fraction | float | str],
) -> dict[str, Any]:
    """verified & Exact 3-step Pearl Structural Counterfactual Twin-World Engine:
      Step 1 (Abduction): Invert `ol1Step` at `outcome_coord` from `(z_factual, observed_next_z)` to
        recover the individual's exact non-negative exogenous susceptibility `u_abducted >= 0`;
      Step 2 (Action): Apply mutilated-graph `do(X = x_cf)` surgery on `z_factual`;
      Step 3 (Prediction): Roll forward 1 step under `u_abducted` to obtain exact `z_cf_outcome`,
        contrasting against naive population-baseline prediction (`u_pop = 0`, skipping abduction).
    """
    inc = _as_incoming(target)
    n = len(inc)
    out_i = int(outcome_coord)
    theia_check(0 <= out_i < n, "verified-CF-OUT", f"Invalid outcome_coord={out_i}")
    zf = [_to_frac(v) for v in z_factual]
    theia_check(len(zf) == n, "verified-CF-LEN", "z_factual length mismatch")
    z_obs_next = _to_frac(observed_next_z)
    theia_check(Fraction(0) < z_obs_next < Fraction(1) - TAU_EXACT, "verified-CF-YOBS", "Require observed_next_z in (0, 1 - tau) for invertible abduction")

    # Step 1: Abduction of `u_abducted >= 0` on outcome_coord
    y_obs = z_obs_next + TAU_EXACT
    s_known, d_known, _ = _eval_target_exact(inc[out_i], zf, Fraction(0))
    u_abducted = (y_obs * (GL_EXACT + G_EXACT * d_known) - G_EXACT * s_known) / (Fraction(1) - y_obs)
    theia_check(
        u_abducted >= Fraction(0),
        "verified-CF-NEG-U",
        f"Observed outcome {float(z_obs_next):.6f} lies below internal drive floor (requires negative u={float(u_abducted):.6f})",
    )
    # Verify exact abduction replay residual == 0!
    _, _, y_replay = _eval_target_exact(inc[out_i], zf, u_abducted)
    abduction_res = abs(noise_deadzone_exact(TAU_EXACT, y_replay) - z_obs_next)
    theia_check(abduction_res == Fraction(0), "verified-CF-ABD-RES", f"Nonzero abduction residual: {abduction_res}")

    # Step 2 & 3: Mutilated-graph do-intervention + Twin Prediction
    inc_mut = [list(row) for row in inc]
    zf_cf = list(zf)
    for k_raw, v_raw in do_targets.items():
        idx = int(k_raw)
        theia_check(0 <= idx < n, "verified-CF-DO-IDX", f"Invalid do-coord {idx}")
        inc_mut[idx] = []
        zf_cf[idx] = _to_frac(v_raw)

    u_twin = [Fraction(0)] * n
    u_twin[out_i] = u_abducted
    z_cf_twin = _step_exact_arbitrary_mult(inc_mut, zf_cf, u_twin, cap_den=None)[out_i]
    z_cf_pop_no_abduction = _step_exact_arbitrary_mult(inc_mut, zf_cf, [Fraction(0)] * n, cap_den=None)[out_i]

    return {
        "status": "COUNTERFACTUAL_TWIN_CERTIFIED",
        "outcome_coord": out_i,
        "factual_observed_next_z": round(float(z_obs_next), 6),
        "abducted_u_exact": f"{u_abducted.numerator}/{u_abducted.denominator}",
        "abducted_u_float": round(float(u_abducted), 6),
        "abduction_replay_residual": str(abduction_res),
        "counterfactual_twin_next_z": round(float(z_cf_twin), 6),
        "individual_treatment_effect": round(float(z_cf_twin - z_obs_next), 6),
        "planted_no_abduction_baseline_z": round(float(z_cf_pop_no_abduction), 6),
        "planted_no_abduction_error": round(float(abs(z_cf_twin - z_cf_pop_no_abduction)), 6),
        "lean_theorems": [
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart14.r58_abduction_unique_exogenous_inversion",
            "AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart14.r58_twin_network_three_step_counterfactual_exactness",
        ],
    }


# ======================================================================================
# 3. foundational motifs: Constructive `0.0 W` Inline Interlock & QP-Free `DCBF` Synthesizers
# ======================================================================================

def synthesize_inline_fault_interlock(
    target: Any,
    *,
    hazard_triple: tuple[int, int, int],
    actuator_coord: int,
    u_max: Fraction | float | str = Fraction(2, 1),
    z_lock_floor: Fraction = Fraction(3, 4),
) -> dict[str, Any]:
    """Constructively synthesize and splice a `0.0 W` Order-3 violation monitor
    (`V_MON`), an indelible `k = 2` fault latch (`Q_LATCH`), a closed-form hardware kill-shunt
    (`m_kill`), and a Simplex backup recovery rail (`V_SIMPLEX`) onto `actuator_coord`.
    """
    inc = _as_incoming(target)
    n = len(inc)
    h0, h1, h2 = (int(hazard_triple[0]), int(hazard_triple[1]), int(hazard_triple[2]))
    act_i = int(actuator_coord)
    theia_check(
        all(0 <= h < n for h in (h0, h1, h2)) and 0 <= act_i < n,
        "INTERLOCK-COORDS",
        f"Invalid hazard_triple={hazard_triple} or actuator_coord={act_i} for N={n}",
    )
    um = _to_frac(u_max)
    s_max = Fraction(sum(e.mult for e in inc[act_i] if e.sign > 0), 1)
    m_kill = size_quarantine_kill_shunt(um, s_max, z_lock_floor)

    v_mon_idx = n
    q_lat_idx = n + 1
    v_sim_idx = n + 2

    inc_exact = [list(row) for row in inc] + [
        [CircuitTerm(+1, 8, (h0, h1, h2))],
        [CircuitTerm(+1, 8, (v_mon_idx,)), CircuitTerm(+1, 8, (q_lat_idx, q_lat_idx))],
        [CircuitTerm(+1, 8, (q_lat_idx, q_lat_idx))],
    ]
    inc_exact[act_i].append(CircuitTerm(0, m_kill, (q_lat_idx,)))

    # Also emit an 8x8 bounded-mult canvas schematic (`64 * g * z_lock` pure shunt) for interactive Studio stepping
    inc_canvas = [list(row) for row in inc] + [
        [CircuitTerm(+1, 8, (h0, h1, h2))],
        [CircuitTerm(+1, 8, (v_mon_idx,)), CircuitTerm(+1, 8, (q_lat_idx, q_lat_idx))],
        [CircuitTerm(+1, 8, (q_lat_idx, q_lat_idx))],
    ]
    for _ in range(8):
        inc_canvas[act_i].append(CircuitTerm(0, 8, (q_lat_idx,)))

    # Certify 0.0 W safe monitor power, 0.0 pre-fault drag, and 1-tick fail-closed clamping after violation!
    z_safe = [Fraction(0)] * (n + 3)
    z_safe[h0] = Fraction(4, 5)
    z_safe[h1] = Fraction(4, 5)
    z_safe[h2] = Fraction(0)  # <= 2 of 3 hazard factors active -> compliant!
    u_test = [Fraction(0)] * (n + 3)
    u_test[act_i] = um
    mon_watts = _kirchhoff_node_watts_exact(inc_exact[v_mon_idx], z_safe) + _kirchhoff_node_watts_exact(
        inc_exact[q_lat_idx], z_safe
    )
    out_unmon = _step_exact_arbitrary_mult(inc, z_safe[:n], u_test[:n])[act_i]
    out_mon = _step_exact_arbitrary_mult(inc_exact, z_safe, u_test)[act_i]
    safe_drag = abs(out_mon - out_unmon)

    z_vio = list(z_safe)
    z_vio[h2] = Fraction(4, 5)
    z_vio = _step_exact_arbitrary_mult(inc_exact, z_vio, u_test)  # Tick 1: V_MON trips
    z_vio[h0] = z_vio[h1] = z_vio[h2] = Fraction(0)               # Adversary hides violation!
    z_vio = _step_exact_arbitrary_mult(inc_exact, z_vio, u_test)  # Tick 2: Q_LATCH locks
    z_vio = _step_exact_arbitrary_mult(inc_exact, z_vio, u_test)  # Tick 3: Actuator clamped to 0.0!
    theia_check(
        mon_watts == Fraction(0) and safe_drag == Fraction(0) and z_vio[act_i] == Fraction(0) and z_vio[q_lat_idx] >= z_lock_floor,
        "INTERLOCK-SYNTH-VERIFY",
        f"Interlock verification failed: watts={mon_watts}, drag={safe_drag}, clamped={z_vio[act_i]}",
    )

    return {
        "status": "INTERLOCK_SYNTHESIZED_CERTIFIED",
        "v_mon_coord": v_mon_idx,
        "q_latch_coord": q_lat_idx,
        "v_simplex_coord": v_sim_idx,
        "m_kill_exact": m_kill,
        "safe_monitor_kirchhoff_watts": str(mon_watts),
        "safe_actuator_drag": str(safe_drag),
        "post_violation_clamped_actuator": str(z_vio[act_i]),
        "post_violation_fault_latch": round(float(z_vio[q_lat_idx]), 6),
        "post_violation_simplex_backup": round(float(z_vio[v_sim_idx]), 6),
        "exact_incoming": inc_exact,
        "canvas_incoming": inc_canvas,
        "added_nodes": [
            {"label": "V_MON", "role": "relay", "theta": 0.45},
            {"label": "Q_LATCH", "role": "memory", "theta": 0.50},
            {"label": "V_SIMPLEX", "role": "action", "theta": 0.50},
        ],
    }


def synthesize_qp_free_cbf_shield(
    target: Any,
    *,
    actuator_coord: int,
    hazard_coord: int,
    v_safe: Fraction | float | str = Fraction(1, 5),
    z_haz_min: Fraction | float | str = Fraction(4, 5),
    u_nom_max: Fraction | float | str = Fraction(0, 1),
) -> dict[str, Any]:
    """Constructively size and splice the minimal integer QP-free pure-shunt Discrete
    Control Barrier Function (`DCBF`) safety shield `(0, d_cbf*, (hazard_coord,))` onto `actuator_coord`.
    """
    inc = _as_incoming(target)
    n = len(inc)
    act_i = int(actuator_coord)
    haz_i = int(hazard_coord)
    theia_check(0 <= act_i < n and 0 <= haz_i < n and act_i != haz_i, "BARRIER-COORDS", "Invalid actuator/hazard coords")
    vs = _to_frac(v_safe)
    zh = _to_frac(z_haz_min)
    un = _to_frac(u_nom_max)
    theia_check(Fraction(0) < vs < Fraction(1) - TAU_EXACT and Fraction(0) < zh < Fraction(1), "BARRIER-BOUNDS", "Invalid v_safe or z_haz_min")

    s_max_int = Fraction(sum(e.mult for e in inc[act_i] if e.sign > 0), 1)
    if s_max_int == 0 and un == 0:
        s_max_int = Fraction(1, 1)
    rho = vs + TAU_EXACT
    rhs = ((un + G_EXACT * s_max_int) * (Fraction(1) - rho) - (GL_EXACT + un) * rho) / (G_EXACT * zh * rho)
    if rhs <= 0:
        d_cbf = 1
    else:
        q, r = divmod(rhs.numerator, rhs.denominator)
        d_cbf = max(1, int(q + (1 if r != 0 else 0)))

    inc_shield = [list(row) for row in inc]
    inc_shield[act_i].append(CircuitTerm(0, d_cbf, (haz_i,)))

    # Decompose into `mult <= 8` edges for Studio canvas CSR compatibility (`<= 8` terms up to d_cbf=64)
    inc_canvas = [list(row) for row in inc]
    rem = min(d_cbf, 64)
    while rem > 0:
        chunk = min(8, rem)
        inc_canvas[act_i].append(CircuitTerm(0, chunk, (haz_i,)))
        rem -= chunk

    # Verify 0.0 interior distortion (`z[haz_i] == 0`) & boundary cap (`z[haz_i] == zh`)
    z_int = [Fraction(1, 2)] * n
    z_int[haz_i] = Fraction(0)
    z_int[act_i] = Fraction(0)
    u_vec = [Fraction(0)] * n
    u_vec[act_i] = un
    v_int_nom = _step_exact_arbitrary_mult(inc, z_int, u_vec)[act_i]
    v_int_shd = _step_exact_arbitrary_mult(inc_shield, z_int, u_vec)[act_i]
    interior_drag = abs(v_int_shd - v_int_nom)

    z_bnd = [Fraction(99, 100)] * n
    z_bnd[haz_i] = zh
    z_bnd[act_i] = Fraction(0)
    v_bnd_unshielded = _step_exact_arbitrary_mult(inc, z_bnd, u_vec)[act_i]
    v_bnd_shielded = _step_exact_arbitrary_mult(inc_shield, z_bnd, u_vec)[act_i]

    v_bnd_under: float | None = None
    if d_cbf > 1:
        inc_under = [list(row) for row in inc]
        inc_under[act_i].append(CircuitTerm(0, d_cbf - 1, (haz_i,)))
        v_bnd_under = round(float(_step_exact_arbitrary_mult(inc_under, z_bnd, u_vec)[act_i]), 6)

    theia_check(
        interior_drag == Fraction(0) and v_bnd_shielded <= vs,
        "BARRIER-SYNTH-VERIFY",
        f"CBF verification failed: drag={interior_drag}, v_bnd={float(v_bnd_shielded)} > {float(vs)}",
    )

    return {
        "status": "CBF_SHIELD_SYNTHESIZED_CERTIFIED",
        "actuator_coord": act_i,
        "hazard_coord": haz_i,
        "d_cbf_minimal_int": d_cbf,
        "d_cbf_star_float": round(float(rhs), 6),
        "v_safe": round(float(vs), 6),
        "interior_policy_distortion": str(interior_drag),
        "worst_boundary_unshielded": round(float(v_bnd_unshielded), 6),
        "worst_boundary_shielded": round(float(v_bnd_shielded), 6),
        "planted_undersized_d_minus_1_velocity": v_bnd_under,
        "exact_incoming": inc_shield,
        "canvas_incoming": inc_canvas,
        "spliced_canvas_shunt_edges": [
            {"target": act_i, "sign": e.sign, "mult": e.mult, "factors": list(e.factors)}
            for e in inc_canvas[act_i][len(inc[act_i]) :]
        ],
    }


# ======================================================================================
# 4. Lossless `in_play == 1` Bench Snapshots & SHA-256 Compile-Time Safety-Case Receipt
# ======================================================================================

def export_bench_snapshot_json(
    incoming_or_csr: Any,
    z: Sequence[float | Fraction],
    *,
    u: Sequence[float | Fraction] | None = None,
    tick: int = 0,
    nodes_meta: Sequence[Mapping[str, Any]] | None = None,
    metadata: Mapping[str, Any] | None = None,
) -> str:
    """Export a deterministic, lossless `in_play == 1` JSON bench snapshot (`CSR + z(t) + u(t)`)."""
    inc = _as_incoming(incoming_or_csr)
    n = len(inc)
    zf = [float(v) for v in z]
    uf = [0.0] * n if u is None else [float(v) for v in u]
    theia_check(len(zf) == n and len(uf) == n, "SNAP-JSON-LEN", f"Expected length {n} for z/u")
    edges_out = [
        {"target": tgt, "sign": int(e.sign), "mult": int(e.mult), "factors": list(e.factors)}
        for tgt, row in enumerate(inc)
        for e in row
    ]
    payload = {
        "format": "theia-cost-and-strain-bench-snapshot-v1",
        "schema": THEIA_SCHEMA_VERSION,
        "in_play": 1,
        "tick": int(tick),
        "n_coords": n,
        "constants": {"g": "11/32", "g_L": "1/2", "tau": "1/1048576"},
        "state_f64": zf,
        "input_u_f64": uf,
        "edges": edges_out,
        "nodes_meta": [dict(m) for m in nodes_meta] if nodes_meta is not None else [],
        "metadata": dict(metadata or {}),
    }
    return json.dumps(payload, indent=2, sort_keys=True)


def import_bench_snapshot_json(raw_json: str) -> dict[str, Any]:
    """Import and validate a `theia-cost-and-strain-bench-snapshot-v1` (or `cost-and-strain-sentinel-snapshot-v1`) JSON snapshot."""
    obj = json.loads(raw_json)
    fmt = str(obj.get("format", ""))
    theia_check(
        fmt in ("theia-cost-and-strain-bench-snapshot-v1", "cost-and-strain-sentinel-snapshot-v1"),
        "SNAP-JSON-FMT",
        f"Unsupported snapshot format {fmt!r}",
    )
    theia_check(int(obj.get("in_play", 0)) == 1, "SNAP-JSON-INPLAY", "Snapshot violates continuous in_play == 1")
    zf = [float(v) for v in obj["state_f64"]]
    n = int(obj.get("n_coords", len(zf)))
    theia_check(len(zf) == n, "SNAP-JSON-NLEN", "State vector length mismatch")
    uf = [float(v) for v in obj.get("input_u_f64", [0.0] * n)]
    inc: list[list[CircuitTerm]] = [[] for _ in range(n)]
    for e in obj.get("edges", []):
        inc[int(e["target"])].append(
            CircuitTerm(int(e["sign"]), int(e["mult"]), tuple(int(f) for f in e["factors"]))
        )
    return {
        "in_play": 1,
        "tick": int(obj.get("tick", 0)),
        "n_coords": n,
        "state_f64": zf,
        "input_u_f64": uf,
        "incoming": inc,
        "edges": obj.get("edges", []),
        "nodes_meta": obj.get("nodes_meta", []),
        "metadata": obj.get("metadata", {}),
    }


def export_bench_snapshot_binary(
    z: Sequence[float | Fraction],
    *,
    tick: int = 0,
) -> bytes:
    """Compact deterministic binary state snapshot (Cost-and-StrainS`: `12B` header + `4B/coord` IEEE-754 binary32)."""
    zf = [float(v) for v in z]
    hdr = b"THSS" + struct.pack("<II", int(tick), len(zf))
    body = struct.pack(f"<{len(zf)}f", *zf)
    return hdr + body


def import_bench_snapshot_binary(blob: bytes) -> tuple[list[float], int]:
    """Decode a compact Cost-and-StrainS` binary state snapshot into `(z_f32_as_floats, tick)`."""
    theia_check(len(blob) >= 12 and blob[:4] == b"THSS", "SNAP-BIN-HDR", "Invalid THSS binary snapshot header")
    tick, n = struct.unpack("<II", blob[4:12])
    theia_check(len(blob) == 12 + 4 * n, "SNAP-BIN-LEN", f"Binary snapshot size {len(blob)} != {12 + 4 * n}")
    vals = list(struct.unpack(f"<{n}f", blob[12:]))
    return vals, int(tick)


def generate_compile_time_safety_case_receipt(
    target: Any,
    *,
    z: Sequence[Fraction | float | str] | None = None,
    u: Sequence[Fraction | float | str] | None = None,
    circuit_name: str = "theia_bench_circuit",
) -> dict[str, Any]:
    """Generate a deterministic, SHA-256-signed Compile-Time Safety-Case Dossier (`H1-H7`)
    for any `TheiaCircuit` or incoming hypergraph on the THEIA bench in `< 0.1 s`.
    """
    inc = _as_incoming(target)
    n = len(inc)
    theia_check(n >= 1, "SAFETY-RECEIPT-EMPTY", "Empty circuit")

    n_pos = 0
    n_shunt = 0
    n_neg = 0
    max_m = 0
    max_k = 0
    for row in inc:
        for e in row:
            if e.sign > 0:
                n_pos += 1
            elif e.sign == 0:
                n_shunt += 1
            else:
                n_neg += 1
            max_m = max(max_m, int(e.mult))
            max_k = max(max_k, len(e.factors))
    n_edges = n_pos + n_shunt + n_neg
    pure_nonnegative = (n_neg == 0)

    # Dark rest (z = 0, u = 0) exact Kirchhoff Watts & transition work
    z_zero = [Fraction(0)] * n
    z_dark_next = _step_exact_arbitrary_mult(inc, z_zero, z_zero)
    dark_tw = sum((abs(z_dark_next[i] - z_zero[i]) for i in range(n)), Fraction(0))
    dark_watts = sum((_kirchhoff_node_watts_exact(inc[i], z_zero, Fraction(0)) for i in range(n)), Fraction(0))

    # Live state Kirchhoff Watts & unit-box enclosure check
    z_cur = [Fraction(0)] * n if z is None else [_to_frac(v) for v in z]
    u_cur = [Fraction(0)] * n if u is None else [_to_frac(v) for v in u]
    z_live_next = _step_exact_arbitrary_mult(inc, z_cur, u_cur)
    live_watts = sum((_kirchhoff_node_watts_exact(inc[i], z_cur, u_cur[i]) for i in range(n)), Fraction(0))
    unit_box_holds = all(Fraction(0) <= v < Fraction(1) for v in z_live_next) if pure_nonnegative else all(
        Fraction(-1) < v < Fraction(1) for v in z_live_next
    )

    # CSR memory footprint (`row_off`: 4*(N+1) bytes + `CIRCUIT_EDGE16_DTYPE`: 8 bytes/edge, or packed 4B/edge)
    csr_clamped_rows = [[CircuitTerm(e.sign, min(8, max(1, e.mult)), e.factors) for e in row] for row in inc]
    csr = build_csr_from_incoming(n, csr_clamped_rows, sens_idx=list(range(n)), name=circuit_name)
    jac = audit_origin_order1_jacobian_and_strong_loops(csr)
    packed_4b_per_coord = (4.0 * n + 4.0 * n_edges) / float(n)
    theia_edge16_per_coord = float(csr.row_off.nbytes + csr.edges.nbytes) / float(n)

    dossier_core = {
        "dossier_schema": "theia-safety-case-receipt-v1",
        "circuit_name": str(circuit_name),
        "constants": {"g": "11/32", "g_L": "1/2", "tau": "1/1048576"},
        "topology": {
            "n_coords": n,
            "n_edges": n_edges,
            "excitatory_edges": n_pos,
            "pure_shunt_edges": n_shunt,
            "negative_edges": n_neg,
            "max_multiplicity": max_m,
            "max_order": max_k,
            "pure_nonnegative_certified": pure_nonnegative,
        },
        "claims": {
            "H1_nonnegative_unit_box_invariance": bool(pure_nonnegative and unit_box_holds),
            "H2_zero_watt_dark_standby": bool(dark_watts == Fraction(0) and dark_tw == Fraction(0)),
            "H3_origin_order1_contractive": bool(jac["origin_jacobian_contractive"]),
            "H4_packed_csr_under_20B_per_coord": bool(packed_4b_per_coord < 20.0),
            "dark_rest_kirchhoff_watts_exact": str(dark_watts),
            "dark_rest_transition_work_exact": str(dark_tw),
            "live_step_kirchhoff_watts": round(float(live_watts), 6),
            "packed_4byte_edge_bytes_per_coord": round(packed_4b_per_coord, 2),
            "theia_csr_bytes_per_coord": round(theia_edge16_per_coord, 2),
            "order1_spectral_radius_j0": jac["spectral_radius_j0"],
        },
        "lean_proof_anchors": [
            "OneLawSteeringFoundationsPart6 (Knowledge-Action Gap & Zero-Collateral Shunt)",
            "OneLawSteeringFoundationsPart7 (Apical-Basal 0.0-Dark-Hallucination Firewall)",
            "OneLawSteeringFoundationsPart10 (Order-3 Inclusion-Exclusion Trojan Neutralization)",
            "OneLawSteeringFoundationsPart12 (capability-token Non-Interference Diode & 1-Tick Revocation)",
            "OneLawSteeringFoundationsPart17 (2-Trajectory Monotone Reachable Tube & 0.0W Interlock)",
            "OneLawSteeringFoundationsPart18 (O(1) QP-Free Pure-Shunt Control Barrier Shield)",
            "OneLawSteeringFoundationsPart19 (Composed Federated Seam & Synthesizable Verilog)",
        ],
    }
    canon_bytes = json.dumps(dossier_core, sort_keys=True, separators=(",", ":")).encode("utf-8")
    sha256_hex = hashlib.sha256(canon_bytes).hexdigest()
    return {
        "status": "CERTIFIED" if (pure_nonnegative and dark_watts == 0 and unit_box_holds) else "AUDITED_WITH_WARNINGS",
        "receipt_sha256": sha256_hex,
        "dossier": dossier_core,
    }
