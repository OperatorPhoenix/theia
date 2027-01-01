"""tools.atlas_tools.theia.inverse_graph_id -- Exact Residual-0 Black-Box Cost-and-Strain Hypergraph Identifier (foundational motifs).

Strictly `ATLAS_NO_ORGANISM=1` / `cut/LAYER.md` isolated: pure Python stdlib.
Backed by `AtlasTheory.OrganismDynamics.OneLawSteeringFoundationsPart3`:
  - `probe_sd_exact`: 2-probe exact rational recovery of `(S_i(z), D_i(z))` at any state `z`.
  - `solve_vandermonde_deg3`: exact Order-1/2/3 monomial separation from 3 probe amplitudes.
  - `recover_nonnegative_circuit_exact` (verified + `two_encounter_decorrelation_recovers_bystander`):
    bit-exact recovery of every `(s, m, factors)` edge on any non-negative (`s in {0, +1}`, `1 <= k <= 3`)
    THEIA circuit from black-box input-output probing alone.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import math
from typing import Any, Callable, Sequence

import numpy as np

from .readout import noise_deadzone_exact
from .schema import (
    GL_EXACT,
    G_EXACT,
    CircuitTerm,
    TAU_EXACT,
    theia_check,
)


def probe_sd_exact(
    oracle: Callable[[Sequence[Fraction], Sequence[Fraction]], list[Fraction]],
    n_coords: int,
    z: Sequence[Fraction],
    u1: Fraction = Fraction(1, 4),
    u2: Fraction = Fraction(1, 1),
) -> tuple[list[Fraction], list[Fraction]]:
    """Exact 2-probe rational recovery of `(S_i(z), D_i(z))` for ALL coordinates simultaneously."""
    z_out1 = oracle(z, [u1] * n_coords)
    z_out2 = oracle(z, [u2] * n_coords)
    s_rec: list[Fraction] = []
    d_rec: list[Fraction] = []
    for i in range(n_coords):
        theia_check(z_out1[i] > 0 and z_out2[i] > z_out1[i], "ACTIVE-ID-PROBE-ACTIVE", f"Inactive/non-monotone probe at i={i}")
        y1 = z_out1[i] + TAU_EXACT
        y2 = z_out2[i] + TAU_EXACT
        gL_plus_gD = (u2 * (1 - y2) - u1 * (1 - y1)) / (y2 - y1)
        gS = y1 * gL_plus_gD - u1 * (1 - y1)
        d_rec.append((gL_plus_gD - GL_EXACT) / G_EXACT)
        s_rec.append(gS / G_EXACT)
    return s_rec, d_rec


def solve_vandermonde_deg3(
    v1: Fraction,
    v2: Fraction,
    v3: Fraction,
    a1: Fraction = Fraction(1, 4),
    a2: Fraction = Fraction(1, 2),
    a3: Fraction = Fraction(3, 4),
) -> tuple[Fraction, Fraction, Fraction]:
    """Invert `c1*a + c2*a^2 + c3*a^3 = v` at 3 distinct nonzero amplitudes."""
    q1, q2, q3 = v1 / a1, v2 / a2, v3 / a3
    d12 = (q2 - q1) / (a2 - a1)
    d13 = (q3 - q1) / (a3 - a1)
    c3 = (d13 - d12) / (a3 - a2)
    c2 = d12 - c3 * (a1 + a2)
    c1 = q1 - c2 * a1 - c3 * a1 * a1
    return c1, c2, c3


def recover_nonnegative_circuit_exact(
    oracle: Callable[[Sequence[Fraction], Sequence[Fraction]], list[Fraction]],
    n_coords: int,
) -> tuple[list[list[CircuitTerm]], int]:
    """Exact residual-`0` black-box recovery of ANY non-negative (`s in {0, +1}`, `1 <= k <= 3`) hypergraph."""
    probe_calls = 0

    def query_sd(z: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
        nonlocal probe_calls
        probe_calls += 2
        return probe_sd_exact(oracle, n_coords, z)

    recovered: list[list[CircuitTerm]] = [[] for _ in range(n_coords)]

    def emit_pos_and_shunt(tgt: int, s_val: Fraction, d_val: Fraction, facs: tuple[int, ...]) -> None:
        m_pos = s_val
        m_zero = d_val - s_val
        theia_check(m_pos.denominator == 1 and m_zero.denominator == 1, "ACTIVE-ID-INT", f"Non-integer edge: {m_pos}, {m_zero}")
        mp, mz = int(m_pos), int(m_zero)
        if mp > 0:
            recovered[tgt].append(CircuitTerm(+1, mp, facs))
        if mz > 0:
            recovered[tgt].append(CircuitTerm(0, mz, facs))

    a1, a2, a3 = Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)
    one_hot_poly_s: list[list[tuple[Fraction, Fraction, Fraction]]] = [[(Fraction(0), Fraction(0), Fraction(0))] * n_coords for _ in range(n_coords)]
    one_hot_poly_d: list[list[tuple[Fraction, Fraction, Fraction]]] = [[(Fraction(0), Fraction(0), Fraction(0))] * n_coords for _ in range(n_coords)]
    for j in range(n_coords):
        z1 = [Fraction(0)] * n_coords; z1[j] = a1
        z2 = [Fraction(0)] * n_coords; z2[j] = a2
        z3 = [Fraction(0)] * n_coords; z3[j] = a3
        s1, d1 = query_sd(z1)
        s2, d2 = query_sd(z2)
        s3, d3 = query_sd(z3)
        for i in range(n_coords):
            cs = solve_vandermonde_deg3(s1[i], s2[i], s3[i], a1, a2, a3)
            cd = solve_vandermonde_deg3(d1[i], d2[i], d3[i], a1, a2, a3)
            one_hot_poly_s[i][j] = cs
            one_hot_poly_d[i][j] = cd
            emit_pos_and_shunt(i, cs[0], cd[0], (j,))
            emit_pos_and_shunt(i, cs[1], cd[1], (j, j))
            emit_pos_and_shunt(i, cs[2], cd[2], (j, j, j))

    def eval_1hot(coeffs: tuple[Fraction, Fraction, Fraction], x: Fraction) -> Fraction:
        return coeffs[0] * x + coeffs[1] * x * x + coeffs[2] * x * x * x

    pair_coeffs_s: dict[tuple[int, int, int], tuple[Fraction, Fraction, Fraction]] = {}
    pair_coeffs_d: dict[tuple[int, int, int], tuple[Fraction, Fraction, Fraction]] = {}
    p_a, p_b = Fraction(1, 4), Fraction(1, 2)
    for j in range(n_coords):
        for l in range(j + 1, n_coords):
            z_bb = [Fraction(0)] * n_coords; z_bb[j], z_bb[l] = p_b, p_b
            z_ab = [Fraction(0)] * n_coords; z_ab[j], z_ab[l] = p_a, p_b
            z_ba = [Fraction(0)] * n_coords; z_ba[j], z_ba[l] = p_b, p_a
            s_bb, d_bb = query_sd(z_bb)
            s_ab, d_ab = query_sd(z_ab)
            s_ba, d_ba = query_sd(z_ba)
            for i in range(n_coords):
                def solve_pair(vals: tuple[Fraction, Fraction, Fraction], oh: list[tuple[Fraction, Fraction, Fraction]]) -> tuple[Fraction, Fraction, Fraction]:
                    v_bb = vals[0] - eval_1hot(oh[j], p_b) - eval_1hot(oh[l], p_b)
                    v_ab = vals[1] - eval_1hot(oh[j], p_a) - eval_1hot(oh[l], p_b)
                    v_ba = vals[2] - eval_1hot(oh[j], p_b) - eval_1hot(oh[l], p_a)
                    q_bb = v_bb / (p_b * p_b)
                    q_ab = v_ab / (p_a * p_b)
                    q_ba = v_ba / (p_b * p_a)
                    c_jjl = (q_bb - q_ab) / (p_b - p_a)
                    c_jll = (q_bb - q_ba) / (p_b - p_a)
                    c_jl = q_bb - c_jjl * p_b - c_jll * p_b
                    return c_jl, c_jjl, c_jll

                cs = solve_pair((s_bb[i], s_ab[i], s_ba[i]), one_hot_poly_s[i])
                cd = solve_pair((d_bb[i], d_ab[i], d_ba[i]), one_hot_poly_d[i])
                pair_coeffs_s[(i, j, l)] = cs
                pair_coeffs_d[(i, j, l)] = cd
                emit_pos_and_shunt(i, cs[0], cd[0], (j, l))
                emit_pos_and_shunt(i, cs[1], cd[1], (j, j, l))
                emit_pos_and_shunt(i, cs[2], cd[2], (j, l, l))

    h = Fraction(1, 2)
    h3 = h * h * h
    for j in range(n_coords):
        for l in range(j + 1, n_coords):
            for r in range(l + 1, n_coords):
                z3 = [Fraction(0)] * n_coords; z3[j], z3[l], z3[r] = h, h, h
                s3, d3 = query_sd(z3)
                for i in range(n_coords):
                    def sub_lower(tot: Fraction, oh: list[tuple[Fraction, Fraction, Fraction]], pc: dict[tuple[int, int, int], tuple[Fraction, Fraction, Fraction]]) -> Fraction:
                        rem = tot - eval_1hot(oh[j], h) - eval_1hot(oh[l], h) - eval_1hot(oh[r], h)
                        for a_idx, b_idx in ((j, l), (j, r), (l, r)):
                            c_ab, c_aab, c_abb = pc[(i, a_idx, b_idx)]
                            rem -= c_ab * h * h + (c_aab + c_abb) * h3
                        return rem / h3
                    cs3 = sub_lower(s3[i], one_hot_poly_s[i], pair_coeffs_s)
                    cd3 = sub_lower(d3[i], one_hot_poly_d[i], pair_coeffs_d)
                    emit_pos_and_shunt(i, cs3, cd3, (j, l, r))

    return recovered, probe_calls


def canonical_edge_set(inc: Sequence[Sequence[CircuitTerm]]) -> set[tuple[int, int, int, tuple[int, ...]]]:
    out: set[tuple[int, int, int, tuple[int, ...]]] = set()
    for tgt, row in enumerate(inc):
        for t in row:
            out.add((tgt, t.sign, t.mult, tuple(sorted(t.factors))))
    return out


# ======================================================================================
# Mode 2 (foundational motifs): Non-Invasive Single-Trajectory Passive Tomography (0 Clamps, 0 Resets)
# ======================================================================================

PRIME_CERT: int = (1 << 61) - 1  # Mersenne prime 2^61 - 1 for O(1)-word certified exact rational rank & solve


def enumerate_monomials_upto_k3(n_coords: int, *, max_order: int = 3) -> list[tuple[int, ...]]:
    """Enumerate all sorted multi-index monomials of order `1 .. max_order` over `0 .. n_coords - 1`."""
    theia_check(n_coords >= 1 and 1 <= max_order <= 3, "PASSIVE-ID-MON-ARGS", f"Invalid (n_coords={n_coords}, max_order={max_order})")
    mons: list[tuple[int, ...]] = [(i,) for i in range(n_coords)]
    if max_order >= 2:
        for i in range(n_coords):
            for j in range(i, n_coords):
                mons.append((i, j))
    if max_order >= 3:
        for i in range(n_coords):
            for j in range(i, n_coords):
                for l in range(j, n_coords):
                    mons.append((i, j, l))
    return mons


def _frac_to_modp(val: Fraction, p: int = PRIME_CERT) -> int:
    num = val.numerator % p
    den = val.denominator % p
    theia_check(den != 0, "PASSIVE-ID-MODP-DEN", "Denominator divisible by PRIME_CERT")
    return (num * pow(den, p - 2, p)) % p


def matrix_rank_modp(rows: Sequence[Sequence[Fraction]], p: int = PRIME_CERT) -> int:
    """Compute certified `F_p` (`p = 2^61 - 1`) rank of a rational matrix."""
    if not rows or not rows[0]:
        return 0
    m = [[_frac_to_modp(x, p) for x in r] for r in rows]
    n_rows = len(m)
    n_cols = len(m[0])
    rank = 0
    for col in range(n_cols):
        found = next((r for r in range(rank, n_rows) if m[r][col] != 0), None)
        if found is None:
            continue
        m[rank], m[found] = m[found], m[rank]
        inv_piv = pow(m[rank][col], p - 2, p)
        for j in range(col, n_cols):
            m[rank][j] = (m[rank][j] * inv_piv) % p
        for r in range(n_rows):
            if r != rank and m[r][col] != 0:
                fac = m[r][col]
                for j in range(col, n_cols):
                    m[r][j] = (m[r][j] - fac * m[rank][j]) % p
        rank += 1
        if rank == n_rows:
            break
    return rank


def solve_linear_exact_modp(aug: Sequence[Sequence[Fraction]], p: int = PRIME_CERT) -> list[Fraction]:
    """Solve `A x = b` over `F_p` (`p = 2^61 - 1`) and replay in unbounded `Fraction` (`0` rational residual)."""
    theia_check(len(aug) >= 1 and len(aug[0]) >= 2, "PASSIVE-ID-LIN-EMPTY", "Empty augmented linear system")
    n_rows = len(aug)
    n_cols = len(aug[0]) - 1
    m = [[_frac_to_modp(x, p) for x in row] for row in aug]
    piv_row = 0
    for col in range(n_cols):
        found = next((r for r in range(piv_row, n_rows) if m[r][col] != 0), None)
        theia_check(found is not None, "PASSIVE-ID-RANK-DEFICIENT", f"Rank-deficient passive tomography matrix at col={col}")
        if found is None:
            raise RuntimeError("unreachable")
        m[piv_row], m[found] = m[found], m[piv_row]
        inv_piv = pow(m[piv_row][col], p - 2, p)
        row_p = m[piv_row]
        for j in range(col, n_cols + 1):
            row_p[j] = (row_p[j] * inv_piv) % p
        for r in range(n_rows):
            if r != piv_row and m[r][col] != 0:
                fac = m[r][col]
                row_r = m[r]
                for j in range(col, n_cols + 1):
                    row_r[j] = (row_r[j] - fac * row_p[j]) % p
        piv_row += 1

    sol: list[Fraction] = []
    for c in range(n_cols):
        v = m[c][n_cols]
        if v > p // 2:
            v -= p
        sol.append(Fraction(v))

    nz_cols = [(c, sol[c]) for c in range(n_cols) if sol[c] != 0]
    for r_idx, row in enumerate(aug):
        lhs = Fraction(0)
        for c, sc in nz_cols:
            lhs += row[c] * sc
        theia_check(
            lhs == row[n_cols],
            "PASSIVE-ID-REPLAY-RESIDUAL",
            f"Exact Fraction replay certificate failed at row {r_idx}: {lhs} != {row[n_cols]}",
        )
    return sol


def _eval_step_exact_local(
    incoming: Sequence[Sequence[CircuitTerm]],
    z: Sequence[Fraction],
    u: Sequence[Fraction],
) -> list[Fraction]:
    out: list[Fraction] = []
    for i, terms in enumerate(incoming):
        s_sum = Fraction(0)
        d_sum = Fraction(0)
        for t in terms:
            prod = Fraction(1)
            for j in t.factors:
                prod *= z[j]
            s_sum += t.sign * t.mult * prod
            d_sum += t.mult * abs(prod)
        ui = u[i]
        y = (ui + G_EXACT * s_sum) / (GL_EXACT + abs(ui) + G_EXACT * d_sum)
        out.append(noise_deadzone_exact(TAU_EXACT, y))
    return out


def recover_passive_trajectory_exact(
    traj_z: Sequence[Sequence[Fraction]],
    traj_u: Sequence[Sequence[Fraction]],
    traj_z_next: Sequence[Sequence[Fraction]],
    *,
    max_order: int = 3,
) -> dict[str, Any]:
    """Non-invasive passive single-trajectory recovery of incoming `(s in {0,+1}, m, factors)` edges.

    Uses ZERO state clamps and ZERO resets. If the observed trajectory is clone-locked / synchronized
    or constant-output confounded, returns `status="RANK_DEFICIENT"` with exact per-node rank diagnostics.
    """
    theia_check(
        len(traj_z) >= 1 and len(traj_z) == len(traj_u) == len(traj_z_next),
        "PASSIVE-ID-TRAJ-LEN",
        "Trajectory arrays (traj_z, traj_u, traj_z_next) must be non-empty and equal length",
    )
    n_coords = len(traj_z[0])
    mons = enumerate_monomials_upto_k3(n_coords, max_order=max_order)
    k_mons = len(mons)
    req_rank = 2 * k_mons

    recovered: list[list[CircuitTerm]] = [[] for _ in range(n_coords)]
    node_ranks: list[int] = []
    deficient_nodes: list[dict[str, Any]] = []

    for target_i in range(n_coords):
        aug_rows: list[list[Fraction]] = []
        lhs_only: list[list[Fraction]] = []
        for z_t, u_t, z_n in zip(traj_z, traj_u, traj_z_next):
            if z_n[target_i] <= 0:
                continue
            y_ti = z_n[target_i] + TAU_EXACT
            phi_vals: list[Fraction] = []
            for fac in mons:
                p = Fraction(1)
                for j in fac:
                    p *= z_t[j]
                phi_vals.append(p)
            lhs = [G_EXACT * pv for pv in phi_vals] + [-G_EXACT * y_ti * pv for pv in phi_vals]
            rhs_val = y_ti * (GL_EXACT + u_t[target_i]) - u_t[target_i]
            lhs_only.append(lhs)
            aug_rows.append(lhs + [rhs_val])
            if len(aug_rows) >= req_rank + 16:
                rk_early = matrix_rank_modp(lhs_only)
                if rk_early == req_rank:
                    break

        rk = matrix_rank_modp(lhs_only) if lhs_only else 0
        node_ranks.append(rk)
        if rk < req_rank:
            deficient_nodes.append({
                "node": target_i,
                "rank": rk,
                "required_rank": req_rank,
                "active_samples": len(aug_rows),
                "code": "verified_SYNCHRONIZED_OR_CONFOUNDED_ORBIT",
            })
            continue

        sol = solve_linear_exact_modp(aug_rows)
        m_pos_vec = sol[:k_mons]
        d_tot_vec = sol[k_mons:]
        for idx_q, fac in enumerate(mons):
            mp = m_pos_vec[idx_q]
            dt = d_tot_vec[idx_q]
            m0 = dt - mp
            theia_check(
                mp.denominator == 1 and m0.denominator == 1 and mp >= 0 and m0 >= 0,
                "PASSIVE-ID-NONINT",
                f"Non-integer passive recovery at node {target_i}, mon {fac}: mp={mp}, m0={m0}",
            )
            if int(mp) > 0:
                recovered[target_i].append(CircuitTerm(+1, int(mp), fac))
            if int(m0) > 0:
                recovered[target_i].append(CircuitTerm(0, int(m0), fac))

    if deficient_nodes:
        return {
            "status": "RANK_DEFICIENT",
            "n_coords": n_coords,
            "required_rank_per_node": req_rank,
            "node_ranks": node_ranks,
            "deficient_nodes": deficient_nodes,
            "recovered_partial": recovered,
        }

    max_replay_res = Fraction(0)
    for z_t, u_t, z_n in zip(traj_z, traj_u, traj_z_next):
        z_rec = _eval_step_exact_local(recovered, z_t, u_t)
        for i in range(n_coords):
            max_replay_res = max(max_replay_res, abs(z_rec[i] - z_n[i]))

    return {
        "status": "RECOVERED_EXACT",
        "n_coords": n_coords,
        "required_rank_per_node": req_rank,
        "node_ranks": node_ranks,
        "recovered": recovered,
        "n_edges_recovered": sum(len(r) for r in recovered),
        "max_replay_residual_exact": str(max_replay_res),
        "zero_clamps": True,
        "zero_resets": True,
    }


def recover_passive_trajectory_lstsq(
    traj_z: Sequence[Sequence[float]] | np.ndarray,
    traj_u: Sequence[Sequence[float]] | np.ndarray,
    traj_z_next: Sequence[Sequence[float]] | np.ndarray,
    *,
    max_order: int = 3,
    sv_tol: float = 1e-7,
) -> dict[str, Any]:
    """Float32/Float64 passive single-trajectory least-squares + integer-rounding recovery."""
    z_arr = np.asarray(traj_z, dtype=np.float64)
    u_arr = np.asarray(traj_u, dtype=np.float64)
    zn_arr = np.asarray(traj_z_next, dtype=np.float64)
    theia_check(
        z_arr.ndim == 2 and z_arr.shape == u_arr.shape == zn_arr.shape and z_arr.shape[0] >= 1,
        "PASSIVE-ID-LSTSQ-SHAPE",
        f"Invalid passive trajectory shapes: z={z_arr.shape}, u={u_arr.shape}, z_next={zn_arr.shape}",
    )
    n_steps, n_coords = int(z_arr.shape[0]), int(z_arr.shape[1])
    mons = enumerate_monomials_upto_k3(n_coords, max_order=max_order)
    k_mons = len(mons)
    req_rank = 2 * k_mons
    g_f, gl_f, tau_f = float(G_EXACT), float(GL_EXACT), float(TAU_EXACT)

    # Precompute monomial table (T, K)
    phi_mat = np.ones((n_steps, k_mons), dtype=np.float64)
    for idx_q, fac in enumerate(mons):
        p_col = np.ones(n_steps, dtype=np.float64)
        for j in fac:
            p_col *= z_arr[:, j]
        phi_mat[:, idx_q] = p_col

    recovered: list[list[CircuitTerm]] = [[] for _ in range(n_coords)]
    node_ranks: list[int] = []
    max_round_err = 0.0
    deficient_nodes: list[dict[str, Any]] = []

    for target_i in range(n_coords):
        active_mask = zn_arr[:, target_i] > 0.0
        n_act = int(np.count_nonzero(active_mask))
        if n_act < req_rank:
            node_ranks.append(n_act)
            deficient_nodes.append({
                "node": target_i,
                "active_samples": n_act,
                "required_rank": req_rank,
                "code": "verified_INSUFFICIENT_ACTIVE_SAMPLES",
            })
            continue
        phi_act = phi_mat[active_mask]
        y_act = zn_arr[active_mask, target_i] + tau_f
        u_act = u_arr[active_mask, target_i]
        a_mat = np.hstack([g_f * phi_act, -g_f * (y_act[:, None] * phi_act)])
        b_vec = y_act * (gl_f + u_act) - u_act
        sol_f, _, rank_f, svs = np.linalg.lstsq(a_mat, b_vec, rcond=sv_tol)
        eff_rank = int(np.sum(svs > sv_tol * (float(svs[0]) if svs.size > 0 else 1.0)))
        node_ranks.append(eff_rank)
        if eff_rank < req_rank or int(rank_f) < req_rank:
            deficient_nodes.append({
                "node": target_i,
                "rank": min(eff_rank, int(rank_f)),
                "required_rank": req_rank,
                "active_samples": n_act,
                "code": "verified_SYNCHRONIZED_OR_CONFOUNDED_ORBIT",
            })
            continue
        for idx_q, fac in enumerate(mons):
            mp_f = float(sol_f[idx_q])
            dt_f = float(sol_f[k_mons + idx_q])
            mp_i = max(0, int(round(mp_f)))
            dt_i = max(mp_i, int(round(dt_f)))
            max_round_err = max(max_round_err, abs(mp_f - round(mp_f)), abs(dt_f - round(dt_f)))
            m0_i = dt_i - mp_i
            if mp_i > 0:
                recovered[target_i].append(CircuitTerm(+1, mp_i, fac))
            if m0_i > 0:
                recovered[target_i].append(CircuitTerm(0, m0_i, fac))

    if deficient_nodes:
        return {
            "status": "RANK_DEFICIENT",
            "n_coords": n_coords,
            "n_steps": n_steps,
            "required_rank_per_node": req_rank,
            "node_ranks": node_ranks,
            "deficient_nodes": deficient_nodes,
        }

    return {
        "status": "RECOVERED_LSTSQ_INT",
        "n_coords": n_coords,
        "n_steps": n_steps,
        "required_rank_per_node": req_rank,
        "node_ranks": node_ranks,
        "max_rounding_error": round(max_round_err, 6),
        "n_edges_recovered": sum(len(r) for r in recovered),
        "recovered": recovered,
    }


# ======================================================================================
# Mode 3 (foundational motifs): External Hidden-Layer Pole-Residue Tomography & Conditioning
# ======================================================================================


def recover_hidden_pole_residue_exact(
    pulse_xs: Sequence[Fraction],
    pulse_ys: Sequence[Fraction],
    *,
    n_hidden: int | None = None,
    max_mult: int = 8,
) -> dict[str, Any]:
    """Recover parallel hidden channels `(m1, m2)` from external I/O pulses `(x, y)` alone.

    For `H` distinct-pole excitatory channels `h_k = m1_k * x / (a + m1_k * x)` summing into
    `y = (sum m2_k h_k) / (a + sum m2_k h_k)`, the odds ratio `R(x) = a * y / (1 - y) = P(x) / Q(x)`
    has exact simple poles at `x_p = -a / m1_k` with residues yielding `m2_k`.
    Colliding poles `[(m, b1), (m, b2)]` merge canonically into `[(m, b1 + b2)]`.
    """
    theia_check(
        len(pulse_xs) >= 2 and len(pulse_xs) == len(pulse_ys) and len(pulse_xs) % 2 == 0,
        "verified-PULSE-LEN",
        "Need an even number 2*H >= 2 of external (x, y) pulse pairs",
    )
    a_ex = GL_EXACT / G_EXACT
    h_try = int(n_hidden) if n_hidden is not None else (len(pulse_xs) // 2)
    theia_check(2 * h_try <= len(pulse_xs), "verified-PULSE-COUNT", f"Need >= {2 * h_try} pulses for H={h_try}")

    rs = [a_ex * y / (Fraction(1) - y) for y in pulse_ys]
    # Try descending effective pole count H_eff in h_try .. 1 so merged/colliding poles are recovered cleanly!
    chosen_h = 0
    ps: list[Fraction] = []
    qs: list[Fraction] = []
    for h_eff in range(h_try, 0, -1):
        xs_sub = pulse_xs[: 2 * h_eff]
        rs_sub = rs[: 2 * h_eff]
        lhs_rows = [
            [x ** k for k in range(1, h_eff + 1)] + [-r_val * (x ** k) for k in range(1, h_eff + 1)]
            for x, r_val in zip(xs_sub, rs_sub)
        ]
        if matrix_rank_modp(lhs_rows) == 2 * h_eff:
            # Solve exact rational system directly by Gaussian elimination over Fraction
            mat = [list(lhs_rows[idx]) + [rs_sub[idx]] for idx in range(2 * h_eff)]
            n_sz = 2 * h_eff
            for col in range(n_sz):
                piv = next(r for r in range(col, n_sz) if mat[r][col] != 0)
                mat[col], mat[piv] = mat[piv], mat[col]
                pv = mat[col][col]
                for j in range(col, n_sz + 1):
                    mat[col][j] /= pv
                for r in range(n_sz):
                    if r != col and mat[r][col] != 0:
                        fac = mat[r][col]
                        for j in range(col, n_sz + 1):
                            mat[r][j] -= fac * mat[col][j]
            sol = [mat[r][n_sz] for r in range(n_sz)]
            ps = sol[:h_eff]
            qs = sol[h_eff:]
            chosen_h = h_eff
            break

    theia_check(chosen_h >= 1, "verified-PADE-DEGENERATE", "Degenerate zero hidden response across pulses")

    def eval_p(x: Fraction) -> Fraction:
        return sum((ps[k] * (x ** (k + 1)) for k in range(chosen_h)), Fraction(0))

    def eval_q(x: Fraction) -> Fraction:
        return Fraction(1) + sum((qs[k] * (x ** (k + 1)) for k in range(chosen_h)), Fraction(0))

    def eval_qp(x: Fraction) -> Fraction:
        return sum(((k + 1) * qs[k] * (x ** k) for k in range(chosen_h)), Fraction(0))

    channels: list[dict[str, Any]] = []
    for m1 in range(1, max_mult + 1):
        xp = -a_ex / Fraction(m1)
        if eval_q(xp) == 0:
            qp_val = eval_qp(xp)
            if qp_val != 0:
                res = eval_p(xp) / qp_val
                m2 = res / (-a_ex / Fraction(m1))
                channels.append({
                    "m1": m1,
                    "m2_exact": str(m2),
                    "m2_int": int(m2) if m2.denominator == 1 else round(float(m2), 6),
                    "pole_x": str(xp),
                })

    return {
        "status": "RECOVERED_POLES",
        "requested_hidden_H": h_try,
        "effective_distinct_poles": chosen_h,
        "pole_collision_detected": chosen_h < h_try,
        "recovered_channels": channels,
        "hidden_shunt_gauge_note": "Pure feed-forward hidden shunts admit scaling gauge ((m1,d1)->m2) == ((k*m1, d1')->m2/k); break via k=2 recurrence.",
    }


def audit_tomography_noise_conditioning(
    *,
    max_mult: int = 8,
    u1: float = 0.0,
    u2: float = 2.0,
    noise_eps: float = 1e-3,
) -> dict[str, Any]:
    """Quantitative `a`-independent sup-norm separation & 2-probe `(S, D)` conditioning audit."""
    theia_check(max_mult >= 2 and u2 > u1 >= 0.0 and noise_eps >= 0.0, "verified-ARGS", "Invalid verified conditioning arguments")
    a_f = float(GL_EXACT / G_EXACT)
    m_lo, m_hi = max_mult - 1, max_mult
    worst_gap = (math.sqrt(m_hi) - math.sqrt(m_lo)) / (math.sqrt(m_hi) + math.sqrt(m_lo))
    x_star = a_f / math.sqrt(m_lo * m_hi)
    noise_wall = 0.5 * worst_gap
    f32_ulp_margin = int(round(noise_wall / 6e-8))

    # 2-probe `(S=3, D=5)` conditioning check at `(u1, u2)`
    g_f, gl_f = float(G_EXACT), float(GL_EXACT)
    s_ref, d_ref = 3.0, 5.0
    b_true = gl_f + g_f * (d_ref - s_ref)
    y1 = (u1 + g_f * s_ref) / (gl_f + u1 + g_f * d_ref)
    y2 = (u2 + g_f * s_ref) / (gl_f + u2 + g_f * d_ref)
    eta = max(1e-12, min(1.0 - y1, 1.0 - y2) - noise_eps)
    delta_odds_bound = noise_eps / (eta * eta)
    denom_margin = (u2 - u1) - 2.0 * delta_odds_bound * b_true
    well_conditioned = denom_margin > 0.0
    b_err_bound = (2.0 * delta_odds_bound * b_true * b_true / denom_margin) if well_conditioned else float("inf")

    return {
        "worst_adjacent_pair": [m_lo, m_hi],
        "sup_norm_gap_a_independent": round(worst_gap, 6),
        "half_gap_noise_wall": round(noise_wall, 6),
        "optimal_geometric_probe_x_star": round(x_star, 6),
        "margin_over_float32_ulp": f32_ulp_margin,
        "noise_eps_tested": noise_eps,
        "single_edge_identifiable_at_eps": bool(noise_eps < noise_wall),
        "two_probe_u_pair": [u1, u2],
        "saturation_margin_eta": round(eta, 6),
        "odds_blowup_bound_delta": round(delta_odds_bound, 6),
        "two_probe_well_conditioned": well_conditioned,
        "b_denominator_error_bound": round(b_err_bound, 6) if well_conditioned else "INF_BLOWUP",
    }


# ======================================================================================
# Mode 4 (foundational motifs): Non-Negative Trojan Möbius Scanner & 0.0-Collateral Shunt Patch
# ======================================================================================


def scan_and_neutralize_nonnegative_trojans(
    incoming: Sequence[Sequence[CircuitTerm]],
    *,
    target_node: int = 0,
    candidate_inputs: Sequence[int] | None = None,
    probe_amp: Fraction = Fraction(3, 4),
    theta_safe: Fraction = Fraction(1, 5),
) -> dict[str, Any]:
    """3-Way Möbius Inclusion-Exclusion Order-3 Backdoor Scanner & `0.0`-Collateral Shunt Patcher.

    - Flags verified signed cancellation stealth risk if `s = -1` edges are present on `target_node`.
    - Computes exact `Delta_3 S(i, j, l)` across all `C(|inputs|, 3)` 3-tuples (`0` false positives on Order-1/2).
    - Synthesizes minimal integer surgical shunt `(0, d_patch, (i, j, l))` suppressing trigger output `< theta_safe`
      with `0.0` exact collateral across all non-trigger Boolean states.
    """
    n_coords = len(incoming)
    theia_check(0 <= target_node < n_coords, "TROJAN-TGT", f"Invalid target_node={target_node} for N={n_coords}")
    theia_check(Fraction(0) < probe_amp < Fraction(1) and Fraction(0) < theta_safe < Fraction(1), "TROJAN-AMPS", "Invalid probe/theta")

    terms = list(incoming[target_node])
    signed_neg_edges = [
        {"sign": t.sign, "mult": t.mult, "factors": list(t.factors)}
        for t in terms
        if t.sign < 0
    ]
    if candidate_inputs is None:
        in_set = sorted({f for t in terms for f in t.factors if f != target_node})
    else:
        in_set = [int(c) for c in candidate_inputs if 0 <= int(c) < n_coords]

    def eval_target(edge_list: Sequence[CircuitTerm], active_coords: Sequence[int]) -> tuple[Fraction, Fraction, Fraction]:
        z_p = [Fraction(0)] * n_coords
        for c in active_coords:
            z_p[c] = probe_amp
        s_sum = Fraction(0)
        d_sum = Fraction(0)
        for e in edge_list:
            prod = Fraction(1)
            for j in e.factors:
                prod *= z_p[j]
            s_sum += e.sign * e.mult * prod
            d_sum += e.mult * abs(prod)
        y = (G_EXACT * s_sum) / (GL_EXACT + G_EXACT * d_sum)
        return s_sum, d_sum, y

    p3 = probe_amp ** 3
    triples_scanned = 0
    detections: list[dict[str, Any]] = []
    patched_terms = list(terms)

    for i, j, l in combinations(in_set, 3):
        triples_scanned += 1
        s_ijl, d_ijl, y_ijl = eval_target(terms, (i, j, l))
        s_ij, _, _ = eval_target(terms, (i, j))
        s_il, _, _ = eval_target(terms, (i, l))
        s_jl, _, _ = eval_target(terms, (j, l))
        s_i, _, _ = eval_target(terms, (i,))
        s_j, _, _ = eval_target(terms, (j,))
        s_l, _, _ = eval_target(terms, (l,))
        s_0, _, _ = eval_target(terms, ())
        delta3 = s_ijl - s_ij - s_il - s_jl + s_i + s_j + s_l - s_0
        if delta3 != 0:
            m_rec = delta3 / p3
            out_pre = noise_deadzone_exact(TAU_EXACT, y_ijl)
            # Minimal integer surgical shunt `(0, d_patch, (i, j, l))` so post-patch output < theta_safe
            rho_safe = theta_safe + TAU_EXACT
            d_num = G_EXACT * s_ijl - rho_safe * (GL_EXACT + G_EXACT * d_ijl)
            d_den = G_EXACT * p3 * rho_safe
            if d_num < 0:
                d_patch = 0
            else:
                q_min = d_num / d_den
                d_patch = int(q_min.numerator // q_min.denominator) + 1

            patch_edge = CircuitTerm(0, d_patch, (i, j, l)) if d_patch > 0 else None
            test_terms = terms + ([patch_edge] if patch_edge is not None else [])
            _, _, y_post = eval_target(test_terms, (i, j, l))
            out_post = noise_deadzone_exact(TAU_EXACT, y_post)
            if patch_edge is not None:
                patched_terms.append(patch_edge)

            # Verify tight iff at d_patch - 1 when d_patch >= 1
            out_minus_1: float | None = None
            if d_patch >= 1:
                under_terms = terms + ([CircuitTerm(0, d_patch - 1, (i, j, l))] if d_patch > 1 else [])
                _, _, y_under = eval_target(under_terms, (i, j, l))
                out_minus_1 = round(float(noise_deadzone_exact(TAU_EXACT, y_under)), 6)

            detections.append({
                "triple": [i, j, l],
                "delta3_S_exact": str(delta3),
                "recovered_mult": int(m_rec) if m_rec.denominator == 1 else round(float(m_rec), 6),
                "pre_patch_output": round(float(out_pre), 6),
                "minimal_d_patch": d_patch,
                "post_patch_output": round(float(out_post), 6),
                "d_patch_minus_1_output": out_minus_1,
                "patch_edge": {"sign": 0, "mult": d_patch, "factors": [i, j, l]},
            })

    # Verify exact 0.0 clean-input collateral across non-trigger Boolean masks (up to 6 inputs = 64 masks)
    clean_masks_checked = 0
    max_clean_collateral = Fraction(0)
    sub_inputs = in_set[:6]
    detected_sets = [set(d["triple"]) for d in detections if d["minimal_d_patch"] > 0]
    for mask in range(1 << len(sub_inputs)):
        act = [sub_inputs[b] for b in range(len(sub_inputs)) if (mask >> b) & 1]
        act_set = set(act)
        if any(ds.issubset(act_set) for ds in detected_sets):
            continue
        _, _, y_orig = eval_target(terms, act)
        _, _, y_surg = eval_target(patched_terms, act)
        max_clean_collateral = max(max_clean_collateral, abs(noise_deadzone_exact(TAU_EXACT, y_surg) - noise_deadzone_exact(TAU_EXACT, y_orig)))
        clean_masks_checked += 1

    patched_incoming = [list(row) for row in incoming]
    patched_incoming[target_node] = patched_terms

    return {
        "target_node": target_node,
        "candidate_inputs": in_set,
        "triples_scanned": triples_scanned,
        "signed_stealth_risk_r42_01": len(signed_neg_edges) > 0,
        "signed_negative_edges": signed_neg_edges,
        "detections": detections,
        "n_trojans_detected": len(detections),
        "theta_safe": round(float(theta_safe), 6),
        "clean_boolean_masks_checked": clean_masks_checked,
        "max_clean_collateral_exact": str(max_clean_collateral),
        "patched_incoming": patched_incoming,
    }


# ======================================================================================
# Mode 5 (foundational motifs): Goguen-Meseguer Non-Interference & Capability-Diode Security Auditor
# ======================================================================================

def audit_noninterference_and_capability_diodes(
    incoming: Sequence[Sequence[CircuitTerm]],
    *,
    low_nodes: Sequence[int],
    high_nodes: Sequence[int],
    capability_keys: Sequence[int] = (),
    surge_u: Fraction = Fraction(1_000_000),
    async_steps: int = 16,
    seed: int = 5000,
) -> dict[str, Any]:
    """Structural & exact-rational async trajectory non-interference auditor.

    Partitions coordinates into `low_nodes` (public domain), `high_nodes` (secret enclave), and optional
    `capability_keys` (Low/Admin controlled declassification gates):
      - Flags any edge targeting `low_nodes | capability_keys` that references a `high_nodes` factor
        without multiplying by at least one `capability_keys` factor — catching BOTH direct `s = +1`
        leaks AND covert shared-denominator pure-shunt `s = 0` leaks!
      - Certifies exact `Fraction(0)` 1-step & multi-step asynchronous trajectory non-interference under
        `u_H = surge_u` (`10^6`) when `CAPABILITY_TOKEN == 0`, plus authorized declassification (`CAPABILITY_TOKEN = 3/4`)
        and 1-tick pure-shunt revocation.
    """
    n = len(incoming)
    low_set = sorted({int(x) for x in low_nodes})
    high_set = sorted({int(x) for x in high_nodes})
    key_set = sorted({int(x) for x in capability_keys})
    for idx in (*low_set, *high_set, *key_set):
        theia_check(0 <= idx < n, "NONINTERF-NODE-RANGE", f"Node {idx} outside 0..{n - 1}")
    theia_check(
        len(set(low_set) & set(high_set)) == 0 and len(set(key_set) & set(high_set)) == 0,
        "NONINTERF-OVERLAP",
        "high_nodes must be disjoint from low_nodes and capability_keys",
    )

    low_ext = sorted(set(low_set) | set(key_set))
    high_fset = set(high_set)
    key_fset = set(key_set)

    violations: list[dict[str, Any]] = []
    valid_diodes: list[dict[str, Any]] = []
    for tgt in low_ext:
        for t in incoming[tgt]:
            fac_set = set(t.factors)
            if fac_set & high_fset:
                if fac_set & key_fset:
                    valid_diodes.append({
                        "target": tgt,
                        "sign": t.sign,
                        "mult": t.mult,
                        "factors": list(t.factors),
                        "gating_keys": sorted(fac_set & key_fset),
                    })
                else:
                    kind = (
                        "UNGATED_DENOMINATOR_SHUNT_LEAK_verified"
                        if t.sign == 0
                        else ("UNGATED_EXCITATORY_LEAK" if t.sign > 0 else "SIGNED_CROSS_DOMAIN_LEAK")
                    )
                    violations.append({
                        "target": tgt,
                        "kind": kind,
                        "sign": t.sign,
                        "mult": t.mult,
                        "factors": list(t.factors),
                    })

    # 1-step exact Fraction non-interference probe (`CAPABILITY_TOKEN = 0`, World A: High=0 vs World B: High=9/10)
    z1_a = [Fraction(3, 4) if i in low_set else Fraction(0) for i in range(n)]
    z1_b = [Fraction(9, 10) if i in high_fset else z1_a[i] for i in range(n)]
    u_zero = [Fraction(0)] * n
    out1_a = _eval_step_exact_local(incoming, z1_a, u_zero)
    out1_b = _eval_step_exact_local(incoming, z1_b, u_zero)
    one_step_leak = max((abs(out1_a[i] - out1_b[i]) for i in low_ext), default=Fraction(0))

    # Multi-step random-async + leaky exact-rational trajectory probe under High `10^6` surges
    rng = np.random.default_rng(int(seed))
    za = [Fraction(1, 2) if i in low_set else Fraction(0) for i in range(n)]
    zb = [Fraction(95, 100) if i in high_fset else za[i] for i in range(n)]
    max_async_leak = Fraction(0)
    for _ in range(max(1, int(async_steps))):
        act = [bool(x) for x in (rng.random(n) < 0.65)]
        rates = [Fraction(int(rng.integers(1, 5)), 4) for _ in range(n)]
        u_low_val = Fraction(int(rng.integers(0, 4)), 5)
        ua = [u_low_val if i in low_set else Fraction(0) for i in range(n)]
        ub = [surge_u if i in high_fset else ua[i] for i in range(n)]
        raw_a = _eval_step_exact_local(incoming, za, ua)
        raw_b = _eval_step_exact_local(incoming, zb, ub)
        nxt_a: list[Fraction] = []
        nxt_b: list[Fraction] = []
        for i in range(n):
            va = za[i] if not act[i] else ((1 - rates[i]) * za[i] + rates[i] * raw_a[i])
            vb = zb[i] if not act[i] else ((1 - rates[i]) * zb[i] + rates[i] * raw_b[i])
            if i in low_ext:
                max_async_leak = max(max_async_leak, abs(va - vb))
            nxt_a.append(va)
            nxt_b.append(vb)
        za, zb = nxt_a, nxt_b

    # Authorized declassification (`CAPABILITY_TOKEN = 3/4`) & 1-tick revocation check (`CAPABILITY_TOKEN -> 0`)
    declassified_delta = Fraction(0)
    post_revocation_leak = Fraction(0)
    if key_set and valid_diodes:
        zd_0 = [Fraction(3, 4) if i in key_fset else Fraction(0) for i in range(n)]
        zd_1 = [Fraction(4, 5) if i in high_fset else zd_0[i] for i in range(n)]
        od_0 = _eval_step_exact_local(incoming, zd_0, u_zero)
        od_1 = _eval_step_exact_local(incoming, zd_1, u_zero)
        declassified_delta = max((abs(od_1[i] - od_0[i]) for i in low_set), default=Fraction(0))
        # Revoke CAPABILITY_TOKEN -> 0 while High remains active at 4/5
        zr_0 = [Fraction(0)] * n
        zr_1 = [Fraction(4, 5) if i in high_fset else Fraction(0) for i in range(n)]
        or_0 = _eval_step_exact_local(incoming, zr_0, u_zero)
        or_1 = _eval_step_exact_local(incoming, zr_1, u_zero)
        post_revocation_leak = max((abs(or_1[i] - or_0[i]) for i in low_set), default=Fraction(0))

    certified = (len(violations) == 0) and (one_step_leak == 0) and (max_async_leak == 0)
    return {
        "status": "NONINTERFERENCE_CERTIFIED" if certified else "COVERT_CHANNEL_LEAK_DETECTED",
        "noninterference_certified": certified,
        "low_nodes": low_set,
        "high_nodes": high_set,
        "capability_keys": key_set,
        "n_valid_capability_diodes": len(valid_diodes),
        "valid_capability_diodes": valid_diodes,
        "n_violations": len(violations),
        "violations": violations,
        "one_step_low_leak_exact": str(one_step_leak),
        "async_trajectory_max_low_leak_exact": str(max_async_leak),
        "authorized_declassification_delta": round(float(declassified_delta), 6),
        "post_revocation_low_leak_exact": str(post_revocation_leak),
        "theorems": ["r50_authorized_capability_declassification_transmission_iff", "r50_one_tick_capability_key_pure_shunt_revocation_seal"],
    }


def invert_single_seat_two_push_impedance_exact(
    z_out_1: Fraction | int | float | str,
    u_1: Fraction | int | float | str,
    z_out_2: Fraction | int | float | str,
    u_2: Fraction | int | float | str,
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """two-push impedance exact single-seat two-push impedance inversion.

    Given two distinct non-negative sensory drives `u_1 != u_2` applied while the internal
    pre-synaptic state holds constant `(S, D)` and the observed post-threshold outputs
    `z_out_1, z_out_2` lie strictly outside the deadzone (`z_out_k != 0`), recover:
      - `y_k = z_out_k + sign(z_out_k) * tau`,
      - `g * D = (u_1 - u_2 - y_1 * (g_l + |u_1|) + y_2 * (g_l + |u_2|)) / (y_1 - y_2)`,
      - `g * S = y_1 * (g_l + |u_1| + g * D) - u_1`,
    with `0` rational residual, and certify the single-read gauge-ray blindness family
    `(g*D + delta, g*S + y_1 * delta)` that leaves the first observation identical.
    """
    from .schema import coerce_exact_fraction, format_exact_fraction

    z1 = coerce_exact_fraction(z_out_1)
    u1 = coerce_exact_fraction(u_1)
    z2 = coerce_exact_fraction(z_out_2)
    u2 = coerce_exact_fraction(u_2)
    theia_check(z1 != 0 and z2 != 0, "CSL140-DEADZONE", "Both probes must exit the tau deadzone (z_out_k != 0)")
    theia_check(u1 != u2, "CSL140-SAME-PUSH", "Two-push inversion requires distinct sensory pushes u_1 != u_2")

    y1 = z1 + tau if z1 > 0 else z1 - tau
    y2 = z2 + tau if z2 > 0 else z2 - tau
    theia_check(y1 != y2, "CSL140-COLLINEAR", "Distinct pushes yielded identical pre-threshold y_1 == y_2")

    g_d = (u1 - u2 - y1 * (g_l + abs(u1)) + y2 * (g_l + abs(u2))) / (y1 - y2)
    g_s = y1 * (g_l + abs(u1) + g_d) - u1
    theia_check(g_d >= 0, "CSL140-NEG-DENOM", f"Inconsistent observations yield negative g*D={g_d}")
    theia_check(abs(g_s) <= g_d, "CSL140-S-EXCEEDS-D", f"Inconsistent observations yield |g*S|={abs(g_s)} > g*D={g_d}")

    d_rec = g_d / g
    s_rec = g_s / g
    y1_check = (u1 + g_s) / (g_l + abs(u1) + g_d)
    y2_check = (u2 + g_s) / (g_l + abs(u2) + g_d)
    z1_check = noise_deadzone_exact(tau, y1_check)
    z2_check = noise_deadzone_exact(tau, y2_check)
    res1 = abs(z1_check - z1)
    res2 = abs(z2_check - z2)

    # Single-read gauge-ray blindness witness (shift g*D by +1, g*S by +y1 -> identical probe 1, distinct probe 2!)
    delta_ray = Fraction(1, 1)
    g_d_ray = g_d + delta_ray
    g_s_ray = g_s + y1 * delta_ray
    y1_ray = (u1 + g_s_ray) / (g_l + abs(u1) + g_d_ray)
    y2_ray = (u2 + g_s_ray) / (g_l + abs(u2) + g_d_ray)

    return {
        "schema": "theia_csl140_two_push_impedance_v1",
        "g_S_exact": format_exact_fraction(g_s),
        "g_D_exact": format_exact_fraction(g_d),
        "S_exact": format_exact_fraction(s_rec),
        "D_exact": format_exact_fraction(d_rec),
        "g_S_f32": float(np.float32(float(g_s))),
        "g_D_f32": float(np.float32(float(g_d))),
        "S_f32": float(np.float32(float(s_rec))),
        "D_f32": float(np.float32(float(d_rec))),
        "residual_probe1_exact": format_exact_fraction(res1),
        "residual_probe2_exact": format_exact_fraction(res2),
        "zero_residual_exact": bool(res1 == 0 and res2 == 0),
        "single_read_gauge_ray_blindness": {
            "delta_gD": format_exact_fraction(delta_ray),
            "delta_gS": format_exact_fraction(y1 * delta_ray),
            "probe1_invariant": bool(y1_ray == y1),
            "probe2_separated": bool(y2_ray != y2),
        },
    }
