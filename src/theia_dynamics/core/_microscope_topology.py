"""theia_dynamics.core._microscope_topology -- Certified Dark-Basin Persistence, Graded Spine Recruitment, Simplicial Nerves & Diffs.

Replaces single-frame `0.05 / 0.50` heuristics with:
  - `certify_dark_persistent_cores`: autonomous dark-rollout (`u == 0`) persistence certification of
    self-sustaining chords, triangles, and coupled multi-triangle deep cores (`0` caller mutation),
  - `build_static_spine_index` & `measure_graded_spine_recruitment`: blind `m in {2, 4, 6, 8}` population readout,
  - `extract_trajectory_nerve`: computes exact Eckmann-Hodge simplicial Betti numbers `(beta_0, beta_1, beta_2)`
    and map-vs-territory nerve discrepancy (delegating to `.enclosures_and_nerve` when installed).
  - `diff_circuit_milestones`: weight-free `snap_A -> snap_B` developmental state-allocation & homology diff.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from typing import Any, Mapping, Sequence

import numpy as np

def _boundary_matrix_fallback(lower: list[tuple[int, ...]], upper: list[tuple[int, ...]]) -> np.ndarray:
    b = np.zeros((len(lower), len(upper)), dtype=np.float64)
    if not lower or not upper:
        return b
    idx = {s: i for i, s in enumerate(lower)}
    for col, s in enumerate(upper):
        for k in range(len(s)):
            face = s[:k] + s[k + 1 :]
            if face in idx:
                b[idx[face], col] = 1.0 if (k % 2 == 0) else -1.0
    return b


def _compute_simplicial_hodge_betti_fallback(
    vertices: Sequence[int],
    edges: Sequence[tuple[int, int]],
    triangles: Sequence[tuple[int, int, int]],
    tol: float = 1e-9,
) -> dict[str, Any]:
    v0 = [(int(v),) for v in sorted(set(vertices))]
    v1 = sorted({(min(int(a), int(b)), max(int(a), int(b))) for a, b in edges if int(a) != int(b)})
    v2 = sorted({tuple(sorted((int(a), int(b), int(c)))) for a, b, c in triangles if len({int(a), int(b), int(c)}) == 3})
    b1 = _boundary_matrix_fallback(v0, v1)
    b2 = _boundary_matrix_fallback(v1, v2)
    l0 = b1 @ b1.T if v0 else np.zeros((0, 0), dtype=np.float64)
    l1 = (b1.T @ b1) + (b2 @ b2.T) if v1 else np.zeros((0, 0), dtype=np.float64)
    l2 = b2.T @ b2 if v2 else np.zeros((0, 0), dtype=np.float64)

    def _nullity(m: np.ndarray) -> int:
        if m.shape[0] == 0:
            return 0
        evals = np.linalg.eigvalsh(0.5 * (m + m.T))
        return int(np.sum(np.abs(evals) < tol))

    beta0, beta1, beta2 = _nullity(l0), _nullity(l1), _nullity(l2)
    chi_fvec = len(v0) - len(v1) + len(v2)
    chi_betti = beta0 - beta1 + beta2
    chain_err = float(np.max(np.abs(b1 @ b2))) if (v0 and v2) else 0.0
    return {
        "f_vec": (len(v0), len(v1), len(v2)),
        "betti": (beta0, beta1, beta2),
        "euler_fvec": chi_fvec,
        "euler_betti": chi_betti,
        "euler_poincare": chi_betti,
        "euler_poincare_match": chi_fvec == chi_betti,
        "chain_complex_err": chain_err,
    }


def _audit_map_vs_territory_nerve_fallback(
    verts: Sequence[int],
    map_edges: Sequence[tuple[int, int]],
    map_tris: Sequence[tuple[int, int, int]],
    terr_edges: Sequence[tuple[int, int]],
    terr_tris: Sequence[tuple[int, int, int]],
) -> dict[str, Any]:
    def _cset(vs: Sequence[int], es: Sequence[tuple[int, int]], ts: Sequence[tuple[int, int, int]]) -> set[tuple[int, ...]]:
        out: set[tuple[int, ...]] = {(int(v),) for v in vs}
        for a, b in es:
            if int(a) != int(b):
                out.add((min(int(a), int(b)), max(int(a), int(b))))
        for a, b, c in ts:
            if len({int(a), int(b), int(c)}) == 3:
                out.add(tuple(sorted((int(a), int(b), int(c)))))
        return out

    k_map = _cset(verts, map_edges, map_tris)
    k_terr = _cset(verts, terr_edges, terr_tris)
    phantom = sorted(k_map - k_terr)
    blind_spots = sorted(k_terr - k_map)
    b_map = compute_simplicial_hodge_betti(list(verts), list(map_edges), list(map_tris))
    b_terr = compute_simplicial_hodge_betti(list(verts), list(terr_edges), list(terr_tris))
    betti_l1 = sum(abs(a - b) for a, b in zip(b_map["betti"], b_terr["betti"]))
    total_sym_diff = len(phantom) + len(blind_spots)
    return {
        "exact_correspondence": total_sym_diff == 0,
        "phantom_silent_closures": phantom,
        "blind_spots": blind_spots,
        "betti_map": b_map["betti"],
        "betti_terr": b_terr["betti"],
        "betti_l1_distance": betti_l1,
        "simplex_discrepancy_total": total_sym_diff,
        "betti_edit_budget_holds": betti_l1 <= total_sym_diff,
    }


def compute_simplicial_hodge_betti(
    vertices: Sequence[int],
    edges: Sequence[tuple[int, int]],
    triangles: Sequence[tuple[int, int, int]],
    tol: float = 1e-9,
) -> dict[str, Any]:
    try:
        from .enclosures_and_nerve import compute_simplicial_hodge_betti as _fn  # type: ignore

        res = _fn(list(vertices), list(edges), list(triangles), tol=tol)
        if "euler_poincare" not in res and "euler_betti" in res:
            res = dict(res)
            res["euler_poincare"] = int(res["euler_betti"])
        return res
    except Exception:
        return _compute_simplicial_hodge_betti_fallback(vertices, edges, triangles, tol=tol)


def audit_map_vs_territory_nerve(
    verts: Sequence[int],
    map_edges: Sequence[tuple[int, int]],
    map_tris: Sequence[tuple[int, int, int]],
    terr_edges: Sequence[tuple[int, int]],
    terr_tris: Sequence[tuple[int, int, int]],
) -> dict[str, Any]:
    try:
        from .enclosures_and_nerve import audit_map_vs_territory_nerve as _fn  # type: ignore

        return _fn(list(verts), list(map_edges), list(map_tris), list(terr_edges), list(terr_tris))
    except Exception:
        return _audit_map_vs_territory_nerve_fallback(verts, map_edges, map_tris, terr_edges, terr_tris)
from .readout import recon_step_f32
from .schema import (
    F32,
    GL_EXACT,
    GL_F32,
    G_EXACT,
    G_F32,
    NonMutationGuard,
    TheiaCircuit,
    TAU_EXACT,
    TAU_F32,
    THEIA_SCHEMA_VERSION,
    coerce_circuit,
    decode_edge_meta,
    edge_factors,
    theia_check,
)


def build_static_spine_index(csr_like: Any) -> dict[str, Any]:
    """Precompute static interior mutual triangles and mutual 2-chords stratified by incoming write multiplicity."""
    csr: TheiaCircuit = coerce_circuit(csr_like)
    n, roff, eds = csr.n_coords, csr.row_off, csr.edges
    boundary = set(int(x) for x in csr.sens_idx.tolist()) | set(int(x) for x in csr.mot_idx.tolist())

    dir_pairs: set[tuple[int, int]] = set()
    for i in range(n):
        if i in boundary:
            continue
        for e in range(int(roff[i]), int(roff[i + 1])):
            sg = (int(eds["meta"][e]) & 0xF) - 1
            if sg == 0:
                continue
            for jf in edge_factors(eds, e):
                if jf != i and jf not in boundary:
                    dir_pairs.add((jf, i))

    mut_adj: dict[int, set[int]] = {}
    for src, dst in dir_pairs:
        if (dst, src) in dir_pairs:
            mut_adj.setdefault(src, set()).add(dst)
            mut_adj.setdefault(dst, set()).add(src)

    tris: list[tuple[int, int, int]] = []
    in_tri: set[int] = set()
    for a in sorted(mut_adj):
        for b in sorted(mut_adj[a]):
            if b <= a:
                continue
            for c in sorted(mut_adj[a] & mut_adj[b]):
                if c > b:
                    tris.append((a, b, c))
                    in_tri.update((a, b, c))

    pairs: list[tuple[int, int]] = []
    for a in sorted(mut_adj):
        if a in in_tri:
            continue
        for b in sorted(mut_adj[a]):
            if b > a and b not in in_tri:
                pairs.append((a, b))

    spines: list[tuple[tuple[int, ...], int]] = []
    for group in (*tris, *pairs):
        gset = set(group)
        write_mults: list[int] = []
        upstream_mults: list[int] = []
        for v in group:
            for e in range(int(roff[v]), int(roff[v + 1])):
                meta = int(eds["meta"][e])
                if ((meta & 0xF) - 1) == 0:
                    continue
                mult = meta >> 4
                facs = edge_factors(eds, e)
                if not all(jf in gset for jf in facs):
                    write_mults.append(mult)
                    for jf in facs:
                        if jf in boundary or jf in gset:
                            continue
                        for e2 in range(int(roff[jf]), int(roff[jf + 1])):
                            m2 = int(eds["meta"][e2])
                            if ((m2 & 0xF) - 1) != 0:
                                upstream_mults.append(m2 >> 4)
        direct_m = max(write_mults) if write_mults else 0
        cands = [m for m in upstream_mults if m in (2, 4, 6)]
        m_tier = min(cands) if (direct_m == 8 and cands) else direct_m
        spines.append((group, m_tier))

    return {"spines": spines, "n_triangles": len(tris), "n_pairs": len(pairs), "mutual_adj": mut_adj}


def certify_dark_persistent_cores(
    csr_like: Any,
    z_cur: np.ndarray,
    *,
    u_sens_cur: np.ndarray | Sequence[float] | None = None,
    dark_rollout_steps: int = 8,
    persist_floor: float = 1e-4,
    shunt_share_thr: float = 0.50,
) -> dict[str, Any]:
    """Certify genuinely self-sustaining memory latches via autonomous dark rollout (`u == 0`),
    separating transient sensory-driven echoes from surface single-triangle latches and coupled
    multi-triangle deep cores without arbitrary loop-flux threshold guesses.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    with NonMutationGuard(z_cur):
        zc = np.array(z_cur, dtype=np.float32, copy=True)
        cur_forces = recon_step_f32(csr, zc, u_sens_cur)
        z_dark = zc.copy()
        for _ in range(max(1, int(dark_rollout_steps))):
            z_dark = recon_step_f32(csr, z_dark, None)["z_recon"]
        dark_forces = recon_step_f32(csr, z_dark, None)

    boundary = set(int(x) for x in csr.sens_idx.tolist()) | set(int(x) for x in csr.mot_idx.tolist())
    active_now = {int(i) for i in np.flatnonzero(np.abs(zc) > F32(persist_floor)).tolist()}
    dark_persisting = sorted(
        int(i) for i in np.flatnonzero(np.abs(z_dark) > F32(persist_floor)).tolist() if int(i) not in boundary
    )
    dark_set = set(dark_persisting)

    # Extract active mutual directed links strictly inside `dark_persisting`
    roff, eds = csr.row_off, csr.edges
    adj_in: dict[int, set[int]] = {i: set() for i in dark_persisting}
    adj_out: dict[int, set[int]] = {i: set() for i in dark_persisting}
    for i in dark_persisting:
        for e in range(int(roff[i]), int(roff[i + 1])):
            fl = float(dark_forces["edge_num_flux"][e])
            if int(dark_forces["edge_sign"][e]) == 0 or fl == 0.0:
                continue
            facs = edge_factors(eds, e)
            if all(jf in dark_set for jf in facs) and (fl * float(z_dark[i]) > 0.0):
                for jf in facs:
                    if jf != i:
                        adj_in[i].add(jf)
                        adj_out[jf].add(i)

    latched = sorted(
        i for i in dark_persisting
        if (adj_in[i] & adj_out[i]) or any(adj_out[j] & adj_in[i] for j in adj_out[i])
    )
    latched_set = set(latched)
    mut_adj = {i: (adj_in[i] & adj_out[i]) & latched_set for i in latched}
    tris = [
        (a, b, c)
        for a in latched
        for b in sorted(mut_adj[a])
        if b > a
        for c in sorted(mut_adj[a] & mut_adj[b])
        if c > b
    ]

    tsets = [set(t) for t in tris]
    seen_t: set[int] = set()
    surface_single_triangles: list[list[int]] = []
    coupled_deep_cores: list[dict[str, Any]] = []
    for t0 in range(len(tris)):
        if t0 in seen_t:
            continue
        comp: list[int] = []
        stk = [t0]
        seen_t.add(t0)
        while stk:
            cur = stk.pop()
            comp.append(cur)
            for nb in range(len(tris)):
                if nb not in seen_t and (
                    (tsets[cur] & tsets[nb])
                    or any((adj_out[u] & tsets[nb]) or (adj_in[u] & tsets[nb]) for u in tsets[cur])
                ):
                    seen_t.add(nb)
                    stk.append(nb)
        if len(comp) == 1:
            surface_single_triangles.append(list(tris[comp[0]]))
        else:
            coupled_deep_cores.append(
                {
                    "n_triangles": len(comp),
                    "triangles": [list(tris[ti]) for ti in sorted(comp)],
                    "coords": sorted({v for ti in comp for v in tris[ti]}),
                }
            )

    shunted_now = np.flatnonzero(cur_forces["pure_shunt_share"] >= F32(shunt_share_thr)).astype(int).tolist()
    return {
        "active_coords_now": sorted(active_now),
        "transient_sensory_echo_coords": sorted(active_now - dark_set),
        "certified_dark_persisting_coords": dark_persisting,
        "active_latched_chords": latched,
        "active_triangles": [list(t) for t in tris],
        "surface_single_triangles": surface_single_triangles,
        "coupled_multi_triangle_cores": coupled_deep_cores,
        "denominator_shunted_sites": shunted_now,
        "pure_shunt_share_max": float(np.max(cur_forces["pure_shunt_share"])) if csr.n_coords > 0 else 0.0,
        "dark_rollout_steps": int(dark_rollout_steps),
    }


def measure_graded_spine_recruitment(
    csr_like: Any,
    z_cur: np.ndarray,
    *,
    active_thr: float = 0.05,
    spine_index: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Report blind graded spine recruitment across `m in {2, 4, 6, 8}` and top1-vs-top2 motor margin."""
    csr: TheiaCircuit = coerce_circuit(csr_like)
    idx = spine_index if spine_index is not None else build_static_spine_index(csr)
    zc = np.ascontiguousarray(z_cur, dtype=np.float32)

    total_m = len(idx["spines"])
    recruited_k = 0
    tier_total: dict[int, int] = {2: 0, 4: 0, 6: 0, 8: 0}
    tier_active: dict[int, int] = {2: 0, 4: 0, 6: 0, 8: 0}
    for group, m_tier in idx["spines"]:
        is_act = all(abs(float(zc[v])) > active_thr for v in group)
        if is_act:
            recruited_k += 1
        if m_tier in tier_total:
            tier_total[m_tier] += 1
            if is_act:
                tier_active[m_tier] += 1

    mot_vals = np.abs(zc[csr.mot_idx]) if csr.mot_idx.size > 0 else np.zeros(0, dtype=np.float32)
    if mot_vals.size >= 2:
        order = np.sort(mot_vals)
        top1, top2 = float(order[-1]), float(order[-2])
        margin = top1 - top2
    elif mot_vals.size == 1:
        top1, top2, margin = float(mot_vals[0]), 0.0, float(mot_vals[0])
    else:
        top1 = top2 = margin = 0.0

    by_tier = {
        f"m_{m}": {
            "active_over_total": f"{tier_active[m]}/{tier_total[m]}",
            "fraction": round(tier_active[m] / tier_total[m], 4) if tier_total[m] > 0 else 0.0,
        }
        for m in (2, 4, 6, 8)
    }
    return {
        "recruited_spines": f"{recruited_k}/{total_m}",
        "recruited_k": recruited_k,
        "total_M": total_m,
        "recruited_fraction": round(recruited_k / total_m, 4) if total_m > 0 else 0.0,
        "by_staggered_mult_tier": by_tier,
        "analog_motor_top1": round(top1, 6),
        "analog_motor_top2": round(top2, 6),
        "analog_motor_margin": round(margin, 6),
    }


def extract_trajectory_nerve(
    z_history: Sequence[np.ndarray],
    *,
    coord_subset: Sequence[int] | None = None,
    active_thr: float = 0.10,
    max_vertices: int = 32,
    predicted_edges: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Extract warm co-activation simplicial nerve `(beta_0, beta_1, beta_2)` via
    Eckmann-Hodge simplicial Laplacians and optional map-vs-territory discrepancy.
    """
    if not z_history:
        return {"betti": [0, 0, 0], "n_vertices": 0, "n_edges": 0, "n_triangles": 0}
    mat = np.stack([np.asarray(z, dtype=np.float32) for z in z_history], axis=0)
    if coord_subset is not None:
        cols = [int(c) for c in coord_subset]
    else:
        peaks = np.max(np.abs(mat), axis=0)
        active_cols = np.flatnonzero(peaks > active_thr)
        order = active_cols[np.argsort(-peaks[active_cols])][:max_vertices]
        cols = sorted(int(c) for c in order.tolist())

    act_frames = [
        [c for c in cols if abs(float(mat[t, c])) > active_thr]
        for t in range(mat.shape[0])
    ]
    v_set = sorted({c for fr in act_frames for c in fr})
    e_set: set[tuple[int, int]] = set()
    t_set: set[tuple[int, int, int]] = set()
    visited_transitions: set[tuple[int, int]] = set()
    prev_dom: int | None = None
    for t, fr in enumerate(act_frames):
        for idx_a in range(len(fr)):
            for idx_b in range(idx_a + 1, len(fr)):
                e_set.add((fr[idx_a], fr[idx_b]))
                for idx_c in range(idx_b + 1, len(fr)):
                    t_set.add((fr[idx_a], fr[idx_b], fr[idx_c]))
        if fr:
            dom = max(fr, key=lambda c: abs(float(mat[t, c])))
            if prev_dom is not None and prev_dom != dom:
                a_e, b_e = (prev_dom, dom) if prev_dom < dom else (dom, prev_dom)
                visited_transitions.add((a_e, b_e))
            prev_dom = dom

    hodge = compute_simplicial_hodge_betti(v_set, sorted(e_set), sorted(t_set))
    out: dict[str, Any] = {
        "vertices": v_set,
        "n_vertices": len(v_set),
        "n_edges": len(e_set),
        "n_triangles": len(t_set),
        "betti": list(hodge["betti"]),
        "euler_characteristic": int(hodge.get("euler_betti", hodge.get("euler_poincare", 0))),
    }
    if predicted_edges is not None:
        pred_norm = sorted({(min(int(a), int(b)), max(int(a), int(b))) for a, b in predicted_edges if a != b})
        out["map_vs_territory"] = audit_map_vs_territory_nerve(
            v_set,
            pred_norm,
            [],
            sorted(visited_transitions),
            [],
        )
    return out


def diff_circuit_milestones(
    csr_like: Any,
    z_snap_a: np.ndarray,
    z_snap_b: np.ndarray,
    *,
    dark_rollout_steps: int = 8,
    persist_floor: float = 1e-4,
) -> dict[str, Any]:
    """Weight-free `snap_A -> snap_B` developmental state-reallocation diff across certified dark latches."""
    csr: TheiaCircuit = coerce_circuit(csr_like)
    spine_idx = build_static_spine_index(csr)
    core_a = certify_dark_persistent_cores(
        csr, z_snap_a, dark_rollout_steps=dark_rollout_steps, persist_floor=persist_floor
    )
    core_b = certify_dark_persistent_cores(
        csr, z_snap_b, dark_rollout_steps=dark_rollout_steps, persist_floor=persist_floor
    )
    rec_a = measure_graded_spine_recruitment(csr, z_snap_a, spine_index=spine_idx)
    rec_b = measure_graded_spine_recruitment(csr, z_snap_b, spine_index=spine_idx)

    tris_a = {tuple(t) for t in core_a["active_triangles"]}
    tris_b = {tuple(t) for t in core_b["active_triangles"]}
    za64 = np.asarray(z_snap_a, dtype=np.float64)
    zb64 = np.asarray(z_snap_b, dtype=np.float64)
    na, nb = float(np.linalg.norm(za64)), float(np.linalg.norm(zb64))
    cos_ab = float(za64 @ zb64) / (na * nb) if (na > 1e-15 and nb > 1e-15) else 0.0

    return {
        "n_triangles_a": len(tris_a),
        "n_triangles_b": len(tris_b),
        "newly_consolidated_triangles": [list(t) for t in sorted(tris_b - tris_a)],
        "extinguished_triangles": [list(t) for t in sorted(tris_a - tris_b)],
        "retained_triangles": [list(t) for t in sorted(tris_a & tris_b)],
        "deep_multi_triangle_cores_a": len(core_a["coupled_multi_triangle_cores"]),
        "deep_multi_triangle_cores_b": len(core_b["coupled_multi_triangle_cores"]),
        "recruited_spines_delta": rec_b["recruited_k"] - rec_a["recruited_k"],
        "state_cosine_similarity": round(cos_ab, 6),
        "state_l2_delta": round(float(np.linalg.norm(zb64 - za64)), 6),
    }


def compute_conjunctive_dark_capable_support(
    csr_like: Any,
    *,
    g: float = float(G_F32),
    g_l: float = float(GL_F32),
) -> list[bool]:
    """Compute the greatest-fixed-point conjunctive dark-capable coordinate support `K*` (`u_sens == 0`):
      1. Conjunctive step annihilation (`theia_conjunctiveDarkSupport_stepZero`): any coordinate whose
         active (`s_e != 0`) incoming hyperedges each contain at least one factor outside `K` steps to `0`
         (`0 * z_mod == 0`, eliminating waking*sleep cross-term false positives).
      2. Subcritical source-SCC contraction (`theia_conjunctiveDarkSupport_fluxReduction` +
         `theia_order2_asymmetricDark_stepContraction`): in the surviving sub-hypergraph `G_K`, any
         autonomous source SCC with `Order-1` row gain `< 1` (when `m_order2 == 0`) or pure `Order-2+`
         multiplicity `g * m_eff <= 4 * g_L` (`<= 64/11 ≈ 5.818`) contracts to `0` in finite dark ticks.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    n = csr.n_coords
    roff, eds = csr.row_off, csr.edges
    sens_set = {int(x) for x in csr.sens_idx.tolist()}
    m2_crit = (4.0 * float(g_l)) / float(g)
    alpha1 = float(g) / float(g_l)

    # Pre-extract active (`s_e != 0`) hyperedges per coordinate
    active_edges_by_dst: list[list[tuple[int, tuple[int, ...]]]] = [[] for _ in range(n)]
    watchers: list[list[int]] = [[] for _ in range(n)]
    for dst in range(n):
        if dst in sens_set:
            continue
        for e in range(int(roff[dst]), int(roff[dst + 1])):
            sg, mult = decode_edge_meta(eds["meta"][e])
            if sg == 0:
                continue
            facs = tuple(edge_factors(eds, e))
            active_edges_by_dst[dst].append((int(mult), facs))
            for jf in set(facs):
                watchers[jf].append(dst)

    alive = [True] * n
    for s in sens_set:
        alive[s] = False

    def _cascade_conjunctive_zeroes(seed_queue: list[int]) -> bool:
        dropped = False
        q = list(seed_queue)
        while q:
            dead_u = q.pop()
            for dst in watchers[dead_u]:
                if not alive[dst]:
                    continue
                if not any(all(alive[jf] for jf in facs) for _m, facs in active_edges_by_dst[dst]):
                    alive[dst] = False
                    dropped = True
                    q.append(dst)
        return dropped

    # Initial pass: drop coordinates with zero active edges or depending on `sens_idx`
    init_dead = list(sens_set)
    for i in range(n):
        if alive[i] and not any(all(alive[jf] for jf in facs) for _m, facs in active_edges_by_dst[i]):
            alive[i] = False
            init_dead.append(i)
    _cascade_conjunctive_zeroes(init_dead)

    # Greatest-fixed-point iteration alternating SCC source-contraction pruning and conjunctive cascades
    while True:
        surviving_adj: list[list[int]] = [[] for _ in range(n)]
        has_surviving_self_loop = [False] * n
        for dst in range(n):
            if not alive[dst]:
                continue
            for _m, facs in active_edges_by_dst[dst]:
                if all(alive[jf] for jf in facs):
                    for jf in facs:
                        surviving_adj[jf].append(dst)
                        if jf == dst:
                            has_surviving_self_loop[dst] = True

        dfn = [-1] * n
        low = [0] * n
        on_stack = [False] * n
        stk: list[int] = []
        sccs: list[list[int]] = []
        t_idx = 0

        for start_v in range(n):
            if not alive[start_v] or dfn[start_v] != -1:
                continue
            call_stk: list[tuple[int, int]] = [(start_v, 0)]
            dfn[start_v] = low[start_v] = t_idx
            t_idx += 1
            stk.append(start_v)
            on_stack[start_v] = True
            while call_stk:
                v, nb_i = call_stk[-1]
                nbrs = surviving_adj[v]
                if nb_i < len(nbrs):
                    call_stk[-1] = (v, nb_i + 1)
                    w = nbrs[nb_i]
                    if dfn[w] == -1:
                        dfn[w] = low[w] = t_idx
                        t_idx += 1
                        stk.append(w)
                        on_stack[w] = True
                        call_stk.append((w, 0))
                    elif on_stack[w] and dfn[w] < low[v]:
                        low[v] = dfn[w]
                else:
                    call_stk.pop()
                    if call_stk:
                        p = call_stk[-1][0]
                        if low[v] < low[p]:
                            low[p] = low[v]
                    if low[v] == dfn[v]:
                        comp: list[int] = []
                        while True:
                            u_pop = stk.pop()
                            on_stack[u_pop] = False
                            comp.append(u_pop)
                            if u_pop == v:
                                break
                        sccs.append(comp)

        newly_dead: list[int] = []
        # Walk condensed SCC DAG from sources to sinks (`reversed(sccs)`)
        for comp in reversed(sccs):
            comp_set = set(comp)
            # Check if any node in `comp` receives a surviving active edge with a factor in an ALREADY-surviving upstream SCC
            has_external_driver = False
            max_m1 = 0
            max_m2_plus = 0
            for u in comp:
                u_m1 = 0
                u_m2 = 0
                for mult, facs in active_edges_by_dst[u]:
                    if not all(alive[jf] for jf in facs):
                        continue
                    if any(jf not in comp_set for jf in facs):
                        has_external_driver = True
                    else:
                        if len(facs) == 1:
                            u_m1 += mult
                        else:
                            u_m2 += mult
                if u_m1 > max_m1:
                    max_m1 = u_m1
                if u_m2 > max_m2_plus:
                    max_m2_plus = u_m2

            if has_external_driver:
                continue

            is_cycle = len(comp) >= 2 or (len(comp) == 1 and has_surviving_self_loop[comp[0]])
            self_sustaining = False
            if is_cycle:
                if max_m1 > 0 and max_m2_plus == 0:
                    self_sustaining = (alpha1 * float(max_m1)) >= 1.0 - 1e-12
                elif max_m1 == 0:
                    self_sustaining = float(max_m2_plus) > m2_crit + 1e-12
                else:
                    self_sustaining = (alpha1 * float(max_m1)) >= 1.0 - 1e-12 or float(max_m2_plus) > m2_crit + 1e-12

            if not self_sustaining:
                for u in comp:
                    alive[u] = False
                    newly_dead.append(u)

        if not newly_dead:
            break
        _cascade_conjunctive_zeroes(newly_dead)

    return alive


def audit_bifurcation_and_sleep_margins(
    csr_like: Any,
    z_cur: np.ndarray,
    *,
    sleep_shunt_d0: float = 0.25,
    sleep_wave_steps: int = 16,
    persist_floor: float = 1e-4,
    g: float = float(G_F32),
    g_l: float = float(GL_F32),
    tau: float = float(TAU_F32),
) -> dict[str, Any]:
    """Audit exact `Order-2` quadratic saddle-node consolidation thresholds (`m_crit = 4 g_L / g = 64/11`)
    and pure-denominator sleep-shunt pruning margins (`D^0_erase = m_eff / 4 - g_L / g`), paired with a
    `0`-mutation simulated dark sleep-shunt wave (`OneLawCausalEmergenceAndReadout` §6).
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    roff, eds = csr.row_off, csr.edges
    boundary = set(int(x) for x in csr.sens_idx.tolist()) | set(int(x) for x in csr.mot_idx.tolist())

    m_subcrit_rest = (4.0 * g_l) / g
    m_supercrit_rest = (4.0 * g_l * (1.0 + 2.0 * tau)) / (g * (1.0 - 2.0 * tau))
    m_subcrit_sleep = (4.0 * (g_l + g * float(sleep_shunt_d0))) / g

    with NonMutationGuard(z_cur):
        zc = np.array(z_cur, dtype=np.float32, copy=True)
        forces = recon_step_f32(csr, zc, None)
        dark_cert = certify_dark_persistent_cores(
            csr,
            zc,
            dark_rollout_steps=max(24, int(sleep_wave_steps)),
            persist_floor=persist_floor,
        )

        # Simulate a uniform pure-denominator sleep-shunt wave `D^0_sleep` on interior coordinates (`u = 0`)
        z_sleep = zc.copy()
        d_extra = F32(float(sleep_shunt_d0))
        g32, gl32, tau32 = F32(g), F32(g_l), F32(tau)
        for _ in range(max(1, int(sleep_wave_steps))):
            f_st = recon_step_f32(csr, z_sleep, None)
            s_vec = f_st["S"]
            d_vec = f_st["D"].copy()
            for i in range(csr.n_coords):
                if i not in boundary:
                    d_vec[i] = F32(d_vec[i] + d_extra)
            den = F32(gl32 + F32(g32 * d_vec))
            num = F32(g32 * s_vec)
            y_t = np.divide(num, den, dtype=np.float32)
            z_next = np.zeros_like(y_t)
            pos_m = y_t > tau32
            neg_m = y_t < F32(-tau32)
            z_next[pos_m] = F32(y_t[pos_m] - tau32)
            z_next[neg_m] = F32(y_t[neg_m] + tau32)
            for b_i in boundary:
                z_next[b_i] = f_st["z_recon"][b_i]
            z_sleep = z_next

    # Compute strongly connected components (Tarjan) over interior signed (`s_e != 0`) edges so compile-time
    # dark-calcification checks distinguish genuine recurrent `Order-2` backing (`m_order2_scc`, `m_order2_dark_capable`)
    # from transient feedforward write gates (`+8 * pp * mod` in `F4a`, where `pp` has `is_recurrent == False`).
    signed_adj: list[list[int]] = [[] for _ in range(csr.n_coords)]
    has_self_loop = [False] * csr.n_coords
    for dst in range(csr.n_coords):
        if dst in boundary:
            continue
        for e in range(int(roff[dst]), int(roff[dst + 1])):
            sg, _ = decode_edge_meta(eds["meta"][e])
            if sg == 0:
                continue
            for jf in edge_factors(eds, e):
                if jf not in boundary:
                    signed_adj[jf].append(dst)
                    if jf == dst:
                        has_self_loop[dst] = True

    scc_id = [-1] * csr.n_coords
    is_recurrent_scc = [False] * csr.n_coords
    t_index = 0
    dfn = [-1] * csr.n_coords
    low = [0] * csr.n_coords
    on_stack = [False] * csr.n_coords
    tarjan_stack: list[int] = []
    cur_scc = 0

    for start_v in range(csr.n_coords):
        if start_v in boundary or dfn[start_v] != -1:
            continue
        call_stack: list[tuple[int, int]] = [(start_v, 0)]
        dfn[start_v] = low[start_v] = t_index
        t_index += 1
        tarjan_stack.append(start_v)
        on_stack[start_v] = True
        while call_stack:
            v, nb_idx = call_stack[-1]
            nbrs = signed_adj[v]
            if nb_idx < len(nbrs):
                call_stack[-1] = (v, nb_idx + 1)
                w = nbrs[nb_idx]
                if dfn[w] == -1:
                    dfn[w] = low[w] = t_index
                    t_index += 1
                    tarjan_stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if dfn[w] < low[v]:
                        low[v] = dfn[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if low[v] < low[parent]:
                        low[parent] = low[v]
                if low[v] == dfn[v]:
                    comp: list[int] = []
                    while True:
                        u_pop = tarjan_stack.pop()
                        on_stack[u_pop] = False
                        scc_id[u_pop] = cur_scc
                        comp.append(u_pop)
                        if u_pop == v:
                            break
                    rec = len(comp) >= 2 or (len(comp) == 1 and has_self_loop[comp[0]])
                    for u_c in comp:
                        is_recurrent_scc[u_c] = rec
                    cur_scc += 1

    is_dark_capable = compute_conjunctive_dark_capable_support(csr, g=g, g_l=g_l)

    coord_profiles: list[dict[str, Any]] = []
    subcritical_active: list[int] = []
    fragile_surface_coords: list[int] = []
    sleep_protected_coords: list[int] = []
    calcified_dark_capable_ge18: list[int] = []
    max_m_dark_capable = 0

    for i in range(csr.n_coords):
        if i in boundary:
            continue
        m_order2_static = 0
        m_order2_scc = 0
        m_order2_dark_capable = 0
        m_order2_active = 0
        for e in range(int(roff[i]), int(roff[i + 1])):
            sg, mult = decode_edge_meta(eds["meta"][e])
            if sg == 0:
                continue
            facs = edge_factors(eds, e)
            interior_facs = [jf for jf in facs if jf not in boundary]
            if len(facs) >= 2 and len(interior_facs) >= 2:
                m_order2_static += mult
                if len(interior_facs) == len(facs):
                    if all(scc_id[jf] == scc_id[i] and is_recurrent_scc[i] for jf in facs):
                        m_order2_scc += mult
                    if is_dark_capable[i] and all(is_dark_capable[jf] for jf in facs):
                        m_order2_dark_capable += mult
                if all(abs(float(zc[jf])) > persist_floor for jf in facs) and (
                    float(forces["edge_num_flux"][e]) * float(zc[i]) > 0.0
                ):
                    m_order2_active += mult
        if m_order2_dark_capable > max_m_dark_capable:
            max_m_dark_capable = m_order2_dark_capable
        if m_order2_dark_capable >= 18:
            calcified_dark_capable_ge18.append(i)
        m_eff = m_order2_active if abs(float(zc[i])) > persist_floor else m_order2_dark_capable
        d0_erase = max(0.0, (float(m_eff) / 4.0) - (g_l / g))
        live_d0 = float(forces["pure_shunt_flux"][i])

        if m_eff <= m_subcrit_rest:
            regime = "subcritical_transient"
            if abs(float(zc[i])) > persist_floor:
                subcritical_active.append(i)
        elif d0_erase <= float(sleep_shunt_d0):
            regime = "fragile_surface_latch"
            if abs(float(zc[i])) > persist_floor:
                fragile_surface_coords.append(i)
        else:
            regime = "sleep_protected_core"
            if abs(float(zc[i])) > persist_floor:
                sleep_protected_coords.append(i)

        if abs(float(zc[i])) > persist_floor or m_order2_static > 0:
            coord_profiles.append(
                {
                    "coord": i,
                    "z_cur": round(float(zc[i]), 6),
                    "z_post_sleep_wave": round(float(z_sleep[i]), 6),
                    "m_order2_static": m_order2_static,
                    "m_order2_scc": m_order2_scc,
                    "m_order2_dark_capable": m_order2_dark_capable,
                    "m_order2_active": m_order2_active,
                    "m_eff": m_eff,
                    "d0_erase_threshold": round(d0_erase, 6),
                    "live_d0": round(live_d0, 6),
                    "regime": regime,
                }
            )

    dark_persisting = set(dark_cert["certified_dark_persisting_coords"])
    sleep_surviving = sorted(
        int(i) for i in np.flatnonzero(np.abs(z_sleep) > F32(persist_floor)).tolist() if int(i) not in boundary
    )
    sleep_surviving_set = set(sleep_surviving)
    pruned_by_sleep_wave = sorted(dark_persisting - sleep_surviving_set)

    return {
        "m_critical_rest": round(m_subcrit_rest, 6),
        "m_lock_in_rest": round(m_supercrit_rest, 6),
        "m_critical_under_sleep_wave": round(m_subcrit_sleep, 6),
        "sleep_shunt_d0": round(float(sleep_shunt_d0), 6),
        "sleep_wave_steps": int(sleep_wave_steps),
        "subcritical_active_coords": subcritical_active,
        "fragile_surface_latch_coords": fragile_surface_coords,
        "sleep_protected_core_coords": sleep_protected_coords,
        "dark_persisting_coords": sorted(dark_persisting),
        "sleep_wave_surviving_coords": sleep_surviving,
        "sleep_wave_pruned_coords": pruned_by_sleep_wave,
        "max_m_order2_dark_capable": max_m_dark_capable,
        "calcified_dark_capable_ge18_coords": calcified_dark_capable_ge18,
        "coord_profiles": coord_profiles,
    }



def _block_for_coord(
    coord: int,
    coord_blocks: Mapping[int, str] | Sequence[str] | None,
    default_block: str,
) -> str:
    if coord_blocks is None:
        return default_block
    if isinstance(coord_blocks, Mapping):
        return str(coord_blocks.get(int(coord), default_block))
    if 0 <= int(coord) < len(coord_blocks):
        return str(coord_blocks[int(coord)])
    return default_block


def audit_circuit_design_rules(
    csr_like: Any,
    *,
    max_mult: int = 8,
    max_deg_in: int = 64,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    coord_blocks: Mapping[int, str] | Sequence[str] | None = None,
) -> dict[str, Any]:
    """Audit fan-in/weight cap canonical-factor multiplicity caps (`sum m_e <= 8` across signs), fan-in caps
    (`deg_in <= 64`), and output-isolation motor boundary dark-hallucination firewalls directly on `TheiaCircuit`.
    """
    csr: TheiaCircuit = coerce_circuit(csr_like)
    theia_check(max_mult >= 1 and max_deg_in >= 1, "PREFLIGHT_DESIGN_CAPS", "Invalid fan-in/weight cap cap arguments")
    n = csr.n_coords
    roff, eds = csr.row_off, csr.edges

    smuggling_coords: list[dict[str, Any]] = []
    degree_cap_coords: list[dict[str, Any]] = []
    observed_max_deg = 0
    observed_max_tuple_mult = 0

    for i in range(n):
        e_lo = int(roff[i])
        e_hi = int(roff[i + 1])
        deg = e_hi - e_lo
        if deg > observed_max_deg:
            observed_max_deg = deg
        if deg > int(max_deg_in):
            degree_cap_coords.append(
                {
                    "coord": i,
                    "deg_in": deg,
                    "max_deg_in": int(max_deg_in),
                    "organ_block": _block_for_coord(i, coord_blocks, "W2"),
                }
            )
        tuple_mult: dict[tuple[int, ...], int] = defaultdict(int)
        for e_idx in range(e_lo, e_hi):
            _sg, mult = decode_edge_meta(int(eds["meta"][e_idx]))
            canon_facs = tuple(sorted(edge_factors(eds, e_idx)))
            tuple_mult[canon_facs] += int(mult)
        for c_facs, tot_m in tuple_mult.items():
            if tot_m > observed_max_tuple_mult:
                observed_max_tuple_mult = tot_m
            if tot_m > int(max_mult):
                smuggling_coords.append(
                    {
                        "coord": i,
                        "canonical_factors": c_facs,
                        "coalesced_mult": tot_m,
                        "max_mult": int(max_mult),
                        "organ_block": _block_for_coord(i, coord_blocks, "W1"),
                    }
                )

    is_dark_capable = compute_conjunctive_dark_capable_support(csr, g=float(g), g_l=float(g_l))
    dark_motor_leaks: list[dict[str, Any]] = []
    for m_c in csr.mot_idx.tolist():
        mi = int(m_c)
        for e_idx in range(int(roff[mi]), int(roff[mi + 1])):
            sg, mult = decode_edge_meta(int(eds["meta"][e_idx]))
            if sg == 0:
                continue
            facs = edge_factors(eds, e_idx)
            if all(is_dark_capable[jf] for jf in facs):
                dark_motor_leaks.append(
                    {
                        "motor_coord": mi,
                        "edge_idx": e_idx,
                        "mult": int(mult),
                        "factors": tuple(facs),
                        "organ_block": _block_for_coord(mi, coord_blocks, "W4"),
                    }
                )
                break

    faults: list[dict[str, Any]] = []
    if smuggling_coords:
        faults.append(
            {
                "code": "fan-in/weight cap_MULTIPLICITY_SMUGGLING",
                "organ_block": smuggling_coords[0]["organ_block"],
                "n_violations": len(smuggling_coords),
                "examples": smuggling_coords[:8],
            }
        )
    if degree_cap_coords:
        faults.append(
            {
                "code": "fan-in/weight cap_DEGREE_CAP_EXCEEDED",
                "organ_block": degree_cap_coords[0]["organ_block"],
                "n_violations": len(degree_cap_coords),
                "examples": degree_cap_coords[:8],
            }
        )
    if dark_motor_leaks:
        faults.append(
            {
                "code": "output-isolation_DARK_MOTOR_HALLUCINATION_BYPASS",
                "organ_block": dark_motor_leaks[0]["organ_block"],
                "n_violations": len(dark_motor_leaks),
                "examples": dark_motor_leaks[:8],
            }
        )

    return {
        "holds": len(faults) == 0,
        "observed_max_deg_in": observed_max_deg,
        "observed_max_coalesced_mult": observed_max_tuple_mult,
        "n_smuggling_violations": len(smuggling_coords),
        "n_degree_violations": len(degree_cap_coords),
        "n_dark_motor_leaks": len(dark_motor_leaks),
        "faults": faults,
    }
