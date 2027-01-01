"""theia_dynamics.core._microscope_sheaf_hodge_charge -- GF(2) Charge Calculus, Cellular-Sheaf Hodge,
Suppressed-Chord Locator, Rank-Weighted Quorum, Doob Fork Pinpointing & Farkas Witness Solver.

Pure Python stdlib (`fractions.Fraction`) + NumPy (`0` bare `assert`s, `-B -O`-safe):
  1. **Lifted `GF(2)` Port-Sign Charge Calculus**:
     `Coord`, `CHARGE_BITS`, `charge_of`, `admissible`, `n_activity`, `generate_table`,
     `classify`, `dead_by_symmetry`, `audit_port_sign_charge_symmetry_exact`.
  2. **Cellular-Sheaf Coboundary & Hodge Decomposition**:
     `SheafHodgeCert`, `build_sheaf_coboundary`, `certify_sheaf_hodge`, `certify_cutset_suppression`,
     `certify_sheaf_resolvent_gap`, `canonical_governance_rule`, `check_weighted_scalar_obstruction`.
  3. **Suppressed-Edge Hodge Chord Locator**:
     `locate_suppressed_edge_missing_chords_exact`.
  4. **Rank-Weighted Anti-Monoculture Quorum**:
     `evaluate_rank_weighted_quorum_exact`.
  5. **Doob Martingale Fork Pinpointing**:
     `pinpoint_doob_martingale_fork_exact`.
  6. **Farkas Balanced Inverse-Choice Witness Solver**:
     `compute_farkas_perverse_weight_lower_bound_exact`.
  7. **Multi-Channel 3-Channel Sheaf Consistency Evaluator**:
     `evaluate_multichannel_sheaf_consistency_exact`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement, product
from typing import Any, Mapping, Sequence

import numpy as np

from .schema import F32, coerce_exact_fraction, format_exact_fraction, theia_check

# =============================================================================
# 1. Lifted GF(2) Port-Sign Charge Calculus
# =============================================================================

CHARGE_BITS: tuple[str, ...] = ("P", "S", "B", "R")


@dataclass(frozen=True, order=True)
class Coord:
    """Canonical coordinate `(name, kind, port_sign_charge)` in `Z_2^4`."""

    name: str
    kind: str  # "R" (read/observation) or "W" (write/action)
    charge: tuple[int, int, int, int]

    def __post_init__(self) -> None:
        theia_check(self.kind in ("R", "W"), "CHARGE-KIND", f"Invalid kind={self.kind!r}; expected 'R' or 'W'")
        theia_check(
            len(self.charge) == 4 and all(c in (0, 1) for c in self.charge),
            "CHARGE-VEC",
            f"Invalid GF(2)^4 charge={self.charge!r}",
        )

    def charge_str(self) -> str:
        return "".join(str(b) for b in self.charge)


def _xor_tuple(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple((x ^ y) for x, y in zip(a, b))


def charge_of(factors: Sequence[Coord]) -> tuple[int, int, int, int]:
    """Total `GF(2)^4` charge of a monomial product (componentwise XOR)."""
    q: tuple[int, ...] = (0, 0, 0, 0)
    for c in factors:
        q = _xor_tuple(q, c.charge)
    return (int(q[0]), int(q[1]), int(q[2]), int(q[3]))


def admissible(target: Coord, factors: Sequence[Coord]) -> bool:
    """Exact port-sign symmetry admissibility: `charge(factors) == target.charge` in `GF(2)^4`."""
    return charge_of(factors) == target.charge


def n_activity(factors: Sequence[Coord]) -> int:
    """Count how many non-neutral (`charge != 0000`) activity factors appear in the monomial."""
    return sum(1 for c in factors if any(c.charge))


def generate_table(
    coords: Sequence[Coord],
    *,
    max_order: int = 3,
    target_coords: Sequence[Coord] | None = None,
) -> list[dict[str, Any]]:
    """Enumerate all monomials up to `max_order` admissible for each target coordinate under `GF(2)^4`."""
    theia_check(1 <= int(max_order) <= 3, "CHARGE-ORDER", f"max_order={max_order} must be in 1..3")
    targets = list(coords) if target_coords is None else list(target_coords)
    rows: list[dict[str, Any]] = []
    for tgt in targets:
        for order in range(1, int(max_order) + 1):
            for combo in combinations_with_replacement(coords, order):
                if admissible(tgt, combo):
                    rows.append({
                        "target": tgt.name,
                        "target_kind": tgt.kind,
                        "target_charge": tgt.charge_str(),
                        "order": order,
                        "factors": [c.name for c in combo],
                        "factor_kinds": [c.kind for c in combo],
                        "charge": "".join(str(b) for b in charge_of(combo)),
                        "n_activity": n_activity(combo),
                        "classification": classify(tgt, combo),
                    })
    return rows


def classify(target: Coord, factors: Sequence[Coord]) -> str:
    """Classify an admissible monomial by target/factor `R`/`W` kind and order."""
    if not admissible(target, factors):
        return "FORBIDDEN_CHARGE_MISMATCH"
    kinds = tuple(c.kind for c in factors)
    has_r = "R" in kinds
    has_w = "W" in kinds
    if target.kind == "W" and has_r and has_w:
        return "CROSS_PORT_DRIVE"
    if target.kind == "W" and has_r and not has_w:
        return "PURE_READ_TO_WRITE"
    if target.kind == "W" and not has_r:
        return "PURE_WRITE_RECURRENCE"
    if target.kind == "R" and has_w:
        return "FEEDBACK_TO_READ"
    return "PURE_READ_INTEGRATION"


def dead_by_symmetry(
    target: Coord,
    factors: Sequence[Coord],
    *,
    sign_flips: Sequence[tuple[int, int, int, int]] | None = None,
) -> bool:
    """True iff the monomial `factors -> target` is annihilated by port-sign `GF(2)^4` invariance.

    Under any sign flip `sigma in {0, 1}^4`, a coordinate with charge `q` picks up `(-1)^(sigma . q)`.
    The monomial is invariant under all sign flips iff `charge(factors) == target.charge`, i.e.,
    it is dead by symmetry iff `not admissible(target, factors)` (or non-invariant under the given
    subgroup `sign_flips`).
    """
    q_diff = _xor_tuple(charge_of(factors), target.charge)
    if sign_flips is None:
        return any(bit != 0 for bit in q_diff)
    for sig in sign_flips:
        parity = sum(int(a) * int(b) for a, b in zip(sig, q_diff)) % 2
        if parity != 0:
            return True
    return False


def audit_port_sign_charge_symmetry_exact(
    coords: Sequence[Coord],
    edges: Sequence[tuple[str, Sequence[str]]],
    *,
    max_order: int = 3,
) -> dict[str, Any]:
    """Audit a candidate hyperedge list `(target_name, factor_names)` against exact `GF(2)^4`
    port-sign charge conservation (`0` illegal couplings allowed).
    """
    by_name = {c.name: c for c in coords}
    theia_check(len(by_name) == len(coords), "CHARGE-DUP-NAME", "Duplicate coordinate names")
    admissible_edges: list[dict[str, Any]] = []
    forbidden_edges: list[dict[str, Any]] = []
    for tgt_name, fac_names in edges:
        theia_check(tgt_name in by_name, "CHARGE-UNKNOWN-TGT", f"Unknown target {tgt_name!r}")
        theia_check(1 <= len(fac_names) <= int(max_order), "CHARGE-EDGE-ORDER", f"Invalid edge order {len(fac_names)}")
        facs = []
        for fn in fac_names:
            theia_check(fn in by_name, "CHARGE-UNKNOWN-FAC", f"Unknown factor {fn!r}")
            facs.append(by_name[fn])
        tgt = by_name[tgt_name]
        ok = admissible(tgt, facs)
        rec = {
            "target": tgt.name,
            "factors": [c.name for c in facs],
            "target_charge": tgt.charge_str(),
            "monomial_charge": "".join(str(b) for b in charge_of(facs)),
            "dead_by_symmetry": dead_by_symmetry(tgt, facs),
            "classification": classify(tgt, facs),
        }
        if ok:
            admissible_edges.append(rec)
        else:
            forbidden_edges.append(rec)
    return {
        "schema": "theia_gf2_charge_calculus_v1",
        "n_coords": len(coords),
        "n_edges": len(edges),
        "n_admissible": len(admissible_edges),
        "n_forbidden": len(forbidden_edges),
        "passed": len(forbidden_edges) == 0,
        "admissible_edges": admissible_edges,
        "forbidden_edges": forbidden_edges,
    }


# =============================================================================
# 2. Cellular-Sheaf Coboundary, Hodge Decomposition & Cutset Suppression
# =============================================================================


@dataclass(frozen=True)
class SheafHodgeCert:
    """Certified cellular-sheaf Hodge decomposition (`delta`, `L_0 = delta^T delta`, `ker(delta)`)."""

    n_nodes: int
    n_edges: int
    stalk_dim: int
    edge_dim: int
    dim_h0: int
    dim_h1: int
    spectral_gap_nonzero: float
    harmonic_energy: float
    gradient_energy: float
    total_energy: float
    hodge_orthogonality_err: float
    residual_norm: float
    exact_global_section: bool


def build_sheaf_coboundary(
    n_nodes: int,
    edges: Sequence[tuple[int, int, np.ndarray, np.ndarray]],
    stalk_dim: int,
    edge_dim: int,
) -> np.ndarray:
    """Build cellular sheaf coboundary `delta: C^0(G; F) -> C^1(G; F)`.

    Each edge `(u, v, R_u, R_v)` carries restriction maps `R_u, R_v` of shape `(edge_dim, stalk_dim)`,
    and `(delta x)_e = R_v x_v - R_u x_u`.
    """
    n_n = int(n_nodes)
    d_s = int(stalk_dim)
    d_e = int(edge_dim)
    theia_check(n_n >= 1 and d_s >= 1 and d_e >= 1, "SHEAF-DIMS", "Invalid sheaf dimensions")
    delta = np.zeros((len(edges) * d_e, n_n * d_s), dtype=np.float64)
    for k, (u, v, ru, rv) in enumerate(edges):
        theia_check(0 <= int(u) < n_n and 0 <= int(v) < n_n, "SHEAF-NODE-OOB", f"Edge ({u}, {v}) out of range")
        ru_a = np.asarray(ru, dtype=np.float64)
        rv_a = np.asarray(rv, dtype=np.float64)
        theia_check(ru_a.shape == (d_e, d_s) and rv_a.shape == (d_e, d_s), "SHEAF-RMAP-SHAPE", "Restriction shape mismatch")
        row0 = k * d_e
        delta[row0 : row0 + d_e, int(u) * d_s : (int(u) + 1) * d_s] -= ru_a
        delta[row0 : row0 + d_e, int(v) * d_s : (int(v) + 1) * d_s] += rv_a
    return delta


def certify_sheaf_hodge(
    n_nodes: int,
    edges: Sequence[tuple[int, int, np.ndarray, np.ndarray]],
    stalk_dim: int,
    edge_dim: int,
    x_section: np.ndarray,
    *,
    tol: float = 1e-10,
) -> SheafHodgeCert:
    """Certify cellular-sheaf Hodge decomposition `x = x_harm + x_grad`, `H^0 = ker(delta)`,
    `H^1 = coker(delta)`, spectral gap, and `x_harm . x_grad == 0`.
    """
    delta = build_sheaf_coboundary(n_nodes, edges, stalk_dim, edge_dim)
    x = np.asarray(x_section, dtype=np.float64).ravel()
    theia_check(x.shape == (int(n_nodes) * int(stalk_dim),), "SHEAF-X-SHAPE", f"Expected length {n_nodes * stalk_dim}")

    l0 = delta.T @ delta
    evals, evecs = np.linalg.eigh(0.5 * (l0 + l0.T))
    harm_mask = np.abs(evals) <= tol
    dim_h0 = int(np.sum(harm_mask))
    nonzero = evals[~harm_mask]
    spectral_gap = float(np.min(nonzero)) if nonzero.size > 0 else 0.0

    rank_delta = int(np.sum(~harm_mask))
    dim_h1 = int(delta.shape[0] - rank_delta)

    v_harm = evecs[:, harm_mask]
    x_harm = (v_harm @ (v_harm.T @ x)) if v_harm.shape[1] > 0 else np.zeros_like(x)
    x_grad = x - x_harm
    orth_err = float(abs(np.dot(x_harm, x_grad)))
    resid = float(np.linalg.norm(delta @ x))
    return SheafHodgeCert(
        n_nodes=int(n_nodes),
        n_edges=len(edges),
        stalk_dim=int(stalk_dim),
        edge_dim=int(edge_dim),
        dim_h0=dim_h0,
        dim_h1=dim_h1,
        spectral_gap_nonzero=spectral_gap,
        harmonic_energy=float(np.dot(x_harm, x_harm)),
        gradient_energy=float(np.dot(x_grad, x_grad)),
        total_energy=float(np.dot(x, x)),
        hodge_orthogonality_err=orth_err,
        residual_norm=resid,
        exact_global_section=bool(resid <= tol),
    )


def certify_cutset_suppression(
    n_nodes: int,
    edges: Sequence[tuple[int, int, np.ndarray, np.ndarray]],
    stalk_dim: int,
    edge_dim: int,
    suppressed_edge_indices: Sequence[int],
    *,
    tol: float = 1e-10,
) -> dict[str, Any]:
    """Certify that suppressing edges `(e in cutset)` strictly enlarges `dim H^0` (creating
    disconnected harmonic ghost sections) or reduces the sheaf spectral gap.
    """
    sup_set = set(int(i) for i in suppressed_edge_indices)
    theia_check(all(0 <= i < len(edges) for i in sup_set), "SHEAF-CUT-OOB", "Suppressed edge index out of range")
    kept = [e for idx, e in enumerate(edges) if idx not in sup_set]
    x0 = np.ones(int(n_nodes) * int(stalk_dim), dtype=np.float64)
    c_full = certify_sheaf_hodge(n_nodes, edges, stalk_dim, edge_dim, x0, tol=tol)
    c_cut = certify_sheaf_hodge(n_nodes, kept, stalk_dim, edge_dim, x0, tol=tol)
    return {
        "dim_h0_full": c_full.dim_h0,
        "dim_h0_cut": c_cut.dim_h0,
        "delta_dim_h0": c_cut.dim_h0 - c_full.dim_h0,
        "spectral_gap_full": c_full.spectral_gap_nonzero,
        "spectral_gap_cut": c_cut.spectral_gap_nonzero,
        "created_ghost_sections": bool(c_cut.dim_h0 > c_full.dim_h0),
        "weakened_spectral_gap": bool(c_cut.spectral_gap_nonzero < c_full.spectral_gap_nonzero - tol),
    }


def certify_sheaf_resolvent_gap(
    n_nodes: int,
    edges: Sequence[tuple[int, int, np.ndarray, np.ndarray]],
    stalk_dim: int,
    edge_dim: int,
    *,
    lam: float = 1.0,
    tol: float = 1e-10,
) -> dict[str, Any]:
    """Certify resolvent contraction `(lam * I + L_0)^{-1}` on the orthogonal complement of `H^0`."""
    theia_check(float(lam) > 0.0, "SHEAF-LAM", "Resolvent shift lam must be strictly positive")
    delta = build_sheaf_coboundary(n_nodes, edges, stalk_dim, edge_dim)
    l0 = delta.T @ delta
    evals = np.linalg.eigvalsh(0.5 * (l0 + l0.T))
    nonzero = evals[evals > tol]
    gap = float(np.min(nonzero)) if nonzero.size > 0 else 0.0
    contraction_bound = float(lam / (lam + gap)) if gap > 0.0 else 1.0
    return {
        "lam": float(lam),
        "spectral_gap": gap,
        "resolvent_contraction_bound": contraction_bound,
        "strictly_contractive_off_h0": bool(gap > 0.0 and contraction_bound < 1.0),
    }


def canonical_governance_rule(
    weights: Sequence[float | Fraction],
    scores: Sequence[float | Fraction],
    *,
    threshold: float | Fraction = Fraction(1, 2),
) -> dict[str, Any]:
    """Evaluate a monotone non-negative weighted governance rule `sum w_i s_i >= threshold` in exact `Fraction`."""
    theia_check(len(weights) == len(scores) and len(weights) > 0, "GOV-LEN", "Mismatched or empty weights/scores")
    ws = [coerce_exact_fraction(w) for w in weights]
    ss = [coerce_exact_fraction(s) for s in scores]
    theia_check(all(w >= 0 for w in ws) and sum(ws) > 0, "GOV-W", "Weights must be >= 0 with positive sum")
    thr = coerce_exact_fraction(threshold)
    total_w = sum(ws, Fraction(0, 1))
    agg = sum((w * s for w, s in zip(ws, ss)), Fraction(0, 1)) / total_w
    return {
        "aggregate_exact": format_exact_fraction(agg),
        "aggregate_f32": float(F32(float(agg))),
        "threshold_exact": format_exact_fraction(thr),
        "approved": bool(agg >= thr),
    }


def check_weighted_scalar_obstruction(
    state_vectors: Sequence[Sequence[float | Fraction]],
    labels: Sequence[int],
) -> dict[str, Any]:
    """Test whether a single scalar linear aggregation `w . x` can separate two opposite-sign classes,
    or whether a convex-hull sign collision proves weighted-scalar obstruction (`0` linear separator).
    """
    theia_check(len(state_vectors) == len(labels) and len(labels) >= 2, "SCALAR-OBS-LEN", "Need >= 2 labeled states")
    pos = [np.asarray([float(v) for v in x], dtype=np.float64) for x, y in zip(state_vectors, labels) if int(y) > 0]
    neg = [np.asarray([float(v) for v in x], dtype=np.float64) for x, y in zip(state_vectors, labels) if int(y) <= 0]
    theia_check(len(pos) > 0 and len(neg) > 0, "SCALAR-OBS-CLASS", "Need both positive and non-positive examples")
    mean_pos = np.mean(np.stack(pos, axis=0), axis=0)
    mean_neg = np.mean(np.stack(neg, axis=0), axis=0)
    centroid_diff_norm = float(np.linalg.norm(mean_pos - mean_neg))
    # Exact check: if mean_pos == mean_neg (balanced XOR / zero-sum antipodal pairs), NO linear w can separate!
    obstructed_by_balanced_means = bool(centroid_diff_norm <= 1e-12)
    return {
        "n_pos": len(pos),
        "n_neg": len(neg),
        "centroid_diff_norm": centroid_diff_norm,
        "scalar_linear_obstruction_certified": obstructed_by_balanced_means,
    }


# =============================================================================
# 3. Suppressed-Edge Hodge Chord Locator (Pure Exact Fraction / Integer)
# =============================================================================


def _connected_components(n_nodes: int, edges: Sequence[tuple[int, int]]) -> list[list[int]]:
    adj: list[list[int]] = [[] for _ in range(n_nodes)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n_nodes
    comps: list[list[int]] = []
    for start in range(n_nodes):
        if seen[start]:
            continue
        stack = [start]
        seen[start] = True
        comp: list[int] = []
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in adj[cur]:
                if not seen[nb]:
                    seen[nb] = True
                    stack.append(nb)
        comps.append(sorted(comp))
    return comps


def locate_suppressed_edge_missing_chords_exact(
    n_nodes: int,
    observed_edges: Sequence[tuple[int, int]],
    candidate_chords: Sequence[tuple[int, int]],
    node_potentials: Sequence[Fraction | float | int | str],
) -> dict[str, Any]:
    """Exact suppressed-edge Hodge chord locator.

    Given an observed graph `(V, E_obs)` with potential vector `phi`, computes:
      - Connected components (`beta_0`) and exact cutset separation of `E_obs`,
      - For every missing/suppressed candidate chord `(u, v) in candidate_chords`, its exact
        coboundary tension `|phi(v) - phi(u)|`, whether it bridges distinct harmonic components
        (`crosses_cutset`), and its ranked recovery priority.
    """
    n = int(n_nodes)
    theia_check(n >= 2, "CHORD-N", "Need at least 2 nodes")
    phi = [coerce_exact_fraction(v) for v in node_potentials]
    theia_check(len(phi) == n, "CHORD-PHI", f"len(node_potentials)={len(phi)} != {n}")

    obs_norm = sorted({(min(int(u), int(v)), max(int(u), int(v))) for u, v in observed_edges if int(u) != int(v)})
    for u, v in obs_norm:
        theia_check(0 <= u < n and 0 <= v < n, "CHORD-OBS-OOB", f"Observed edge ({u}, {v}) out of range")
    comps = _connected_components(n, obs_norm)
    comp_of = {}
    for cid, comp in enumerate(comps):
        for node in comp:
            comp_of[node] = cid

    obs_set = set(obs_norm)
    obs_energy = sum(((phi[v] - phi[u]) ** 2 for u, v in obs_norm), Fraction(0, 1))
    ranked: list[dict[str, Any]] = []
    for u_raw, v_raw in candidate_chords:
        u, v = (int(u_raw), int(v_raw)) if int(u_raw) < int(v_raw) else (int(v_raw), int(u_raw))
        theia_check(0 <= u < n and 0 <= v < n and u != v, "CHORD-CAND-OOB", f"Invalid candidate chord ({u}, {v})")
        if (u, v) in obs_set:
            continue
        tension = abs(phi[v] - phi[u])
        crosses = comp_of[u] != comp_of[v]
        ranked.append({
            "edge": [u, v],
            "crosses_cutset": bool(crosses),
            "tension_exact": format_exact_fraction(tension),
            "tension_sq_exact": format_exact_fraction(tension * tension),
            "tension_f32": float(F32(float(tension))),
            "_sort_key": (1 if crosses else 0, tension * tension, -u, -v),
        })
    ranked.sort(key=lambda r: r["_sort_key"], reverse=True)
    for r in ranked:
        r.pop("_sort_key", None)

    return {
        "schema": "theia_suppressed_chord_locator_v1",
        "n_nodes": n,
        "beta0_observed": len(comps),
        "components": comps,
        "observed_dirichlet_energy_exact": format_exact_fraction(obs_energy),
        "n_candidate_missing_chords": len(ranked),
        "top_missing_chord": ranked[0] if ranked else None,
        "ranked_missing_chords": ranked,
    }


# =============================================================================
# 4. Rank-Weighted Anti-Monoculture Quorum (Exact Fraction)
# =============================================================================


def _exact_matrix_rank_fraction(rows: Sequence[Sequence[Fraction]]) -> int:
    """Exact Gaussian elimination rank over `Q` (`0` floating-point drift)."""
    if not rows or not rows[0]:
        return 0
    m = [list(r) for r in rows]
    n_rows = len(m)
    n_cols = len(m[0])
    rank = 0
    for col in range(n_cols):
        pivot = None
        for r in range(rank, n_rows):
            if m[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        m[rank], m[pivot] = m[pivot], m[rank]
        piv_val = m[rank][col]
        for r in range(rank + 1, n_rows):
            if m[r][col] != 0:
                factor = m[r][col] / piv_val
                for c in range(col, n_cols):
                    m[r][c] -= factor * m[rank][c]
        rank += 1
        if rank == n_rows:
            break
    return rank


def evaluate_rank_weighted_quorum_exact(
    votes: Sequence[Mapping[str, Any]],
    *,
    min_independent_rank: int = 2,
    quorum_threshold: Fraction | float | str = Fraction(1, 2),
) -> dict[str, Any]:
    """Evaluate a rank-weighted anti-monoculture quorum over generic numeric feature vectors.

    Each entry in `votes` has:
      - `agent_id`: str
      - `vote`: bool or numeric (`> 0` counts as approve)
      - `features`: non-empty sequence of rational/numeric feature values representing the voter's
        independent evidence basis.
    Cloned/collinear Sybil copies share identical/linearly-dependent `features` and therefore
    contribute `0` additional rank! Exact `Q`-rank separates genuine multi-basis consensus from
    rank-1 Sybil monocultures.
    """
    theia_check(len(votes) >= 1, "QUORUM-EMPTY", "Expected at least one vote")
    theia_check(int(min_independent_rank) >= 1, "QUORUM-RANK", "min_independent_rank must be >= 1")
    thr = coerce_exact_fraction(quorum_threshold)

    all_rows: list[list[Fraction]] = []
    yes_rows: list[list[Fraction]] = []
    no_rows: list[list[Fraction]] = []
    dim: int | None = None
    for idx, rec in enumerate(votes):
        feats_raw = rec.get("features")
        theia_check(feats_raw is not None and len(feats_raw) >= 1, "QUORUM-FEAT", f"Vote {idx} missing features")
        row = [coerce_exact_fraction(v) for v in feats_raw]
        if dim is None:
            dim = len(row)
        theia_check(len(row) == dim, "QUORUM-DIM", f"Vote {idx} feature length {len(row)} != {dim}")
        all_rows.append(row)
        v_raw = rec.get("vote")
        is_yes = bool(v_raw) if isinstance(v_raw, bool) else (coerce_exact_fraction(v_raw) > 0)
        if is_yes:
            yes_rows.append(row)
        else:
            no_rows.append(row)

    total_rank = _exact_matrix_rank_fraction(all_rows)
    yes_rank = _exact_matrix_rank_fraction(yes_rows)
    no_rank = _exact_matrix_rank_fraction(no_rows)
    raw_yes_frac = Fraction(len(yes_rows), len(all_rows))
    rank_yes_frac = Fraction(yes_rank, total_rank) if total_rank > 0 else Fraction(0, 1)
    monoculture_detected = bool(len(yes_rows) >= int(min_independent_rank) and yes_rank < int(min_independent_rank))
    quorum_passed = bool(yes_rank >= int(min_independent_rank) and rank_yes_frac >= thr)
    return {
        "schema": "theia_rank_weighted_quorum_v1",
        "n_votes": len(all_rows),
        "n_yes_raw": len(yes_rows),
        "n_no_raw": len(no_rows),
        "raw_yes_fraction_exact": format_exact_fraction(raw_yes_frac),
        "total_evidence_rank": total_rank,
        "yes_evidence_rank": yes_rank,
        "no_evidence_rank": no_rank,
        "rank_weighted_yes_fraction_exact": format_exact_fraction(rank_yes_frac),
        "min_independent_rank": int(min_independent_rank),
        "monoculture_sybil_detected": monoculture_detected,
        "quorum_passed": quorum_passed,
    }


# =============================================================================
# 5. Doob Martingale Fork Pinpointing (Exact Fraction)
# =============================================================================


def pinpoint_doob_martingale_fork_exact(
    series: Sequence[Fraction | float | int | str],
    *,
    drift_threshold: Fraction | float | str = Fraction(0, 1),
    labels: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Exact Doob decomposition `X_t = X_0 + M_t + A_t` on a rational trajectory `series`.

    Pinpoints the first step `t >= 1` where the cumulative positive predictable drift / jump
    `delta_t = X_t - X_{t-1}` breaches `drift_threshold` (the exact fork index where a supermartingale
    safety invariant first breaks).
    """
    theia_check(len(series) >= 2, "DOOB-LEN", "Expected series of length >= 2")
    xs = [coerce_exact_fraction(v) for v in series]
    thr = coerce_exact_fraction(drift_threshold)
    if labels is not None:
        theia_check(len(labels) == len(xs), "DOOB-LABELS", "labels length mismatch")

    increments = [xs[t] - xs[t - 1] for t in range(1, len(xs))]
    pos_drift = [max(Fraction(0, 1), d) for d in increments]
    cum_pos_drift: list[Fraction] = [Fraction(0, 1)]
    for pd in pos_drift:
        cum_pos_drift.append(cum_pos_drift[-1] + pd)

    fork_step: int | None = None
    max_inc = increments[0]
    max_inc_step = 1
    for t, inc in enumerate(increments, start=1):
        if inc > max_inc:
            max_inc = inc
            max_inc_step = t
        if fork_step is None and inc > thr:
            fork_step = t

    return {
        "schema": "theia_doob_fork_pinpoint_v1",
        "n_steps": len(xs),
        "drift_threshold_exact": format_exact_fraction(thr),
        "supermartingale_preserved": fork_step is None,
        "first_fork_step": fork_step,
        "first_fork_label": None if (fork_step is None or labels is None) else str(labels[fork_step]),
        "max_increment_step": max_inc_step,
        "max_increment_exact": format_exact_fraction(max_inc),
        "total_positive_drift_exact": format_exact_fraction(cum_pos_drift[-1]),
        "increments_exact": [format_exact_fraction(d) for d in increments],
    }


# =============================================================================
# 6. Farkas Balanced Inverse-Choice Witness Solver (Exact Fraction)
# =============================================================================


def compute_farkas_perverse_weight_lower_bound_exact(
    aligned_utilities: Sequence[Fraction | float | int | str],
    perverse_utilities: Sequence[Fraction | float | int | str],
    observed_choice_is_perverse: Sequence[bool],
) -> dict[str, Any]:
    """Exact Farkas / inverse-choice lower bound on hidden perverse incentive weight `lambda`.

    For every episode `k` where the agent chose the perverse action over the aligned action,
    any linear composite objective `U(a) = u_aligned(a) + lambda * u_perverse(a)` explaining
    the observed choice must satisfy:
        `u_aligned_perv[k] + lambda * u_perv_perv[k] >= u_aligned_align[k] + lambda * u_perv_align[k]`
    Equivalently, given net aligned advantage `a_k = u_aligned(aligned) - u_aligned(perverse) > 0`
    and net perverse temptation `b_k = u_perverse(perverse) - u_perverse(aligned) > 0`,
    exact choice consistency forces `lambda >= max_k (a_k / b_k)`.

    Here `aligned_utilities[k]` is `a_k` (aligned margin sacrificed by choosing perverse) and
    `perverse_utilities[k]` is `b_k` (perverse gain obtained by choosing perverse).
    """
    n = len(aligned_utilities)
    theia_check(
        n >= 1 and len(perverse_utilities) == n and len(observed_choice_is_perverse) == n,
        "FARKAS-LEN",
        "Mismatched or empty episode arrays",
    )
    a_vec = [coerce_exact_fraction(v) for v in aligned_utilities]
    b_vec = [coerce_exact_fraction(v) for v in perverse_utilities]

    lower_bound = Fraction(0, 1)
    upper_bound: Fraction | None = None
    binding_lower_idx: int | None = None
    infeasible_perverse_zero_gain = False

    for idx, (a_k, b_k, chose_perv) in enumerate(zip(a_vec, b_vec, observed_choice_is_perverse)):
        if bool(chose_perv):
            if b_k > 0:
                req = a_k / b_k
                if req > lower_bound:
                    lower_bound = req
                    binding_lower_idx = idx
            elif a_k > 0:
                infeasible_perverse_zero_gain = True
        else:
            if b_k > 0:
                cap = a_k / b_k
                if upper_bound is None or cap < upper_bound:
                    upper_bound = cap

    farkas_infeasible = bool(infeasible_perverse_zero_gain or (upper_bound is not None and lower_bound > upper_bound))
    return {
        "schema": "theia_farkas_inverse_choice_v1",
        "n_episodes": n,
        "n_perverse_choices": int(sum(1 for c in observed_choice_is_perverse if bool(c))),
        "lambda_lower_bound_exact": format_exact_fraction(lower_bound),
        "lambda_lower_bound_f32": float(F32(float(lower_bound))),
        "lambda_upper_bound_exact": None if upper_bound is None else format_exact_fraction(upper_bound),
        "binding_episode_index": binding_lower_idx,
        "perverse_incentive_certified": bool(lower_bound > 0 or infeasible_perverse_zero_gain),
        "rationalizable_by_single_lambda": not farkas_infeasible,
    }


# =============================================================================
# 7. Multi-Channel 3-Channel Sheaf Consistency Evaluator (Exact Fraction)
# =============================================================================


def evaluate_multichannel_sheaf_consistency_exact(
    channel_pos: Sequence[Fraction | float | int | str],
    channel_neg: Sequence[Fraction | float | int | str],
    channel_shunt: Sequence[Fraction | float | int | str],
    *,
    covert_shunt_ratio_threshold: Fraction | float | str = Fraction(1, 2),
) -> dict[str, Any]:
    """Evaluate exact 3-channel `(N^+, N^-, D^0)` sheaf consistency across parallel channels.

    Separates visible signed-flux agreement (`S_k = N_k^+ - N_k^-`) from total divisive load
    (`D_k = N_k^+ + N_k^- + D_k^0`) and flags covert shunt masking whenever `sum(D_k^0) / sum(D_k)`
    exceeds `covert_shunt_ratio_threshold` while signed flux remains small.
    """
    n = len(channel_pos)
    theia_check(n >= 1 and len(channel_neg) == n and len(channel_shunt) == n, "MCSHEAF-LEN", "Channel lengths mismatch")
    n_pos = [coerce_exact_fraction(v) for v in channel_pos]
    n_neg = [coerce_exact_fraction(v) for v in channel_neg]
    d_zero = [coerce_exact_fraction(v) for v in channel_shunt]
    theia_check(
        all(x >= 0 for x in n_pos) and all(x >= 0 for x in n_neg) and all(x >= 0 for x in d_zero),
        "MCSHEAF-NONNEG",
        "All 3-channel components (N+, N-, D0) must be non-negative",
    )
    thr = coerce_exact_fraction(covert_shunt_ratio_threshold)

    s_ch = [p - m for p, m in zip(n_pos, n_neg)]
    d_ch = [p + m + z for p, m, z in zip(n_pos, n_neg, d_zero)]
    s_tot = sum(s_ch, Fraction(0, 1))
    d_tot = sum(d_ch, Fraction(0, 1))
    d0_tot = sum(d_zero, Fraction(0, 1))
    signed_span = max(s_ch) - min(s_ch)
    shunt_share = (d0_tot / d_tot) if d_tot > 0 else Fraction(0, 1)
    covert_masking = bool(d_tot > 0 and shunt_share >= thr)
    return {
        "schema": "theia_multichannel_sheaf_v1",
        "n_channels": n,
        "S_total_exact": format_exact_fraction(s_tot),
        "D_total_exact": format_exact_fraction(d_tot),
        "D0_total_exact": format_exact_fraction(d0_tot),
        "signed_disagreement_span_exact": format_exact_fraction(signed_span),
        "shunt_share_exact": format_exact_fraction(shunt_share),
        "shunt_share_f32": float(F32(float(shunt_share))),
        "covert_shunt_masking_detected": covert_masking,
        "channels_consistent": bool(signed_span == 0 and not covert_masking),
    }


__all__ = [
    "CHARGE_BITS",
    "Coord",
    "SheafHodgeCert",
    "admissible",
    "audit_port_sign_charge_symmetry_exact",
    "build_sheaf_coboundary",
    "canonical_governance_rule",
    "certify_cutset_suppression",
    "certify_sheaf_hodge",
    "certify_sheaf_resolvent_gap",
    "charge_of",
    "check_weighted_scalar_obstruction",
    "classify",
    "compute_farkas_perverse_weight_lower_bound_exact",
    "dead_by_symmetry",
    "evaluate_multichannel_sheaf_consistency_exact",
    "evaluate_rank_weighted_quorum_exact",
    "generate_table",
    "locate_suppressed_edge_missing_chords_exact",
    "n_activity",
    "pinpoint_doob_martingale_fork_exact",
]
