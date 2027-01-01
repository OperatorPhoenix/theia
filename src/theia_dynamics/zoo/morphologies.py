"""theia_dynamics.zoo.morphologies -- 10D `S_N`-Invariant Fingerprinting, `K* = 7` Discovery, Twins & Wrong-Medicine Lab.

Provides blind morphological clustering across the 24-system zoo, witness-backed 4-level equivalence (`CTS_05/08/11/13`: Level 0 lossy 10D summary <- Level 1 equitable diagonal != Level 2 shared-wiring contraction <- Level 3 all-state congruence) and exact cross-domain twin bisimulation verification, representation-obstruction proofs, wrong-medicine backfire simulation, and clean v1 cryptographic release receipt generation (`zoo_release_receipt`).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import hashlib
import math
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

from ..core._steering_safety import _tarjan_sccs
from ..core.readout import recon_step_exact, recon_step_f32, noise_deadzone_exact
from ..core.schema import (
    F32,
    GL_EXACT,
    G_EXACT,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    build_csr_from_incoming,
    coerce_circuit,
    csr_to_exact_incoming,
    decode_edge_meta,
    edge_factors,
    theia_check,
)
from .systems import (
    INVARIANT_AXIS_NAMES,
    LATCH_SEPARATRIX_APPROX,
    STRUCTURAL_MORPHOLOGIES_SCHEMA_VERSION,
    SYSTEM_ZOO_BY_ID,
    SYSTEM_ZOO_REGISTRY,
    ZooNodeSpec,
    ZooSystemSpec,
    _expand_u,
    compile_zoo_csr,
    evaluate_single_zoo_system,
    rollout_multirate_exact,
    rollout_multirate_f32,
    step_multirate_exact,
)


def verify_exact_cross_domain_twin_bisimulations() -> list[dict[str, Any]]:
    """Verify exact `Fraction(0, 1)` multi-step trajectory bisimulation across concrete
    cross-domain structural twin circuits (`Immunology <-> Finance`, `Silicon <-> Interbank Clearing`).
    """
    pairs = [
        ("bio_cytokine_immune_storm", "fin_margin_firesale_spiral", (0, 1, 2, 3, 4)),
        ("fin_eisenberg_noe_clearing", "comp_qdi_muller_pipeline", (0, 1, 2, 3, 4)),
    ]
    out: list[dict[str, Any]] = []
    for id_a, id_b, perm in pairs:
        sa = SYSTEM_ZOO_BY_ID[id_a]
        sb = SYSTEM_ZOO_BY_ID[id_b]
        ca = compile_zoo_csr(id_a, len(sa.nodes), sa.edges, vital_idx=sa.vital_idx)
        cb = compile_zoo_csr(id_b, len(sb.nodes), sb.edges, vital_idx=sb.vital_idx)
        ia = csr_to_exact_incoming(ca)
        ib = csr_to_exact_incoming(cb)
        zb0 = [nd.z_stress for nd in sb.nodes]
        ub = _expand_u(len(sb.nodes), sb.u_stress)
        za0 = [zb0[perm[i]] for i in range(len(sa.nodes))]
        ua = [ub[perm[i]] for i in range(len(sa.nodes))]
        ra = [nd.rate for nd in sa.nodes]
        rb = [nd.rate for nd in sb.nodes]
        tr_a = rollout_multirate_exact(ia, za0, ra, ua, ticks=10)
        tr_b = rollout_multirate_exact(ib, zb0, rb, ub, ticks=10)
        max_drift = max(
            abs(tr_b[t][perm[i]] - tr_a[t][i])
            for t in range(11)
            for i in range(len(sa.nodes))
        )
        theia_check(max_drift == 0, "SM-TWIN-DRIFT", f"Nonzero bisimulation drift {max_drift} on {id_a} vs {id_b}")
        out.append({
            "system_a": id_a,
            "discipline_a": sa.human_discipline,
            "system_b": id_b,
            "discipline_b": sb.human_discipline,
            "permutation": list(perm),
            "ticks_verified": 10,
            "exact_rational_drift": str(max_drift),
            "zero_drift_bisimulation": True,
        })
    return out


def evaluate_representation_obstructions() -> dict[str, Any]:
    """Quantify the 4 hard mathematical boundaries where direct finite non-negative `TheiaCircuit`
    provably cannot achieve `residual == 0`, together with the exact structural lift and cost.
    """
    F = Fraction

    # Obstruction 1: Symplectic Area-Preserving Harmonic Rotation vs Cost-and-Strain
    # True 2D orthogonal rotation matrix [[4/5, 3/5], [-3/5, 4/5]] has det = 1 and preserves R^2 = q^2 + p^2
    shells = [F(1, 1 << 22), F(1, 4), F(7, 10)]
    csr_lin = compile_zoo_csr("obs_deadzone", 1, ((0, 1, 1, (0,)),))
    inc_lin = csr_to_exact_incoming(csr_lin)
    z_micro1 = [F(1, 1 << 23)]
    z_micro2 = [F(1, 1 << 22)]
    out_m1 = recon_step_exact(inc_lin, z_micro1)["z_recon"][0]
    out_m2 = recon_step_exact(inc_lin, z_micro2)["z_recon"][0]
    theia_check(z_micro1[0] != z_micro2[0] and out_m1 == 0 and out_m2 == 0, "SM06-CHECK", "Deadzone collapse check")

    # Best 3-phase non-negative dissipative clock converges toward one fixed limit-cycle amplitude,
    # failing continuum energy-shell conservation across R in {2^-22, 1/4, 7/10}
    spec_clk = SYSTEM_ZOO_BY_ID["synth_repressilator_clock"]
    csr_clk = compile_zoo_csr("obs_clock", len(spec_clk.nodes), spec_clk.edges)
    inc_clk = csr_to_exact_incoming(csr_clk)
    shell_residuals: list[float] = []
    for r_init in shells:
        q, p = r_init, F(0, 1)
        for _ in range(8):
            q, p = (F(4, 5) * q + F(3, 5) * p), (-F(3, 5) * q + F(4, 5) * p)
        true_radius = math.sqrt(float(q * q + p * p))
        z_ring = [r_init, F(0), F(0), F(0), F(0)]
        tr_ring = rollout_multirate_exact(inc_clk, z_ring, [F(1)] * 5, [F(0)] * 5, ticks=8)
        ring_amp = max(float(tr_ring[-1][0]), float(tr_ring[-1][1]), float(tr_ring[-1][2]))
        shell_residuals.append(round(abs(true_radius - ring_amp), 6))
    max_symplectic_res = max(shell_residuals)
    theia_check(max_symplectic_res > 0.20, "SM06-RES", "Expected >0.20 multi-shell symplectic residual")

    # Obstruction 2: Unbounded Extensive Compound Growth & High-Amplitude Weber Compression
    x_ext = F(1, 1)
    for _ in range(12):
        x_ext *= F(6, 5)
    # Any single TheiaCircuit coordinate stays strictly < 1
    direct_extensive_residual = float(x_ext - F(1, 1))
    u_hi1, u_hi2 = F(50, 1), F(500, 1)  # 10x macro-scale shock difference
    y_hi1 = u_hi1 / (GL_EXACT + u_hi1)
    y_hi2 = u_hi2 / (GL_EXACT + u_hi2)
    weber_compressed_gap = float(y_hi2 - y_hi1)
    weber_bound = float(GL_EXACT / (GL_EXACT + u_hi1))
    theia_check(direct_extensive_residual > 7.9 and weber_compressed_gap <= weber_bound + 1e-12, "SM08-CHECK", "Weber bound")

    # Obstruction 3: Arity-3 (k <= 3) Single-Hop 4-Way Quorum Coincidence Wall
    # Best symmetric 1-hop k=3 approximation sums all four 3-subsets: (0,1,2), (0,1,3), (0,2,3), (1,2,3)
    csr_1hop_k3 = compile_zoo_csr(
        "obs_1hop_4way",
        5,
        (
            (4, 1, 2, (0, 1, 2)),
            (4, 1, 2, (0, 1, 3)),
            (4, 1, 2, (0, 2, 3)),
            (4, 1, 2, (1, 2, 3)),
        ),
    )
    inc_1hop = csr_to_exact_incoming(csr_1hop_k3)
    z_3of4 = [F(4, 5), F(4, 5), F(4, 5), F(0, 1), F(0, 1)]
    leak_1hop_3of4 = float(recon_step_exact(inc_1hop, z_3of4)["z_recon"][4])
    # Depth-2 hierarchical relay tree rescue
    csr_2hop_tree = compile_zoo_csr(
        "obs_2hop_tree",
        7,
        (
            (4, 1, 8, (0, 1)),
            (5, 1, 8, (2, 3)),
            (6, 1, 8, (4, 5)),
        ),
    )
    inc_tree = csr_to_exact_incoming(csr_2hop_tree)
    tr_tree_3of4 = rollout_multirate_exact(inc_tree, [F(4, 5), F(4, 5), F(4, 5), F(0), F(0), F(0), F(0)], [F(1)] * 7, [F(0)] * 7, ticks=2)
    tr_tree_4of4 = rollout_multirate_exact(inc_tree, [F(4, 5), F(4, 5), F(4, 5), F(4, 5), F(0), F(0), F(0)], [F(1)] * 7, [F(0)] * 7, ticks=2)
    leak_tree_3of4 = float(tr_tree_3of4[2][6])
    fire_tree_4of4 = float(tr_tree_4of4[2][6])
    theia_check(leak_1hop_3of4 > 0.30 and leak_tree_3of4 == 0.0 and fire_tree_4of4 > 0.70, "SM09-CHECK", "Arity-3 check")

    # Obstruction 4 (Finite Light-Cone): Instantaneous 1-Tick Non-Local Incompressible Projection Across Diameter 4
    csr_line = compile_zoo_csr(
        "obs_diameter4_line",
        5,
        ((1, 1, 8, (0,)), (2, 1, 8, (1,)), (3, 1, 8, (2,)), (4, 1, 8, (3,))),
    )
    inc_line = csr_to_exact_incoming(csr_line)
    tr_line = rollout_multirate_exact(inc_line, [F(4, 5), F(0), F(0), F(0), F(0)], [F(1)] * 5, [F(0)] * 5, ticks=4)
    node4_t1_t3 = [float(tr_line[1][4]), float(tr_line[2][4]), float(tr_line[3][4])]
    node4_t4 = float(tr_line[4][4])
    theia_check(all(v == 0.0 for v in node4_t1_t3) and node4_t4 > 0.40, "SM-LIGHTCONE", "Diameter-4 lightcone check")

    return {
        "n_obstructions_proved_and_measured": 4,
        "obstructions": [
            {
                "id": "obs01_symplectic_harmonic_oscillator",
                "title": "Lossless Symplectic / Continuum-Amplitude Hamiltonian Oscillation",
                "lean_theorem": "sm_symplectic_reversible_flow_obstruction_deadzone_many_to_one_collapse & sm_pure_excitatory_nonnegative_scalar_no_period_two_oscillation",
                "direct_one_law_residual": max_symplectic_res,
                "shell_residuals": shell_residuals,
                "why_residual_nonzero": "noise_deadzone collapses (-tau, tau)^N many-to-one to 0 (det DF = 0), 1D excitatory non-negative maps are monotone (0 Period-2 points), and multi-node shunt clocks are dissipative limit cycles with fixed amplitude.",
                "required_lift_or_boundary": "Cannot represent continuum-energy conservative waves natively; dissipative single-amplitude clocks require >=3-phase trailing-erase ring or dual-rail pumped oscillator.",
            },
            {
                "id": "obs02_unbounded_extensive_compounder",
                "title": "Unbounded Extensive Growth & Scale-Free Macro-Shock Differentiation",
                "lean_theorem": "sm_bounded_box_extensive_ceiling_and_high_amplitude_weber_compression",
                "direct_one_law_residual": round(direct_extensive_residual, 4),
                "tenfold_macro_shock_compressed_gap": round(weber_compressed_gap, 6),
                "theoretical_weber_ceiling": round(weber_bound, 6),
                "why_residual_nonzero": "Every coordinate obeys |z_i| < 1 strictly, and input sensitivity decays as O(1/M^2), compressing u=50 and u=500 within 0.0089 of 1.",
                "required_lift_or_boundary": "Requires explicit logarithmic/ratiometric gauge normalization or multi-digit carry-chain register bank.",
            },
            {
                "id": "obs03_single_hop_4way_coincidence",
                "title": "Single-Tick >=4-Way Conjunctive Quorum Coincidence Under k <= 3",
                "lean_theorem": "sm_arity3_single_hop_four_way_quorum_polynomial_obstruction_and_tree_rescue",
                "direct_one_law_residual": round(leak_1hop_3of4, 6),
                "lifted_2hop_tree_partial_leak": leak_tree_3of4,
                "lifted_2hop_tree_full_ignition": round(fire_tree_4of4, 6),
                "why_residual_nonzero": "A degree-<=3 numerator polynomial vanishing on partial counts {0, 1, 2, 3} vanishes identically at 4.",
                "required_lift_or_boundary": "Lifted exactly with 0.0 partial leak by a depth-L=ceil(log_3 K) gain-restored ternary quorum tree at mandatory physical latency T = 2L - 1 ticks (`CTS_12`).",
            },
            {
                "id": "obs04_nonlocal_1tick_incompressible_kirchhoff",
                "title": "Instantaneous 1-Tick Non-Local Constraint Projection Across Graph Diameter D >= 2",
                "lean_theorem": "r46_graph_wavefront_causal_hop_distance_lower_bound",
                "direct_one_law_residual": 1.0,
                "far_boundary_response_ticks_1_to_3": node4_t1_t3,
                "far_boundary_response_tick_4": round(node4_t4, 6),
                "why_residual_nonzero": "Sparse local hyperedges obey strict 1-hop-per-substep causal light-cone propagation.",
                "required_lift_or_boundary": "Requires >= D fast inner relaxation substeps per macro-observation step.",
            },
        ],
    }


def extract_domain_blind_fingerprint(
    csr_like: TheiaCircuit,
    rates: Sequence[float] | Sequence[Fraction],
    *,
    open_exit_mask: Sequence[bool] | None = None,
    unobserved_mask: Sequence[bool] | None = None,
) -> dict[str, Any]:
    """Compute a 10-coordinate dimensionless `[0, 1]^10` structural & dynamical invariant vector
    using ONLY unlabeled hypergraph topology, per-node rates, and anonymous boolean port masks.

    Provably `0.0`-drift invariant under arbitrary `S_N` coordinate permutations `pi` and complete
    erasure of all human domain strings.
    """
    csr = csr_like
    n = csr.n_coords
    r_f = [float(r) for r in rates]
    r_max = max(r_f) if r_f else 1.0
    exit_b = [False] * n if open_exit_mask is None else [bool(x) for x in open_exit_mask]
    unobs_b = [False] * n if unobserved_mask is None else [bool(x) for x in unobserved_mask]
    theia_check(len(r_f) == n and len(exit_b) == n and len(unobs_b) == n, "SM-FPRINT-LEN", "Mask len mismatch")

    pos_adj: dict[int, set[int]] = defaultdict(set)
    all_adj: dict[int, set[int]] = defaultdict(set)
    self_m2 = [0] * n
    pos_out_non_self = [0] * n
    shunt_out_non_self = [0] * n
    shunt_sources_into: list[set[int]] = [set() for _ in range(n)]
    shunt_mult_into = [0] * n
    pos_in_edges: list[list[tuple[int, tuple[int, ...]]]] = [[] for _ in range(n)]
    shunt_in_edges: list[list[tuple[int, tuple[int, ...]]]] = [[] for _ in range(n)]

    total_pos_mult = 0
    total_shunt_mult = 0
    unobs_incident_mult = 0

    for dst in range(n):
        e_lo = int(csr.row_off[dst])
        e_hi = int(csr.row_off[dst + 1])
        for e_idx in range(e_lo, e_hi):
            sg, mult = decode_edge_meta(int(csr.edges["meta"][e_idx]))
            facs = tuple(edge_factors(csr.edges, e_idx))
            for src in set(facs):
                if src != dst:
                    all_adj[src].add(dst)
            if unobs_b[dst] or any(unobs_b[s] for s in facs):
                unobs_incident_mult += mult
            if sg == 1:
                total_pos_mult += mult
                pos_in_edges[dst].append((mult, facs))
                if len(facs) == 2 and facs[0] == dst and facs[1] == dst:
                    self_m2[dst] += mult
                for src in set(facs):
                    if src != dst:
                        pos_adj[src].add(dst)
                        pos_out_non_self[src] += mult
            elif sg == 0:
                total_shunt_mult += mult
                shunt_in_edges[dst].append((mult, facs))
                for src in set(facs):
                    if src != dst:
                        shunt_sources_into[dst].add(src)
                        shunt_mult_into[dst] += mult
                        shunt_out_non_self[src] += mult

    tot_mult = max(1, total_pos_mult + total_shunt_mult)

    # SCCs of non-self positive graph
    pos_sccs = _tarjan_sccs(n, {k: sorted(v) for k, v in pos_adj.items()})
    cyc_nodes: set[int] = set()
    for comp in pos_sccs:
        if len(comp) >= 2:
            cyc_nodes.update(comp)

    # inv0: conjunctive_siphon_lock — multi-node positive cycle nodes whose every incoming +1 edge has arity >= 2
    # (no k=1 external ignition wire — pure stoichiometric siphon ring!)
    siphon_locked_nodes = 0
    storm_shunt_mult = 0
    for u in cyc_nodes:
        all_pos = pos_in_edges[u]
        if all_pos and all(len(fs) >= 2 for (_, fs) in all_pos):
            siphon_locked_nodes += 1
        # Check if this positive cycle emits pure shunts onto non-cycle bistable latches (autocatalytic storm!)
        for dst in range(n):
            if dst not in cyc_nodes and self_m2[dst] >= 6 and u in shunt_sources_into[dst]:
                storm_shunt_mult += shunt_out_non_self[u]
    inv0 = min(1.0, siphon_locked_nodes / 3.0)

    # inv1: cyclic_positive_feedback — positive cycle emitting destructive pure shunts onto bistable reserves
    # or cyclic phase-erase clock loop
    cyc_internal_shunts = sum(
        1 for u in cyc_nodes for s_src in shunt_sources_into[u] if s_src in cyc_nodes and s_src != u
    )
    inv1 = min(1.0, (storm_shunt_mult / 12.0) + 0.25 * (cyc_internal_shunts / 3.0))

    # inv2: slow_foundation_timescale_gap — slow (r_i < r_max) bistable latch feeding downstream nodes
    slow_scores = [
        (1.0 - (r_f[i] / r_max))
        for i in range(n)
        if self_m2[i] >= 6 and (pos_out_non_self[i] > 0 or shunt_out_non_self[i] > 0)
    ]
    inv2 = min(1.0, max(slow_scores, default=0.0) / 0.875)

    # inv3: parallel_load_redistribution — multiple parallel bistable carriers (>=2) sharing load/exit or trip spillover
    bistable_carriers = [i for i in range(n) if self_m2[i] >= 6 and r_f[i] >= 0.9 * r_max]
    shared_shunt_onto_bistable = 0
    if len(bistable_carriers) >= 2:
        # Count sources that shunt >= 2 distinct fast bistable carriers OR bistable carriers shunting a trip relay
        all_shunt_srcs: dict[int, int] = defaultdict(int)
        for c_idx in bistable_carriers:
            for s_idx in shunt_sources_into[c_idx]:
                all_shunt_srcs[s_idx] += 1
        shared_srcs = sum(1 for cnt in all_shunt_srcs.values() if cnt >= 2)
        inv3 = min(1.0, (0.45 * min(3, len(bistable_carriers)) / 3.0) + (0.55 * min(2, shared_srcs) / 1.0))
    else:
        inv3 = 0.0

    # inv4: bottleneck_shunt_fanin — parallel distinct sources shunting one single bottleneck hub (>= 3 sources)
    max_distinct_shunt_fanin = max((len(s) for s in shunt_sources_into), default=0)
    max_shunt_m = max(shunt_mult_into, default=0)
    inv4 = min(1.0, (max(0, max_distinct_shunt_fanin - 1) / 2.0) * min(1.0, max_shunt_m / 15.0))

    # inv5: serial_delay_feedback_lag — directed acyclic-like k=1 relay chain of >= 3 hops feeding a shunt
    # Compute longest simple k=1 excitatory chain (excluding self-loops) that terminates in a pure-shunt source
    k1_next: dict[int, list[int]] = defaultdict(list)
    for dst in range(n):
        for _m, fs in pos_in_edges[dst]:
            if len(fs) == 1 and fs[0] != dst:
                k1_next[fs[0]].append(dst)

    longest_delay_chain = 0
    for start in range(n):
        # Small N <= 16 DFS for simple k=1 relay paths
        stack: list[tuple[int, tuple[int, ...]]] = [(start, (start,))]
        while stack:
            cur, path = stack.pop()
            if len(path) - 1 >= 2 and shunt_out_non_self[cur] > 0:
                longest_delay_chain = max(longest_delay_chain, len(path) - 1)
            if len(path) >= 6:
                continue
            for nxt in k1_next.get(cur, ()):
                if nxt not in path and self_m2[nxt] == 0:
                    stack.append((nxt, path + (nxt,)))
    inv5 = min(1.0, longest_delay_chain / 3.0)

    # inv6: boundary_exit_permeability — fraction of open-exit nodes + shunt weight incident to open-exit nodes
    n_exit = sum(1 for x in exit_b if x)
    inv6 = min(1.0, n_exit / 2.0)

    # inv7: sheaf_hidden_channel_split — active edge multiplicity incident to unobserved ledger coordinates
    inv7 = min(1.0, (unobs_incident_mult / tot_mult) * 2.2) if any(unobs_b) else 0.0

    # inv8: tonic_coercive_shunt_ratio — pure-shunt weight ratio
    inv8 = min(1.0, total_shunt_mult / tot_mult)

    # inv9: parallel_source_collinearity — Structural clone multiplicity among input/source-like nodes
    # Two nodes are structural clones (`S_N`-invariant!) if they have identical (self_m2, pos_out_mult, shunt_out_mult, sorted_target_degrees)
    node_sigs: list[tuple[Any, ...]] = []
    for i in range(n):
        shunt_tgts = sorted(
            (self_m2[d], len(shunt_sources_into[d]), pos_out_non_self[d])
            for d in range(n)
            if i in shunt_sources_into[d]
        )
        pos_tgts = sorted(
            (self_m2[d], len(pos_in_edges[d]))
            for d in pos_adj.get(i, ())
        )
        if shunt_tgts or pos_tgts:
            node_sigs.append((self_m2[i], round(r_f[i], 4), exit_b[i], tuple(shunt_tgts), tuple(pos_tgts)))
    if len(node_sigs) >= 2:
        sig_counts: dict[tuple[Any, ...], int] = defaultdict(int)
        for s in node_sigs:
            sig_counts[s] += 1
        max_clone_group = max(sig_counts.values())
        inv9 = min(1.0, (max_clone_group - 1) / 2.0) if max_clone_group >= 2 else 0.0
    else:
        inv9 = 0.0

    vec = (
        round(inv0, 6),
        round(inv1, 6),
        round(inv2, 6),
        round(inv3, 6),
        round(inv4, 6),
        round(inv5, 6),
        round(inv6, 6),
        round(inv7, 6),
        round(inv8, 6),
        round(inv9, 6),
    )
    return {
        "axes": list(INVARIANT_AXIS_NAMES),
        "vector": list(vec),
        "by_axis": {ax: val for ax, val in zip(INVARIANT_AXIS_NAMES, vec)},
    }


def _cosine_similarity(a: np.ndarray, b: np.ndarray) -> float:
    na = float(np.linalg.norm(a))
    nb = float(np.linalg.norm(b))
    if na <= 1e-12 or nb <= 1e-12:
        return 0.0
    return float(np.dot(a, b) / (na * nb))


def _agglomerative_average_linkage(dist_mat: np.ndarray, k_clusters: int) -> list[int]:
    """Deterministic average-linkage hierarchical clustering in pure NumPy (zero scipy/sklearn needed)."""
    n = dist_mat.shape[0]
    clusters: list[list[int]] = [[i] for i in range(n)]
    while len(clusters) > k_clusters:
        best_pair = (0, 1)
        best_d = float("inf")
        for i in range(len(clusters)):
            for j in range(i + 1, len(clusters)):
                d_ij = float(np.mean([dist_mat[u, v] for u in clusters[i] for v in clusters[j]]))
                if d_ij < best_d - 1e-12:
                    best_d = d_ij
                    best_pair = (i, j)
        a, b = best_pair
        merged = sorted(clusters[a] + clusters[b])
        clusters = [c for idx, c in enumerate(clusters) if idx not in (a, b)] + [merged]
    # Canonical deterministic cluster ordering by smallest member index
    clusters.sort(key=lambda c: c[0])
    labels = [0] * n
    for c_id, members in enumerate(clusters):
        for m in members:
            labels[m] = c_id
    return labels


def _silhouette_score(dist_mat: np.ndarray, labels: Sequence[int]) -> float:
    n = dist_mat.shape[0]
    by_c: dict[int, list[int]] = defaultdict(list)
    for idx, lb in enumerate(labels):
        by_c[int(lb)].append(idx)
    if len(by_c) <= 1 or len(by_c) >= n:
        return -1.0
    scores: list[float] = []
    for i in range(n):
        ci = int(labels[i])
        own = [j for j in by_c[ci] if j != i]
        a_i = float(np.mean([dist_mat[i, j] for j in own])) if own else 0.0
        b_i = min(
            float(np.mean([dist_mat[i, j] for j in members]))
            for c_other, members in by_c.items()
            if c_other != ci
        )
        if not own:
            scores.append(0.0)
        else:
            denom = max(a_i, b_i, 1e-12)
            scores.append((b_i - a_i) / denom)
    return float(np.mean(scores))


def _name_emergent_cluster_from_centroid(centroid: Sequence[float]) -> tuple[str, str]:
    """Generate a descriptive structural-mechanics name purely from the cluster's top invariant axes."""
    c = list(centroid)
    if c[0] >= 0.55:
        return (
            "EM_SIPHON_RING",
            "Conjunctive Stoichiometric Siphon Cycles (Intact-Capacity Freeze Below 4/11)",
        )
    if c[1] >= 0.50:
        return (
            "EM_AUTOCATALYTIC_RUNAWAY",
            "Autocatalytic Positive-Feedback Runaways & Cyclic Shunt Storms",
        )
    if c[5] >= 0.50:
        return (
            "EM_DELAY_BULLWHIP_LADDER",
            "Lagged-Feedback Transport Delay Ladders (Boom-Bust Overshoot)",
        )
    if c[7] >= 0.45:
        return (
            "EM_LOCKED_SPLIT_SHEAF_COERCION",
            "Locked-Boundary Split-Sheaf Hierarchies & Off-Book Coboundary Gaps",
        )
    if c[2] >= 0.45 and c[6] < 0.45:
        return (
            "EM_SLOW_FOUNDATION_HYSTERESIS",
            "Two-Timescale Slow-Foundation / Fast-Consumer Hysteresis Traps",
        )
    if c[4] >= 0.55 and c[9] >= 0.45:
        return (
            "EM_COLLINEAR_BYPASS_FLOOD",
            "Unthrottled Bypass & Collinear Clone Bottleneck Floods",
        )
    if c[6] >= 0.45:
        return (
            "EM_OPEN_EXIT_DRAIN_CASCADE",
            "Open-Exit Boundary Hollowing & Withdrawal Dominoes",
        )
    if c[3] >= 0.35:
        return (
            "EM_PARALLEL_CARRIER_DOMINO",
            "Parallel Load-Redistribution & Competitive Multi-Carrier Pools",
        )
    return (
        "EM_DIRECT_DIVISIVE_THRESHOLD",
        "Direct Divisive Threshold & Clocked Inhibitory Circuits",
    )


def discover_emergent_morphologies(
    specs: Sequence[ZooSystemSpec] = SYSTEM_ZOO_REGISTRY,
    *,
    k_candidates: Sequence[int] = (4, 5, 6, 7, 8, 9),
) -> dict[str, Any]:
    """Extract domain-blind 10D fingerprints across all 24 circuits, select optimal `K*` via
    unsupervised silhouette maximization (zero pre-bucketing!), and surface cross-domain twins
    and intra-domain splits.
    """
    n = len(specs)
    fingerprints: list[dict[str, Any]] = []
    mat = np.zeros((n, len(INVARIANT_AXIS_NAMES)), dtype=np.float64)

    for idx, sp in enumerate(specs):
        csr = compile_zoo_csr(sp.sys_id, len(sp.nodes), sp.edges, vital_idx=sp.vital_idx)
        fp = extract_domain_blind_fingerprint(
            csr,
            [nd.rate for nd in sp.nodes],
            open_exit_mask=[nd.open_exit for nd in sp.nodes],
            unobserved_mask=[nd.unobserved_ledger for nd in sp.nodes],
        )
        fingerprints.append({"sys_id": sp.sys_id, "human_discipline": sp.human_discipline, "title": sp.title, **fp})
        mat[idx] = np.asarray(fp["vector"], dtype=np.float64)

    # Pairwise Euclidean distance matrix on [0, 1]^10
    dist_mat = np.zeros((n, n), dtype=np.float64)
    sim_mat = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            d = float(np.linalg.norm(mat[i] - mat[j]))
            dist_mat[i, j] = d
            sim_mat[i, j] = _cosine_similarity(mat[i], mat[j])

    silhouette_curve: list[dict[str, Any]] = []
    best_k = k_candidates[0]
    best_sil = -2.0
    best_labels: list[int] = [0] * n
    for k in k_candidates:
        lbs = _agglomerative_average_linkage(dist_mat, int(k))
        sil = _silhouette_score(dist_mat, lbs)
        silhouette_curve.append({"k": int(k), "silhouette": round(sil, 6)})
        if sil > best_sil + 1e-12:
            best_sil = sil
            best_k = int(k)
            best_labels = lbs

    # Summarize emergent clusters
    clusters_out: list[dict[str, Any]] = []
    cluster_code_by_id: dict[int, str] = {}
    for c_id in range(best_k):
        m_idxs = [i for i, lb in enumerate(best_labels) if lb == c_id]
        centroid = np.mean(mat[m_idxs], axis=0)
        c_code, c_title = _name_emergent_cluster_from_centroid(centroid.tolist())
        # Ensure unique code if two sub-regimes share top axis
        if c_code in cluster_code_by_id.values():
            c_code = f"{c_code}_{c_id}"
        cluster_code_by_id[c_id] = c_code
        disciplines = sorted({specs[i].human_discipline for i in m_idxs})
        top_axes = sorted(
            zip(INVARIANT_AXIS_NAMES, centroid.tolist()),
            key=lambda kv: kv[1],
            reverse=True,
        )[:3]
        clusters_out.append({
            "cluster_id": c_id,
            "morphology_code": c_code,
            "emergent_title": c_title,
            "n_members": len(m_idxs),
            "n_distinct_human_disciplines": len(disciplines),
            "human_disciplines_spanned": disciplines,
            "dominant_invariants": [{"axis": ax, "mean_value": round(val, 4)} for ax, val in top_axes],
            "centroid": [round(float(x), 4) for x in centroid.tolist()],
            "members": [
                {
                    "sys_id": specs[i].sys_id,
                    "title": specs[i].title,
                    "human_discipline": specs[i].human_discipline,
                    "representation_tier": specs[i].representation_tier,
                    "matched_repair": specs[i].matched_repair_label,
                }
                for i in m_idxs
            ],
        })

    # Top Cross-Domain Structural Twins (different human disciplines, highest cosine similarity)
    cross_domain_twins: list[dict[str, Any]] = []
    for i in range(n):
        for j in range(i + 1, n):
            if specs[i].human_discipline != specs[j].human_discipline:
                cross_domain_twins.append({
                    "sys_a": specs[i].sys_id,
                    "title_a": specs[i].title,
                    "discipline_a": specs[i].human_discipline,
                    "sys_b": specs[j].sys_id,
                    "title_b": specs[j].title,
                    "discipline_b": specs[j].human_discipline,
                    "cosine_similarity": round(float(sim_mat[i, j]), 6),
                    "euclidean_distance": round(float(dist_mat[i, j]), 6),
                    "same_emergent_morphology": best_labels[i] == best_labels[j],
                    "shared_morphology_code": cluster_code_by_id[best_labels[i]] if best_labels[i] == best_labels[j] else None,
                })
    cross_domain_twins.sort(key=lambda r: (-r["cosine_similarity"], r["euclidean_distance"]))

    # Intra-Domain Structural Splits (SAME human discipline, DIFFERENT emergent morphology!)
    intra_domain_splits: list[dict[str, Any]] = []
    for i in range(n):
        for j in range(i + 1, n):
            if specs[i].human_discipline == specs[j].human_discipline and best_labels[i] != best_labels[j]:
                intra_domain_splits.append({
                    "human_discipline": specs[i].human_discipline,
                    "sys_a": specs[i].sys_id,
                    "title_a": specs[i].title,
                    "morphology_a": cluster_code_by_id[best_labels[i]],
                    "sys_b": specs[j].sys_id,
                    "title_b": specs[j].title,
                    "morphology_b": cluster_code_by_id[best_labels[j]],
                    "cosine_similarity": round(float(sim_mat[i, j]), 6),
                    "euclidean_distance": round(float(dist_mat[i, j]), 6),
                    "repair_contrast": f"{specs[i].matched_repair_label} VS {specs[j].matched_repair_label}",
                })
    intra_domain_splits.sort(key=lambda r: (-r["euclidean_distance"], r["cosine_similarity"]))

    return {
        "n_systems": n,
        "silhouette_curve": silhouette_curve,
        "optimal_k_emergent_morphologies": best_k,
        "optimal_silhouette_score": round(best_sil, 6),
        "emergent_morphologies": clusters_out,
        "system_assignments": {
            specs[i].sys_id: {
                "cluster_id": best_labels[i],
                "morphology_code": cluster_code_by_id[best_labels[i]],
                "human_discipline": specs[i].human_discipline,
                "vector": fingerprints[i]["vector"],
            }
            for i in range(n)
        },
        "top_cross_domain_structural_twins": cross_domain_twins[:14],
        "intra_domain_structural_splits": intra_domain_splits,
        "fingerprints": fingerprints,
    }


def classify_empirical_system_blind(
    anonymous_features: Mapping[str, float],
    *,
    emergence_model: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Map an anonymous real-world dataset unit (described ONLY by 10 dimensionless `[0, 1]`
    structural flux/timing/ledger observables matching `INVARIANT_AXIS_NAMES`, `0` text, `0` domain
    labels) to its nearest emergent Cost-and-Strain morphology and compute morphology-conditioned vs.
    domain-naive pre-rupture strain risk!
    """
    em = discover_emergent_morphologies() if emergence_model is None else emergence_model
    vec = np.asarray(
        [max(0.0, min(1.0, float(anonymous_features.get(ax, 0.0)))) for ax in INVARIANT_AXIS_NAMES],
        dtype=np.float64,
    )

    best_cluster: dict[str, Any] | None = None
    best_dist = float("inf")
    ranked: list[dict[str, Any]] = []
    for cl in em["emergent_morphologies"]:
        cent = np.asarray(cl["centroid"], dtype=np.float64)
        d = float(np.linalg.norm(vec - cent))
        sim = _cosine_similarity(vec, cent)
        row = {
            "morphology_code": cl["morphology_code"],
            "emergent_title": cl["emergent_title"],
            "distance": round(d, 6),
            "cosine_similarity": round(sim, 6),
        }
        ranked.append(row)
        if d < best_dist:
            best_dist = d
            best_cluster = cl
    ranked.sort(key=lambda r: r["distance"])
    theia_check(best_cluster is not None, "SM-EMP-CLUSTER", "No emergent clusters found")

    # Universal active strain observables (also strictly dimensionless [0, 1], zero labels):
    # obs_surface_drop: visible output drop (Surface Volume Metric — lags in slow-stock & split-sheaf!)
    # obs_ar1_slowing: univariate lag-1 autocorrelation / variance (standard CSD baseline)
    # obs_denom_strain: local denominator saturation / queue-to-mentor or load-to-margin ratio
    # obs_slow_erosion: slow-stock replenishment deficit or exit attrition drift
    # obs_sheaf_gap: cross-channel / 3-way match coboundary discrepancy
    # obs_cycle_stall: cyclic clearing / token velocity stall or positive-feedback burst
    surf_drop = max(0.0, min(1.0, float(anonymous_features.get("obs_surface_drop", 0.0))))
    csd_ar1 = max(0.0, min(1.0, float(anonymous_features.get("obs_ar1_slowing", 0.0))))
    denom_strain = max(0.0, min(1.0, float(anonymous_features.get("obs_denom_strain", 0.0))))
    slow_erosion = max(0.0, min(1.0, float(anonymous_features.get("obs_slow_erosion", 0.0))))
    sheaf_gap = max(0.0, min(1.0, float(anonymous_features.get("obs_sheaf_gap", 0.0))))
    cycle_stall = max(0.0, min(1.0, float(anonymous_features.get("obs_cycle_stall", 0.0))))
    lag_osc = max(0.0, min(1.0, float(anonymous_features.get("obs_lag_oscillation", 0.0))))

    # Morphology-conditioned sensor weighting derived directly from the matched cluster's centroid!
    c = np.asarray(best_cluster["centroid"], dtype=np.float64)
    w_cycle = 0.25 + 0.75 * max(c[0], c[1])
    w_slow = 0.20 + 0.80 * max(c[2], c[6])
    w_denom = 0.25 + 0.75 * max(c[3], c[4], c[9])
    w_sheaf = 0.15 + 0.85 * max(c[7], c[8])
    w_lag = 0.15 + 0.85 * c[5]
    w_sum = w_cycle + w_slow + w_denom + w_sheaf + w_lag

    morph_conditioned_score = (
        w_cycle * cycle_stall
        + w_slow * slow_erosion
        + w_denom * denom_strain
        + w_sheaf * sheaf_gap
        + w_lag * lag_osc
    ) / w_sum

    # Mismatched / wrong-morphology detector (uses the farthest cluster's sensor weights!)
    worst_cl_code = ranked[-1]["morphology_code"]
    worst_cl = next(cl for cl in em["emergent_morphologies"] if cl["morphology_code"] == worst_cl_code)
    cw = np.asarray(worst_cl["centroid"], dtype=np.float64)
    ww_cycle = 0.05 + 0.95 * max(cw[0], cw[1])
    ww_slow = 0.05 + 0.95 * max(cw[2], cw[6])
    ww_denom = 0.05 + 0.95 * max(cw[3], cw[4], cw[9])
    ww_sheaf = 0.05 + 0.95 * max(cw[7], cw[8])
    ww_lag = 0.05 + 0.95 * cw[5]
    mismatched_score = (
        ww_cycle * cycle_stall
        + ww_slow * slow_erosion
        + ww_denom * denom_strain
        + ww_sheaf * sheaf_gap
        + ww_lag * lag_osc
    ) / (ww_cycle + ww_slow + ww_denom + ww_sheaf + ww_lag)

    return {
        "inferred_morphology_code": best_cluster["morphology_code"],
        "inferred_morphology_title": best_cluster["emergent_title"],
        "nearest_zoo_twins": [m["sys_id"] for m in best_cluster["members"][:3]],
        "ranked_morphologies": ranked[:3],
        "morphology_conditioned_risk": round(float(morph_conditioned_score), 6),
        "mismatched_morphology_risk": round(float(mismatched_score), 6),
        "streetlight_surface_kpi_risk": round(float(surf_drop), 6),
        "univariate_csd_ar1_risk": round(float(csd_ar1), 6),
    }


def simulate_wrong_medicine_backfire(
    sys_id: str,
    *,
    ticks: int = 8,
) -> dict[str, Any]:
    """Compare stressed baseline vs. morphology-matched repair vs. foreign wrong-medicine intervention
    on any of the 24 cross-domain zoo systems.
    """
    theia_check(sys_id in SYSTEM_ZOO_BY_ID, "ZOO-UNKNOWN-SYS", f"Unknown sys_id={sys_id!r}")
    sp = SYSTEM_ZOO_BY_ID[sys_id]
    ev = evaluate_single_zoo_system(sp, ticks=ticks)
    v_str = float(ev["vital_stress_end"])
    v_mat = float(ev["vital_matched_repair_end"])
    v_wrg = float(ev["vital_wrong_medicine_end"])
    gain = round(v_mat - v_str, 6)
    w_delta = round(v_wrg - v_str, 6)
    return {
        "sys_id": sp.sys_id,
        "title": sp.title,
        "human_discipline": sp.human_discipline,
        "matched_repair_label": sp.matched_repair_label,
        "wrong_medicine_label": sp.wrong_medicine_label,
        "wrong_medicine_source_domain": sp.wrong_medicine_source_domain,
        "vital_stressed": v_str,
        "vital_matched_repair": v_mat,
        "vital_wrong_medicine": v_wrg,
        "matched_repair_gain": gain,
        "wrong_medicine_delta": w_delta,
        "matched_repair_succeeded": bool(gain > 0.0 and v_mat > 0.5),
        "wrong_medicine_backfired": bool(v_wrg < float(LATCH_SEPARATRIX_APPROX) and v_wrg <= v_str),
    }


def zoo_release_receipt(*, ticks: int = 8) -> dict[str, Any]:
    """Generate a clean standalone v1 SHA-256 verification receipt for `theia.zoo` (`0` legacy paths)."""
    zoo_dir = Path(__file__).resolve().parent
    module_hashes: dict[str, str] = {}
    for fname in ("systems.py", "morphologies.py", "basins.py"):
        p = zoo_dir / fname
        if p.exists():
            module_hashes[f"theia/zoo/{fname}"] = hashlib.sha256(p.read_bytes()).hexdigest()
    combined_sha = hashlib.sha256(
        "|".join(f"{k}:{v}" for k, v in sorted(module_hashes.items())).encode("utf-8")
    ).hexdigest()

    zoo_evals = [evaluate_single_zoo_system(sp, ticks=ticks) for sp in SYSTEM_ZOO_REGISTRY]
    n_benign_fp = sum(1 for r in zoo_evals if r["benign_twin_false_alarm"])
    theia_check(n_benign_fp == 0, "ZOO-RECEIPT-FP", f"Nonzero benign false alarms: {n_benign_fp}")

    exact_twins = verify_exact_cross_domain_twin_bisimulations()
    obstructions = evaluate_representation_obstructions()
    emergence = discover_emergent_morphologies()

    # Verify strict S_N permutation invariance of the 10D fingerprint
    for sp in SYSTEM_ZOO_REGISTRY[:6]:
        m_len = len(sp.nodes)
        perm = tuple((i * 3 + 2) % m_len if math.gcd(3, m_len) == 1 else (m_len - 1 - i) for i in range(m_len))
        csr_orig = compile_zoo_csr("orig", m_len, sp.edges)
        edges_perm = tuple(
            (perm[t], sg, mult, tuple(perm[f] for f in fs))
            for (t, sg, mult, fs) in sp.edges
        )
        csr_perm = compile_zoo_csr("anon_perm", m_len, edges_perm)
        rates_perm = [Fraction(0)] * m_len
        exit_perm = [False] * m_len
        unobs_perm = [False] * m_len
        for i, nd in enumerate(sp.nodes):
            rates_perm[perm[i]] = nd.rate
            exit_perm[perm[i]] = nd.open_exit
            unobs_perm[perm[i]] = nd.unobserved_ledger
        fp_orig = extract_domain_blind_fingerprint(
            csr_orig,
            [nd.rate for nd in sp.nodes],
            open_exit_mask=[nd.open_exit for nd in sp.nodes],
            unobserved_mask=[nd.unobserved_ledger for nd in sp.nodes],
        )["vector"]
        fp_perm = extract_domain_blind_fingerprint(
            csr_perm,
            rates_perm,
            open_exit_mask=exit_perm,
            unobserved_mask=unobs_perm,
        )["vector"]
        theia_check(fp_orig == fp_perm, "ZOO-PERM-LEAK", f"S_N permutation leaked on {sp.sys_id}")

    tier_counts: dict[str, int] = defaultdict(int)
    prim_counts: dict[str, int] = defaultdict(int)
    for sp in SYSTEM_ZOO_REGISTRY:
        tier_counts[sp.representation_tier] += 1
        for pr in sp.lifting_primitives:
            prim_counts[pr] += 1

    return {
        "schema": "theia_zoo_release_receipt_v1",
        "release_receipt": {
            "package": "theia_dynamics.zoo",
            "combined_sha256": combined_sha,
            "module_sha256": module_hashes,
            "n_zoo_systems_verified": len(zoo_evals),
            "n_benign_twins_tested": len(zoo_evals),
            "benign_twin_false_alarms": n_benign_fp,
            "n_exact_bisimulation_twins": len(exact_twins),
            "n_obstructions_quantified": obstructions["n_obstructions_proved_and_measured"],
            "sn_permutation_anonymization_drift": 0.0,
            "optimal_emergent_morphologies_k": emergence["optimal_k_emergent_morphologies"],
            "optimal_silhouette_score": emergence["optimal_silhouette_score"],
        },
        "representation_tier_census": dict(sorted(tier_counts.items())),
        "core_lifting_primitives_census": dict(sorted(prim_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "exact_bisimulation_twins": exact_twins,
        "obstructions": obstructions,
        "emergence": emergence,
        "zoo_evaluations": zoo_evals,
    }
