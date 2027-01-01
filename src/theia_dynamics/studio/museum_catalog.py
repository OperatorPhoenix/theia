"""theia_dynamics.studio.museum_catalog -- Constructive-First 4-Movement Science Museum Catalog.

Pure Python stdlib. Single authoritative source of truth driving:
  - `/start` (Constructive-First 4-Movement Interactive Gallery in Warm-Tungsten Studio),
  - `GET /api/museum`,
  - `tests/test_museum_physics_and_movements.py` (including Node.js execution of `start_here.js`).

Every exhibit circuit is `OL2` `Nodup`-legal (distinct factor tuples per target row, `1 <= k <= 3`,
`1 <= mult <= 8`), runs the exact canonical soft-shrinkage law (`g = 11/32, g_L = 1/2, tau = 2^-20`),
exhibits verified multi-step trajectory behavior across both free evolution and intervention, and
anchors directly to compiled primary `Arche.*` / `Theia.*` Lean 4 theorems.
"""
from __future__ import annotations

import math
from typing import Any


def _ring11_nodes() -> list[dict[str, Any]]:
    nodes: list[dict[str, Any]] = []
    cx, cy, rad = 430.0, 195.0, 142.0
    for i in range(11):
        ang = -math.pi / 2.0 + 2.0 * math.pi * i / 11.0
        nodes.append(
            {
                "label": f"S{i}",
                "x": round(cx + rad * math.cos(ang), 1),
                "y": round(cy + rad * math.sin(ang), 1),
                "z": 0.45,
                "u": 0.0,
                "rate": 0.60,
            }
        )
    return nodes


def _ring11_edges() -> list[dict[str, Any]]:
    edges: list[dict[str, Any]] = []
    for i in range(11):
        prev_i = (i - 1) % 11
        next_i = (i + 1) % 11
        edges.append({"target": i, "sign": 1, "mult": 8, "factors": [i, i]})
        edges.append({"target": i, "sign": 0, "mult": 5, "factors": [prev_i]})
        edges.append({"target": i, "sign": 0, "mult": 5, "factors": [next_i]})
    return edges


def _quorum_tree_L2_nodes() -> list[dict[str, Any]]:
    """Exact CTS_12 depth L = 2 (K = 9 leaves -> 3 cubic gates -> 3 unary restorers -> 1 cubic root, T = 3)."""
    nodes: list[dict[str, Any]] = []
    for i in range(9):
        nodes.append(
            {
                "label": f"V{i + 1}",
                "x": 125,
                "y": round(32.0 + i * 40.5, 1),
                "z": 0.80,
                "u": 0.0,
                "rate": 1.0,
                "pinned": True,
            }
        )
    for g in range(3):
        nodes.append(
            {
                "label": f"And{g + 1}",
                "x": 335,
                "y": round(75.0 + g * 120.0, 1),
                "z": 0.0,
                "u": 0.0,
                "rate": 1.0,
            }
        )
    for r in range(3):
        nodes.append(
            {
                "label": f"Amp{r + 1}",
                "x": 535,
                "y": round(75.0 + r * 120.0, 1),
                "z": 0.0,
                "u": 0.0,
                "rate": 1.0,
            }
        )
    nodes.append(
        {
            "label": "Quorum Out",
            "x": 735,
            "y": 195.0,
            "z": 0.0,
            "u": 0.0,
            "rate": 1.0,
        }
    )
    return nodes


def _quorum_tree_L2_edges() -> list[dict[str, Any]]:
    edges: list[dict[str, Any]] = []
    for g in range(3):
        edges.append({"target": 9 + g, "sign": 1, "mult": 8, "factors": [3 * g, 3 * g + 1, 3 * g + 2]})
    for r in range(3):
        edges.append({"target": 12 + r, "sign": 1, "mult": 8, "factors": [9 + r]})
    edges.append({"target": 15, "sign": 1, "mult": 8, "factors": [12, 13, 14]})
    return edges


def _cubic_2copy_vs_single_edges() -> list[dict[str, Any]]:
    """CTS_10b native OL2-legal 2-copy cubic expansion 2*(z0 + z1)^3 on (0, 1) vs single m=8 cubic on (2)."""
    edges: list[dict[str, Any]] = []
    terms = [
        (2, [0, 0, 0]),
        (6, [0, 0, 1]),
        (6, [0, 1, 1]),
        (2, [1, 1, 1]),
    ]
    for tgt in (0, 1):
        for mult, fac in terms:
            edges.append({"target": tgt, "sign": 1, "mult": mult, "factors": list(fac)})
    edges.append({"target": 2, "sign": 1, "mult": 8, "factors": [2, 2, 2]})
    return edges


MUSEUM_MOVEMENTS: list[dict[str, Any]] = [
    {
        "id": "movement_1",
        "numeral": "I",
        "title": "One rule builds structure",
        "subtitle": "From a single bounded divisive balance law, wires, latches, spatial polarity, and minimal inference emerge without extra code.",
        "exhibits": [
            {
                "id": "m1_wires_and_memory_latches",
                "code": "I.1",
                "title": "Wires & Memory Latches",
                "headline": "One self-squared wire turns fleeting activity into self-sustaining memory.",
                "plain_english": (
                    "Compare a Plain Wire against a Memory Latch fed by the exact same Input Pulse. Sub-threshold ripples "
                    "(0.20) wash cleanly to 0 in darkness. Pulse input briefly, then cut the drive: the Plain Wire cools "
                    "straight back to 0.00, while the +8^2 self-loop locks ON at ~0.76 in total darkness."
                ),
                "mathematical_scope": (
                    "Positive-cone m = 8 quadratic latch; canonical ignition and tipping rim 6/11 hold at the tau = 0 limit "
                    "and shift smoothly downward for tau > 0 via Delta(tau) = 1 + 8*tau."
                ),
                "theorem_anchors": [
                    "Arche.Core.ol1Step_abs_lt_one",
                    "Arche.Seeds.MasterSeedLaws.msl2_quadratic_saddle_node_rim_holding_vs_collapse",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Pulse Input (0.9) x4 then Dark",
                "action_kind": "pulse_then_dark",
                "nodes": [
                    {"label": "Input Pulse", "x": 190, "y": 195, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Plain Wire", "x": 620, "y": 105, "z": 0.20, "u": 0.0, "rate": 1.0},
                    {"label": "Memory Latch", "x": 620, "y": 285, "z": 0.20, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 4, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 4, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 8, "factors": [2, 2]},
                ],
            },
            {
                "id": "m1_11site_symmetry_differentiation",
                "code": "I.2",
                "title": "11-Site Symmetry & Spontaneous Differentiation",
                "headline": "Eleven identical zero-drive sites hold exact symmetry until one seed crystallizes spatial order.",
                "plain_english": (
                    "Place eleven identical components in a ring with self-loops and nearest-neighbor mutual brakes (zero "
                    "external drive anywhere). Started uniformly, exact Z_11 equivariance keeps all eleven identical. "
                    "Nudge Site S0 once, and lateral inhibition differentiates a self-sustaining spatial crystal."
                ),
                "mathematical_scope": (
                    "Exact OL3 Z_11 automorphism equivariance preserves the uniform diagonal, while broken symmetry "
                    "differentiates alternating locked peaks (~0.76) and shunted valleys (0.00) inside (-1, 1)."
                ),
                "theorem_anchors": [
                    "Arche.Core.ol3_graphAutomorphism_stepEquivariance",
                    "Arche.Foundations.SimplicialTopology.balancedParity_fullOrder_exact_nonzero",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Seed Site S0 & Differentiate",
                "action_kind": "nudge_ring",
                "nodes": _ring11_nodes(),
                "edges": _ring11_edges(),
            },
            {
                "id": "m1_6var_relational_inference",
                "code": "I.3",
                "title": "6-Variable Relational Inference",
                "headline": "Transitive deduction (A->B and B->C implies A->C) runs inside six nodes.",
                "plain_english": (
                    "Wire six nodes with two-input multiplicative AND-gates. When Fact A->B and Fact B->C are both active, "
                    "their product lights the inferred bridge A->C and answers Query A with Conclusion C—and zeroing either "
                    "premise cuts Conclusion C to exact 0.00 with zero leakage."
                ),
                "mathematical_scope": (
                    "Finite positive-cone conjunctive hypergraph; MSL_1 zero-factor firewall guarantees exact 0/1 rational "
                    "flux whenever any required premise is zero."
                ),
                "theorem_anchors": [
                    "Arche.Seeds.MasterSeedLaws.msl1_zero_factor_step_firewall",
                    "Arche.Seeds.MasterSeedLaws.msl1_powered_coincidence_ignition_companion",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Zero Fact B->C (Verify 0 Leak)",
                "action_kind": "zero_premise",
                "nodes": [
                    {"label": "Fact A->B", "x": 180, "y": 115, "z": 0.85, "u": 1.2, "rate": 1.0},
                    {"label": "Fact B->C", "x": 180, "y": 295, "z": 0.85, "u": 1.2, "rate": 1.0},
                    {"label": "Inferred A->C", "x": 420, "y": 205, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Query A", "x": 420, "y": 85, "z": 0.85, "u": 1.2, "rate": 1.0},
                    {"label": "Bridge B", "x": 420, "y": 325, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Conclusion C", "x": 680, "y": 205, "z": 0.0, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 2, "sign": 1, "mult": 8, "factors": [0, 1]},
                    {"target": 4, "sign": 1, "mult": 6, "factors": [3, 0]},
                    {"target": 5, "sign": 1, "mult": 8, "factors": [4, 1]},
                    {"target": 5, "sign": 1, "mult": 4, "factors": [3, 2]},
                ],
            },
            {
                "id": "m1_universal_balance_rule",
                "code": "I.4",
                "title": "The Saturating Balance Law (Push, Brake & Soft Deadzone)",
                "headline": "Every coordinate balances forward push against leak plus total incoming strain.",
                "plain_english": (
                    "Green arrows (+1) push upward while also entering the denominator so levels never explode past 1. "
                    "Orange brakes (0) enter only the denominator—damping smoothly toward 0 without ever pulling negative. "
                    "Soft shrinkage shrink_tau(y) trims tiny floor noise continuously at +-tau."
                ),
                "mathematical_scope": (
                    "Exact canonical constants g = 11/32, g_L = 1/2, tau = 2^-20; bounded strictly inside (-1, 1) for all "
                    "finite drives and hyperedge multiplicities."
                ),
                "theorem_anchors": [
                    "Arche.Core.ol1Step_abs_lt_one",
                    "Arche.Calculus.CausalEmergenceAndReadout.theia_shrinkTau_deadzone_absorbsMicroNoise",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Apply Orange Brake Surge x3",
                "action_kind": "brake_surge",
                "nodes": [
                    {"label": "Green Push (+1)", "x": 200, "y": 140, "z": 0.85, "u": 1.5, "rate": 1.0},
                    {"label": "Orange Brake (0)", "x": 200, "y": 290, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Balanced Output", "x": 630, "y": 215, "z": 0.68, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 2, "sign": 1, "mult": 6, "factors": [0]},
                    {"target": 2, "sign": 0, "mult": 7, "factors": [1]},
                ],
            },
        ],
    },
    {
        "id": "movement_2",
        "numeral": "II",
        "title": "Structure becomes computation",
        "subtitle": "Oscillations, broken-symmetry scheduling, quorum trees, self-repair, and cubic memory emerge from network topology.",
        "exhibits": [
            {
                "id": "m2_travelling_waves_3phase",
                "code": "II.1",
                "title": "Travelling Waves & 3-Phase Oscillations (CTS_02)",
                "headline": "A quiet rest state coexists bistably with a sustained 3-phase travelling wave.",
                "plain_english": (
                    "A single all-positive node cannot blink on its own. Connect three unit-rate nodes in a directed "
                    "quadratic excitable ring (A -> B -> C -> A), and two worlds coexist: sub-threshold ripples extinguish "
                    "to exact 0, while an ignited pulse circulates forever at ~0.76 without converging to a flat mean."
                ),
                "mathematical_scope": (
                    "Exact CTS_02 excitableRingGraph(3, 8) at r = 1: sub-separatrix noise (< 0.23) hits exact (0, 0, 0) in "
                    "finite steps, whereas a super-threshold single-phase pulse sustains a permanent period-3 wave."
                ),
                "theorem_anchors": [
                    "Arche.Phase.CTS01_05_PhaseAndQuorum.cts02_positive_tau_excitable_ring_bistability",
                    "Theia.Steering.Part16.r65_directed_positive_cone_phase_ratchet_forward_chiral_current",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Launch Clean Single-Phase Wave",
                "action_kind": "ignite_wave",
                "nodes": [
                    {"label": "Phase A", "x": 430, "y": 85, "z": 0.85, "u": 0.0, "rate": 1.0},
                    {"label": "Phase B", "x": 630, "y": 295, "z": 0.08, "u": 0.0, "rate": 1.0},
                    {"label": "Phase C", "x": 230, "y": 295, "z": 0.08, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 8, "factors": [0, 0]},
                    {"target": 2, "sign": 1, "mult": 8, "factors": [1, 1]},
                    {"target": 0, "sign": 1, "mult": 8, "factors": [2, 2]},
                ],
            },
            {
                "id": "m2_broken_symmetry_tdma",
                "code": "II.2",
                "title": "Broken-Symmetry TDMA Coordination (CTS_04a)",
                "headline": "Simultaneous symmetric contenders collide to silence; a 1-tick asymmetry locks clean TDMA turns.",
                "plain_english": (
                    "Wire two bus contenders as a CTS_04a TDMA contention ring (cross-excited quadratically, self-shunted "
                    "on collision). Started at equal levels (0.60, 0.60), exact symmetry causes mutual bus collision toward "
                    "(0, 0). Grant Slot A a 1-tick asymmetry, and clean alternating TDMA turns (~0.76 <-> 0.00) lock forever."
                ),
                "mathematical_scope": (
                    "Exact CTS_04a tdmaContentionRing(2, 8, 8) at r = 1: symmetric states contract to 0 under contention, "
                    "whereas 1-tick broken symmetry converges to collision-free alternating slot ownership."
                ),
                "theorem_anchors": [
                    "Arche.Phase.CTS01_05_PhaseAndQuorum.cts04a_tdma_symmetry_obstruction_vs_broken_symmetry_convergence",
                    "Arche.Core.ol3_graphAutomorphism_stepEquivariance",
                ],
                "workbench_preset": "mutual_strain_competition",
                "action_label": "Break Symmetry (Seed Slot A)",
                "action_kind": "break_symmetry",
                "nodes": [
                    {"label": "Slot A", "x": 280, "y": 200, "z": 0.60, "u": 0.0, "rate": 1.0},
                    {"label": "Slot B", "x": 580, "y": 200, "z": 0.60, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 0, "sign": 1, "mult": 8, "factors": [1, 1]},
                    {"target": 0, "sign": 0, "mult": 8, "factors": [0, 0]},
                    {"target": 1, "sign": 1, "mult": 8, "factors": [0, 0]},
                    {"target": 1, "sign": 0, "mult": 8, "factors": [1, 1]},
                ],
            },
            {
                "id": "m2_quorum_tree_latency",
                "code": "II.3",
                "title": "Gain-Restored T = 2L - 1 Quorum Computation (CTS_12)",
                "headline": "A 9-vote depth-2 ternary tree stays silent at ticks 1-2, fires > 3/5 at tick 3, and clears to 0 on any drop.",
                "plain_english": (
                    "With maximum arity 3, 9-of-9 consensus requires a depth L = 2 ternary tree. Un-restored cubic trees "
                    "attenuate below threshold; inserting unary gain restorers between cubic stages fires Quorum Out (> 0.60) "
                    "for the first time at exact tick T = 2L - 1 = 3—and dropping any single vote clears Quorum Out to 0.00."
                ),
                "mathematical_scope": (
                    "Exact CTS_12 grTree(3, 8, L=2) without output self-latch: pre-arrival silence at ticks 0, 1, 2; "
                    "arrival > 3/5 at tick T = 3; and exact 0.0000 output within 3 ticks when any leaf vote drops."
                ),
                "theorem_anchors": [
                    "Arche.Phase.CTS10_12_CubicQuotientLatency.cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin",
                    "Arche.Seeds.MasterSeedLaws.msl5_hypergraph_hitting_set_quorum_separation",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Drop Vote V9 (Verify 0.00 Block)",
                "action_kind": "drop_vote",
                "nodes": _quorum_tree_L2_nodes(),
                "edges": _quorum_tree_L2_edges(),
            },
            {
                "id": "m2_cut_code_self_repair_and_cubic_2copy",
                "code": "II.4",
                "title": "2-Copy Cubic Memory & Dropout Self-Repair (CTS_10a/b)",
                "headline": "Single m = 8 cubic loops collapse (8 < 108/11), whereas paired OL2-legal copies hold at ~0.88 and self-repair.",
                "plain_english": (
                    "Watch Single Cubic (m=8) collapse to 0.00 because the exact cubic persistence wall is 108/11 ~ 9.82. "
                    "Beside it, Cubic Copy A and Copy B use four distinct cross-copy cubic tuples 2*(zA + zB)^3 (max m = 6 <= 8) "
                    "to hold at ~0.88—and even if Copy B is knocked flat to 0.00, Copy A repairs it back to 0.88."
                ),
                "mathematical_scope": (
                    "CTS_10a proves single-tuple cubic persistence impossible for all m <= 8; CTS_10b proves 2-copy distinct-tuple "
                    "wiring persists within native m <= 8 (effective weight 16 > 108/11) and heals single-copy zeroing."
                ),
                "theorem_anchors": [
                    "Arche.Phase.CTS10_12_CubicQuotientLatency.cts10a_canonical_single_tuple_cubic_quorum_impossibility_vs_dyadic_and_multicopy_feasibility",
                    "Arche.Phase.CTS10_12_CubicQuotientLatency.cts10b_properly_scoped_distinct_tuple_native_m_le_8_bft_realization",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Zero Copy B & Watch Self-Repair",
                "action_kind": "knock_copy",
                "nodes": [
                    {"label": "Cubic Copy A", "x": 220, "y": 200, "z": 0.82, "u": 0.0, "rate": 1.0},
                    {"label": "Cubic Copy B", "x": 450, "y": 200, "z": 0.82, "u": 0.0, "rate": 1.0},
                    {"label": "Single Cubic m=8", "x": 690, "y": 200, "z": 0.82, "u": 0.0, "rate": 1.0},
                ],
                "edges": _cubic_2copy_vs_single_edges(),
            },
        ],
    },
    {
        "id": "movement_3",
        "numeral": "III",
        "title": "Understanding the invisible",
        "subtitle": "Non-invasive 3-channel readout, blind forest tomography, causal do(X) interventions, and cross-domain structural twins.",
        "exhibits": [
            {
                "id": "m3_three_channel_readout",
                "code": "III.1",
                "title": "3-Channel (N+, N-, D0) Non-Invasive Readout",
                "headline": "Two nodes reading 0.00 can hide totally different internal forces.",
                "plain_english": (
                    "At calm rest, Observed Cell reads 0.00 with zero internal flux. Trigger a balanced Push-Pull Lock, and "
                    "Observed Cell still reads 0.00—yet THEIA's non-invasive 3-channel readout exposes fierce Push (N+), "
                    "Pull (N-), and Shunt (D0) strain underneath with exact 0/1 force-balance residual."
                ),
                "mathematical_scope": (
                    "Exhaustive exact 3-channel decomposition S = N+ - N-, D = N+ + N- + D0 with 0/1 force-balance residual "
                    "in arbitrary-precision Fraction arithmetic."
                ),
                "theorem_anchors": [
                    "Arche.Calculus.CausalEmergenceAndReadout.theia_divisiveFanClosure_identity",
                    "Arche.Calculus.CausalEmergenceAndReadout.theia_subtractiveScar_differentialUnmasking",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Trigger Hidden Push-Pull Lock",
                "action_kind": "push_pull_lock",
                "nodes": [
                    {"label": "Push (N+)", "x": 190, "y": 100, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Pull (N-)", "x": 190, "y": 205, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Shunt (D0)", "x": 190, "y": 310, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Observed Cell", "x": 620, "y": 205, "z": 0.0, "u": 0.0, "rate": 1.0, "signed": True},
                ],
                "edges": [
                    {"target": 3, "sign": 1, "mult": 6, "factors": [0]},
                    {"target": 3, "sign": -1, "mult": 6, "factors": [1]},
                    {"target": 3, "sign": 0, "mult": 5, "factors": [2]},
                ],
            },
            {
                "id": "m3_blind_forest_tomography_k3",
                "code": "III.2",
                "title": "Blind Reconstruction & K_3 Hodge-Curl Forest Tomography",
                "headline": "Acyclic trees drain pulses cleanly; closing the K_3 triangle ignites loop circulation.",
                "plain_english": (
                    "Start with an acyclic 2-edge tree (X -> Y -> Z): any probe pulse sweeps through and drains cleanly to "
                    "0.00, allowing exact leaf-peeled blind weight recovery. Close the third wire (Z -> X) to form a K_3 "
                    "triangle, and nonzero loop circulation sustains itself indefinitely."
                ),
                "mathematical_scope": (
                    "FTM_01/03 prove exact blind weight recovery on acyclic forests; once a closed K_3 cycle forms, "
                    "loop circulation turns positive and untangling requires an explicit loop-breaking probe (THEIA-B03)."
                ),
                "theorem_anchors": [
                    "Theia.Bridges.Arche.TomographyAndImpedance.ftm01_leaf_peeled_forest_det_star_matching_and_msl1_firewall",
                    "Theia.Bridges.Arche.TomographyAndImpedance.ftm03_sylvester_determinant_tomography_and_jacobi_complementary_minor",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Close K_3 Feedback Loop (Z -> X)",
                "action_kind": "probe_k3",
                "nodes": [
                    {"label": "Probe X", "x": 430, "y": 85, "z": 0.78, "u": 0.0, "rate": 1.0},
                    {"label": "Probe Y", "x": 630, "y": 295, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Branch Z", "x": 230, "y": 295, "z": 0.0, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 8, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 8, "factors": [1]},
                ],
            },
            {
                "id": "m3_plinko_resultants_and_do_intervention",
                "code": "III.3",
                "title": "Plinko Resultants & Pearl do(X) Intervention",
                "headline": "Separate passive correlation from causal pathways via exact preimages and do(X).",
                "plain_english": (
                    "When two branches share a common upstream cause, both correlate 100% with Outcome Y even though only "
                    "Causal Branch A drives it. Pinning do(Branch A = 0) leaves Decoy Branch B lit at 0.76 while Outcome Y "
                    "drops to exact 0.00—isolating the true causal pathway."
                ),
                "mathematical_scope": (
                    "Exact closed-form one-step inverse u* holds above the deadzone |y| > tau; states inside [-tau, tau] "
                    "collapse many-to-one to 0 without lifting."
                ),
                "theorem_anchors": [
                    "Arche.Calculus.SteeringFoundations1.r0_exact_one_step_inverse_steering_pos",
                    "Theia.Steering.Part06.r26_actionability_iff_downstream_shunt_leverage",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Apply do(Branch A = 0) & Step",
                "action_kind": "do_mute_branch",
                "nodes": [
                    {"label": "Common Cause", "x": 160, "y": 205, "z": 0.85, "u": 1.6, "rate": 1.0},
                    {"label": "Causal Branch A", "x": 430, "y": 110, "z": 0.70, "u": 0.0, "rate": 1.0},
                    {"label": "Decoy Branch B", "x": 430, "y": 300, "z": 0.70, "u": 0.0, "rate": 1.0},
                    {"label": "Outcome Y", "x": 690, "y": 205, "z": 0.65, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 6, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 6, "factors": [0]},
                    {"target": 3, "sign": 1, "mult": 7, "factors": [1]},
                ],
            },
            {
                "id": "m3_cross_domain_twins_and_wrong_medicine",
                "code": "III.4",
                "title": "Cross-Domain Twins (SM_10) & Wrong-Medicine Refusal (CSL_144)",
                "headline": "Sustainable baseline reserves collapse when fast stimulus ('wrong medicine') inflates denominator strain.",
                "plain_english": (
                    "An aquifer and a volunteer team can be exact step-for-step structural twins. At moderate demand (0.26 < 6/11), "
                    "Slow Stock / Trust holds sustainably above 0.70 forever. Pushing fast demand harder ('wrong medicine') "
                    "spikes short-term output briefly while driving Slow Stock across the tipping cliff to 0.00."
                ),
                "mathematical_scope": (
                    "SM_10 proves exact all-time trajectory bisimulation across isomorphic circuits; CSL_144 proves "
                    "iatrogenic collapse when fast-stimulus wrong medicine crosses the slow-stock shunt boundary."
                ),
                "theorem_anchors": [
                    "Arche.Calculus.StructuralMorphology.sm_cross_domain_structural_twin_all_time_trajectory_bisimulation",
                    "Theia.Bridges.Arche.TomographyAndImpedance.csl144_wrong_medicine_iatrogenic_divergence_and_redundancy_hollowing_shock_unmasking",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Apply Wrong Medicine (Fast Surge)",
                "action_kind": "wrong_medicine",
                "nodes": [
                    {"label": "Demand / Pumping", "x": 190, "y": 280, "z": 0.14, "u": 0.08, "rate": 0.85},
                    {"label": "Slow Stock / Trust", "x": 430, "y": 110, "z": 0.72, "u": 0.0, "rate": 0.65},
                    {"label": "Surface Output", "x": 670, "y": 280, "z": 0.68, "u": 0.0, "rate": 0.90},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 8, "factors": [1, 1]},
                    {"target": 1, "sign": 0, "mult": 2, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 5, "factors": [1]},
                    {"target": 2, "sign": 1, "mult": 4, "factors": [0]},
                ],
            },
        ],
    },
    {
        "id": "movement_4",
        "numeral": "IV",
        "title": "Boundaries and consequences",
        "subtitle": "Sharp phase curves, finite-time vs. exponential extinction tails, hysteretic sleep revision, denominator erosion, and certified recovery.",
        "exhibits": [
            {
                "id": "m4_phase_transitions_delta_tau_and_tails",
                "code": "IV.1",
                "title": "Exact Delta(tau) = 1 + 8*tau Phase Curve & Extinction Tails (CTS_01/06)",
                "headline": "Below rim, both rates share the exact same fixed point; above rim, r = 1 hits 0 while 0 < r < 1 leaves a positive tail.",
                "plain_english": (
                    "At safe strain (0.35 < 6/11), Fast Latch (r = 1.0) and Leaky Latch (r = 0.35) converge to the exact same "
                    "positive fixed point (~0.68). Push External Strain above the Delta(tau) rim (0.85), and Fast Latch hits "
                    "exact 0 in finite ticks while Leaky Latch remains strictly positive along a (1 - r)^t geometric tail."
                ),
                "mathematical_scope": (
                    "CTS_01a/b prove rate-invariant positive fixed points and finite-time zero extinction at r = 1; CTS_06 "
                    "proves z_t >= (1 - r)^t z_0 > 0 at every finite tick for 0 < r < 1."
                ),
                "theorem_anchors": [
                    "Arche.Phase.CTS01_05_PhaseAndQuorum.cts01a_positive_tau_multirate_saddle_node_phase_diagram",
                    "Arche.Phase.CTS06_09_DeadzoneAndMinsky.cts06_fractional_rate_positive_floor_and_finite_time_geometric_tail",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Push Strain Above Rim (Compare r=1 vs 0.35)",
                "action_kind": "compare_tails",
                "nodes": [
                    {"label": "External Strain", "x": 190, "y": 205, "z": 0.35, "u": 0.0, "rate": 1.0, "pinned": True},
                    {"label": "Fast Latch (r=1.0)", "x": 580, "y": 115, "z": 0.70, "u": 0.0, "rate": 1.0},
                    {"label": "Leaky Latch (r=0.35)", "x": 580, "y": 295, "z": 0.70, "u": 0.0, "rate": 0.35},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 8, "factors": [1, 1]},
                    {"target": 1, "sign": 0, "mult": 1, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 8, "factors": [2, 2]},
                    {"target": 2, "sign": 0, "mult": 1, "factors": [0]},
                ],
            },
            {
                "id": "m4_hysteresis_and_two_regime_sleep",
                "code": "IV.2",
                "title": "Hysteresis & Calibrated Sleep Memory Revision (D_sleep = 1/4)",
                "headline": "Both memories persist awake; one uniform shunt D_sleep = 0.25 prunes m = 6 to 0 while preserving m = 8.",
                "plain_english": (
                    "While awake (Sleep Shunt = 0.00), both Weak Trace (m = 6) and Deep Memory (m = 8) hold ON indefinitely "
                    "(~0.59 and ~0.76). Apply the single uniform shunt D_sleep = 1/4 (0.25) with identical wiring to both: "
                    "Weak Trace extinguishes cleanly to 0.00 while Deep Memory stays consolidated at ~0.71."
                ),
                "mathematical_scope": (
                    "Exact canonical sleep pruning theorem: uniform D_sleep = 1/4 > 6/4 - 16/11 = 1/22 prunes m = 6 to 0, "
                    "while D_sleep = 1/4 < 8/4 - 16/11 = 6/11 preserves m = 8 consolidated (including tau = 2^-20)."
                ),
                "theorem_anchors": [
                    "Arche.Calculus.CausalEmergenceAndReadout.theia_canonicalConstants_cooperativeConsolidation_and_sleepPruning",
                    "Arche.Seeds.MasterSeedLaws.msl7_two_timescale_hysteretic_slow_stock_tipping",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Apply Uniform Sleep Shunt (D = 0.25)",
                "action_kind": "sleep_shunt",
                "nodes": [
                    {"label": "Sleep Shunt", "x": 190, "y": 205, "z": 0.0, "u": 0.0, "rate": 1.0, "pinned": True},
                    {"label": "Weak Trace (m=6)", "x": 580, "y": 115, "z": 0.60, "u": 0.0, "rate": 1.0},
                    {"label": "Deep Memory (m=8)", "x": 580, "y": 295, "z": 0.75, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 6, "factors": [1, 1]},
                    {"target": 1, "sign": 0, "mult": 1, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 8, "factors": [2, 2]},
                    {"target": 2, "sign": 0, "mult": 1, "factors": [0]},
                ],
            },
            {
                "id": "m4_denominator_erosion_cost_strain",
                "code": "IV.3",
                "title": "Cost & Strain Denominator Erosion",
                "headline": "A demand surge spikes Surface Dashboard briefly, tips Core Reserve, and leaves collapse irreversible.",
                "plain_english": (
                    "At baseline demand (0.24 < 6/11), Core Reserve (~0.71) and Surface Dashboard (~0.74) run sustainably "
                    "forever. Surge demand across the cliff and then restore calm baseline demand: Surface Dashboard peaks "
                    "above 0.80 first, Core Reserve tips to 0.00, and restoring calm demand afterward cannot revive it."
                ),
                "mathematical_scope": (
                    "MSL_2/MSL_3 positive-cone saddle-node erosion: transient dashboard gain masks denominator collapse, "
                    "and post-tipping load relief leaves the quadratic reserve trapped at the 0 attractor."
                ),
                "theorem_anchors": [
                    "Arche.Seeds.MasterSeedLaws.msl2_canonical_six_elevenths_rim",
                    "Arche.Seeds.MasterSeedLaws.msl3_positive_cone_relative_complement_bandpass",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Surge Across Cliff then Restore Calm",
                "action_kind": "erode_core",
                "nodes": [
                    {"label": "Demand Surge", "x": 190, "y": 285, "z": 0.14, "u": 0.08, "rate": 0.90},
                    {"label": "Core Reserve", "x": 430, "y": 110, "z": 0.72, "u": 0.0, "rate": 0.65},
                    {"label": "Surface Dashboard", "x": 670, "y": 285, "z": 0.70, "u": 0.0, "rate": 1.0},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 8, "factors": [1, 1]},
                    {"target": 1, "sign": 0, "mult": 2, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 4, "factors": [1]},
                    {"target": 2, "sign": 1, "mult": 6, "factors": [0]},
                ],
            },
            {
                "id": "m4_scar_ratchet_and_safety_interventions",
                "code": "IV.4",
                "title": "Scar-Ratchet Recovery & Certified Safety Interventions",
                "headline": "A calcified scar rule pins the core until a temporary safety shunt dissolves it and shuts off cleanly.",
                "plain_english": (
                    "After a crisis passes, a defensive emergency rule can stay locked ON at ~0.76 via its own self-loop, "
                    "pinning Healthy Core down at ~0.25. Pulse the matched Safety Relief Valve: the scar dissolves to 0.00, "
                    "the valve turns back OFF (0.00 residual drag), and Healthy Core rebounds permanently above 0.80."
                ),
                "mathematical_scope": (
                    "QP-free pure-shunt CBF safety shield (R75) and zero-watt catalytic self-dissolution (R89): temporary "
                    "shunt intervention clears the parasitic attractor with exact zero interior steady-state drag."
                ),
                "theorem_anchors": [
                    "Theia.Steering.Part18.r75_pure_shunt_cbf_shield_exact_zero_interior_invasiveness",
                    "Theia.Steering.Part23.r89_catalytic_bridge_one_tick_self_dissolution_zero_watts",
                ],
                "workbench_preset": "memory_latch_tipping",
                "action_label": "Pulse Safety Valve then Sunset",
                "action_kind": "clear_scar",
                "nodes": [
                    {"label": "Safety Relief Valve", "x": 190, "y": 115, "z": 0.0, "u": 0.0, "rate": 1.0},
                    {"label": "Calcified Scar Rule", "x": 430, "y": 115, "z": 0.75, "u": 0.0, "rate": 0.80},
                    {"label": "Healthy Core", "x": 580, "y": 295, "z": 0.35, "u": 0.35, "rate": 0.60},
                ],
                "edges": [
                    {"target": 1, "sign": 1, "mult": 8, "factors": [1, 1]},
                    {"target": 1, "sign": 0, "mult": 7, "factors": [0]},
                    {"target": 2, "sign": 1, "mult": 8, "factors": [2, 2]},
                    {"target": 2, "sign": 0, "mult": 4, "factors": [1]},
                ],
            },
        ],
    },
]

MUSEUM_CATALOG_PAYLOAD: dict[str, Any] = {
    "schema": "theia_museum_v2_constructive_4movements",
    "physics_constants": {
        "g": "11/32",
        "g_l": "1/2",
        "tau": "1/1048576",
        "deadzone": "soft_shrinkage_exact",
    },
    "n_movements": len(MUSEUM_MOVEMENTS),
    "n_exhibits": sum(len(m["exhibits"]) for m in MUSEUM_MOVEMENTS),
    "movements": MUSEUM_MOVEMENTS,
}
