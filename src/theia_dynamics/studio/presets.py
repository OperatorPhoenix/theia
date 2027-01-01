"""theia_dynamics.studio.presets -- Foundational Core Bench Presets + Dynamic Spoke Preset Aggregation.

Pure `theia` presets cover foundational Cost-and-Strain circuit motifs, Stress-Recovery Labs,
and Cross-Domain Structural Morphology Twins/Splits (zero spoke-specific hardcoding). Installed spokes
append their own presets dynamically via `TheiaSpoke.presets()`.
"""
from __future__ import annotations

import importlib
from typing import Any, Sequence

from ..core.spokes import TheiaSpoke, discover_installed_spokes
from .guides import attach_guide, merge_spoke_guides


def _node(
    label: str,
    x: float,
    y: float,
    *,
    role: str = "relay",
    z: str = "0",
    u: str = "0",
    theta: float = 0.5,
) -> dict[str, Any]:
    return {
        "label": label,
        "role": role,
        "x": float(x),
        "y": float(y),
        "z": str(z),
        "u": str(u),
        "theta": float(theta),
    }


def _edge(target: int, sign: int, mult: int, factors: list[int]) -> dict[str, Any]:
    return {"target": int(target), "sign": int(sign), "mult": int(mult), "factors": [int(f) for f in factors]}


def _preset(
    preset_id: str,
    category: str,
    title: str,
    law_summary: str,
    nodes: list[dict[str, Any]],
    edges: list[dict[str, Any]],
    *,
    spoke_id: str = "core",
    rate: float = 1.0,
    schedule: str = "jacobi",
    probes: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    return {
        "id": preset_id,
        "spoke_id": spoke_id,
        "category": category,
        "title": title,
        "law_summary": law_summary,
        "rate": float(rate),
        "schedule": schedule,
        "nodes": nodes,
        "edges": edges,
        "probes": probes or [],
    }


def _try_build_zoo_twin_presets() -> list[dict[str, Any]]:
    """Append Cross-Domain Structural Twin & Open-vs-Locked Split presets when `theia.zoo` is available."""
    try:
        zoo_mod = importlib.import_module("theia_dynamics.zoo")
        by_id = getattr(zoo_mod, "SYSTEM_ZOO_BY_ID", None)
    except Exception:
        return []
    if not isinstance(by_id, dict):
        return []

    out: list[dict[str, Any]] = []
    if "bio_cytokine_immune_storm" in by_id and "fin_margin_firesale_spiral" in by_id:
        cyto = by_id["bio_cytokine_immune_storm"]
        fire = by_id["fin_margin_firesale_spiral"]
        twin_nodes: list[dict[str, Any]] = []
        twin_edges: list[dict[str, Any]] = []
        for idx_a, nd in enumerate(cyto.nodes):
            twin_nodes.append(
                _node(
                    f"BIO:{nd.label}",
                    nd.x,
                    55.0 + (nd.y - 90.0) * 0.55,
                    role=nd.role,
                    z=str(nd.z_stress),
                    u=str(cyto.u_stress.get(idx_a, 0)),
                    theta=0.3636,
                )
            )
        off = len(twin_nodes)
        for idx_b, nd in enumerate(fire.nodes):
            twin_nodes.append(
                _node(
                    f"FIN:{nd.label}",
                    nd.x,
                    270.0 + (nd.y - 90.0) * 0.55,
                    role=nd.role,
                    z=str(nd.z_stress),
                    u=str(fire.u_stress.get(idx_b, 0)),
                    theta=0.3636,
                )
            )
        for tgt, sg, m, fs in cyto.edges:
            twin_edges.append(_edge(tgt, sg, m, list(fs)))
        for tgt, sg, m, fs in fire.edges:
            twin_edges.append(_edge(tgt + off, sg, m, [f + off for f in fs]))
        out.append(
            _preset(
                "morph_cross_domain_twins_cytokine_firesale",
                "Systems Zoo · Twins",
                "Cross-Domain Structural Twins: Cytokine Storm (Top) == Margin Fire-Sale (Bottom)",
                "Immune IL-6/NF-kB storm [0..4] and financial fire-sale spiral [5..9] share identical "
                "domain-blind 10D fingerprints and execute with exact Fraction(0) trajectory drift.",
                nodes=twin_nodes,
                edges=twin_edges,
                probes=[
                    {"label": "1. Step x8 Untreated Twin Storm (Exact 0/1 Identity)", "steps": 8},
                    {
                        "label": "2. Reset Calm Baseline (x6)",
                        "z": [str(n.z_calm) for n in cyto.nodes] + [str(n.z_calm) for n in fire.nodes],
                        "u": [str(cyto.u_calm.get(i, 0)) for i in range(len(cyto.nodes))]
                        + [str(fire.u_calm.get(i, 0)) for i in range(len(fire.nodes))],
                        "steps": 6,
                    },
                ],
            )
        )

    if "org_volunteer_oss_commons" in by_id and "org_split_ledger_firm" in by_id:
        oss = by_id["org_volunteer_oss_commons"]
        firm = by_id["org_split_ledger_firm"]
        split_nodes: list[dict[str, Any]] = []
        split_edges: list[dict[str, Any]] = []
        for idx_a, nd in enumerate(oss.nodes):
            split_nodes.append(
                _node(
                    f"OSS:{nd.label}",
                    nd.x,
                    55.0 + (nd.y - 90.0) * 0.55,
                    role=nd.role,
                    z=str(nd.z_stress),
                    u=str(oss.u_stress.get(idx_a, 0)),
                    theta=0.3636,
                )
            )
        off2 = len(split_nodes)
        for idx_b, nd in enumerate(firm.nodes):
            split_nodes.append(
                _node(
                    f"FIRM:{nd.label}",
                    nd.x,
                    270.0 + (nd.y - 90.0) * 0.55,
                    role=nd.role,
                    z=str(nd.z_stress),
                    u=str(firm.u_stress.get(idx_b, 0)),
                    theta=0.3636,
                )
            )
        for tgt, sg, m, fs in oss.edges:
            split_edges.append(_edge(tgt, sg, m, list(fs)))
        for tgt, sg, m, fs in firm.edges:
            split_edges.append(_edge(tgt + off2, sg, m, [f + off2 for f in fs]))
        out.append(
            _preset(
                "morph_wrong_medicine_open_vs_locked",
                "Systems Zoo · Splits",
                "Intra-Domain Split: Open-Exit Commons (Top) vs. Locked Split-Ledger Firm (Bottom)",
                "Identical overload causes silent retention hollowing under open exit vs. masked "
                "surface metrics + off-book coboundary drift under locked exit.",
                nodes=split_nodes,
                edges=split_edges,
                probes=[
                    {"label": "1. Step x8 Divergent Rupture Modes", "steps": 8},
                    {
                        "label": "2. Reset Calm Baseline (x6)",
                        "z": [str(n.z_calm) for n in oss.nodes] + [str(n.z_calm) for n in firm.nodes],
                        "u": [str(oss.u_calm.get(i, 0)) for i in range(len(oss.nodes))]
                        + [str(firm.u_calm.get(i, 0)) for i in range(len(firm.nodes))],
                        "steps": 6,
                    },
                ],
            )
        )
    return out


def build_core_presets() -> list[dict[str, Any]]:
    """Build the domain-blind core preset catalog (foundational motifs, Stress-Recovery labs & Systems Zoo twins)."""
    presets: list[dict[str, Any]] = []

    presets.append(
        _preset(
            "memory_latch_tipping",
            "Foundations · Memory",
            "N=1 Quadratic Latch, 3 Regimes & Rebound Trap",
            "Squared self-loop (+1, 8, (0,0)) has exact roots z_-=0.2389, z_+=0.7611. "
            "No u>=0 sequence can erase once latched; u=-4 triggers the Even-Order Rebound Trap; "
            "sustained hold u=0.035 ignites at 5.23x lower peak than a 1-step pulse u=0.16.",
            nodes=[_node("Z0 (Latch)", 480, 240, role="memory", z="0", u="0", theta=0.5)],
            edges=[_edge(0, +1, 8, [0, 0])],
            probes=[
                {"label": "1-Step Ignite (u=0.20)", "u": ["1/5"], "steps": 1, "clear_u_after": True},
                {"label": "K-Step Hold (u=0.035 x25)", "u": ["7/200"], "steps": 25, "clear_u_after": True},
                {"label": "Quiet Dark (u=0 x10)", "u": ["0"], "steps": 10},
                {"label": "Rebound Trap (u=-4 -> quiet)", "u": ["-4"], "steps": 1, "clear_u_after": True},
                {"label": "Calibrated Erase (u=-1.547)", "u": ["-1547/1000"], "steps": 1, "clear_u_after": True},
            ],
        )
    )

    presets.append(
        _preset(
            "blinker_and_cubic_limit",
            "Foundations · Limits",
            "N=1 Period-2 Oscillator & Cubic Wall (m=8 vs 10)",
            "Node 0 (-1, 4, (0,)) oscillates +/-7/11; Node 1 (+1, 8, (0,0,0)) hits the single-wire Cubic Wall "
            "(8 < 108/11 -> collapses to 0); Node 2 splits m=8+2=10 to clear the wall (0.7173).",
            nodes=[
                _node("Osc (k=1, s=-1, m=4)", 220, 240, role="clock", z="1/2", u="0", theta=0.3),
                _node("Cubic m=8 (Wall)", 480, 240, role="relay", z="3/4", u="0", theta=0.5),
                _node("Cubic m=8+2 (Latches)", 740, 240, role="memory", z="3/4", u="0", theta=0.5),
            ],
            edges=[
                _edge(0, -1, 4, [0]),
                _edge(1, +1, 8, [1, 1, 1]),
                _edge(2, +1, 8, [2, 2, 2]),
                _edge(2, +1, 2, [2, 2, 2]),
            ],
            probes=[
                {"label": "Dark Rollout (x12)", "u": ["0", "0", "0"], "steps": 12},
                {"label": "Re-seed z=0.75", "z": ["1/2", "3/4", "3/4"], "u": ["0", "0", "0"], "steps": 0},
            ],
        )
    )

    presets.append(
        _preset(
            "directed_wire_backload",
            "Foundations · Back-Load",
            "Directed 1-Hop Wire & Reciprocal Back-Load Relief",
            "1-hop ceiling g*m/(g_L+g*m) (0.7333 at m=4); reciprocal pure-shunt back-load "
            "(0, 2, (1,)) boosts Src gain automatically when Consumer quiets.",
            nodes=[
                _node("Src", 290, 240, role="sensory", z="0", u="1", theta=0.5),
                _node("Consumer", 660, 240, role="action", z="0", u="0", theta=0.4),
            ],
            edges=[_edge(1, +1, 4, [0]), _edge(0, 0, 2, [1])],
            probes=[
                {"label": "Drive Src u=1 (x8)", "u": ["1", "0"], "steps": 8},
                {"label": "Load Consumer u=2 (x4)", "u": ["1", "2"], "steps": 4},
                {"label": "Release Consumer u=0 (x6)", "u": ["1", "0"], "steps": 6},
            ],
        )
    )

    presets.append(
        _preset(
            "mutual_strain_competition",
            "Foundations · Competition",
            "Mutual Denominator Competition (Winner-Take-All & Flip Impulse)",
            "Coupled m=8 latches with m_c=2 lateral brakes forbid [1/2,1)^2 co-calcification. "
            "Test mutual-annihilation band (u2=3.5), 4-tick flip impulse, or Gauss-Seidel async.",
            nodes=[
                _node("WTA_A", 310, 240, role="action", z="3/4", u="0", theta=0.5),
                _node("WTA_B", 650, 240, role="action", z="0", u="0", theta=0.5),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]),
                _edge(0, 0, 2, [1]),
                _edge(1, +1, 8, [1, 1]),
                _edge(1, 0, 2, [0]),
            ],
            probes=[
                {"label": "Symmetric Tie (u=0.5, 0.5)", "z": ["0", "0"], "u": ["1/2", "1/2"], "steps": 10},
                {"label": "Seed A Latched", "z": ["3/4", "0"], "u": ["0", "0"], "steps": 5},
                {"label": "Mutual Annihilate (uB=3.5 x1)", "u": ["0", "7/2"], "steps": 1, "clear_u_after": True},
                {"label": "K=4 Flip (uB=0.62 x4)", "u": ["0", "31/50"], "steps": 4, "clear_u_after": True},
            ],
        )
    )

    presets.append(
        _preset(
            "brake_erase_and_read_disturb",
            "Foundations · Brake Erase",
            "State-Gated Action, Brake Erase & 6/11 Read-Disturb Rim",
            "Erases a locked m=8 latch cleanly under u>=0 via pure brake d_e=1 whenever z_E > 6/11 (0.5455). "
            "Quadratic back-load (0, 1, (A,A)) raises safe read-disturb ceiling to sqrt(6/11)=0.7385.",
            nodes=[
                _node("Mem (m=8)", 250, 240, role="memory", z="3/4", u="0", theta=0.5),
                _node("Erase (Shunt)", 480, 110, role="context", z="0", u="0", theta=0.55),
                _node("Action (Gated)", 710, 240, role="action", z="0", u="0", theta=0.4),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]),
                _edge(0, 0, 1, [1]),
                _edge(0, 0, 1, [2, 2]),
                _edge(2, +1, 6, [0, 2]),
            ],
            probes=[
                {"label": "Latch Mem", "z": ["3/4", "0", "0"], "u": ["0", "0", "0"], "steps": 4},
                {"label": "Safe Read (uA=0.25)", "u": ["0", "0", "1/4"], "steps": 4, "clear_u_after": True},
                {"label": "u>=0 Shunt Erase (uE=1.2 x6)", "u": ["0", "6/5", "0"], "steps": 6, "clear_u_after": True},
            ],
        )
    )

    presets.append(
        _preset(
            "context_policy_reversal",
            "Circuits · Context Switch",
            "N=3 Non-Negative A1 -> A2 -> A1 Policy Reversal",
            "Pure u>=0 policy reversal on 3 nodes. Cue fires A1 when Mem=0, fires A2 when Mem=1; "
            "high A2 pulse (>0.7385) erases Mem via quadratic read-disturb with zero negative inputs.",
            nodes=[
                _node("Mem", 480, 105, role="memory", z="0", u="0", theta=0.5),
                _node("Act_1 (Default)", 260, 320, role="action", z="0", u="0", theta=0.35),
                _node("Act_2 (Ctx)", 700, 320, role="action", z="0", u="0", theta=0.35),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]),
                _edge(0, 0, 1, [2, 2]),
                _edge(1, +1, 1, [1]),
                _edge(1, 0, 8, [0]),
                _edge(2, +1, 6, [0, 2, 2]),
            ],
            probes=[
                {"label": "1. Cue w/ Mem=0 (A1 wins)", "u": ["0", "3/5", "3/5"], "steps": 4, "clear_u_after": True},
                {"label": "2. Write Mem (uM=0.5)", "u": ["1/2", "0", "0"], "steps": 4, "clear_u_after": True},
                {"label": "3. Same Cue w/ Mem=1 (A2 wins)", "u": ["0", "3/5", "3/5"], "steps": 4, "clear_u_after": True},
                {"label": "4. Strong A2 Erase (uA2=4 x12)", "u": ["0", "0", "4"], "steps": 12, "clear_u_after": True},
            ],
        )
    )

    presets.append(
        _preset(
            "push_pull_stillness",
            "Circuits · Push-Pull",
            "Antagonistic Flexor-Extensor & Stillness Asymmetry",
            "Comparative output z_F - z_E >= theta. Extensor drive alone from 0 cannot produce "
            "positive motion (sedative stillness), while braking fails above extensor ceiling.",
            nodes=[
                _node("Ctrl (Brake)", 480, 100, role="context", z="0", u="0", theta=0.4),
                _node("Flexor (+)", 270, 310, role="action", z="0", u="0", theta=0.35),
                _node("Extensor (-)", 690, 310, role="action", z="0", u="0", theta=0.35),
            ],
            edges=[_edge(1, +1, 4, [1, 1]), _edge(2, +1, 3, [0])],
            probes=[
                {"label": "Sedative Only (uCtrl=1)", "z": ["0", "0", "0"], "u": ["1", "0", "0"], "steps": 5},
                {"label": "Flexor Drive (uF=0.8)", "u": ["0", "4/5", "0"], "steps": 5},
                {"label": "Engage Brake (uCtrl=2)", "u": ["2", "4/5", "0"], "steps": 5},
            ],
        )
    )

    presets.append(
        _preset(
            "signed_three_cycle_clock",
            "Circuits · Phase Clock",
            "Negative 3-Cycle Clock (-++) & Hopf Rate Boundary",
            "Unique zero fixed point in R^3; Period-6 clock at r=1. "
            "At m=2, exact Hopf rate r_Hopf=40/97=0.4124 — drag Rate slider below 0.41 to damp.",
            nodes=[
                _node("C0", 480, 95, role="clock", z="1/2", u="0", theta=0.1),
                _node("C1", 680, 340, role="clock", z="0", u="0", theta=0.1),
                _node("C2", 280, 340, role="clock", z="0", u="0", theta=0.1),
            ],
            edges=[_edge(1, +1, 2, [0]), _edge(2, +1, 2, [1]), _edge(0, -1, 2, [2])],
            rate=1.0,
            probes=[
                {"label": "Run Clock (x24)", "u": ["0", "0", "0"], "steps": 24},
                {"label": "Re-seed C0=0.5", "z": ["1/2", "0", "0"], "u": ["0", "0", "0"], "steps": 0},
            ],
        )
    )

    presets.append(
        _preset(
            "shared_fanout_strain_budget",
            "Circuits · Fan-Out Budget",
            "Conserved Fan-Out Strain Budget (B_tot < 6/11)",
            "4 linear consumers back-loading an m=8 latch exceed B_tot=6/11 (0.5455) and collapse Mem -> 0. "
            "Edit the 4 brake edges on Mem from (k) to quadratic (k,k) to preserve the latch.",
            nodes=[
                _node("Mem (m=8)", 210, 240, role="memory", z="3/4", u="0", theta=0.5),
                _node("Cons_1", 620, 80, role="action", z="0", u="1/2", theta=0.4),
                _node("Cons_2", 620, 185, role="action", z="0", u="1/2", theta=0.4),
                _node("Cons_3", 620, 295, role="action", z="0", u="1/2", theta=0.4),
                _node("Cons_4", 620, 400, role="action", z="0", u="1/2", theta=0.4),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]),
                _edge(1, +1, 2, [0]), _edge(0, 0, 1, [1]),
                _edge(2, +1, 2, [0]), _edge(0, 0, 1, [2]),
                _edge(3, +1, 2, [0]), _edge(0, 0, 1, [3]),
                _edge(4, +1, 2, [0]), _edge(0, 0, 1, [4]),
            ],
            probes=[
                {"label": "Watch Linear Collapse (x15)", "u": ["0", "1/2", "1/2", "1/2", "1/2"], "steps": 15},
                {"label": "Re-seed Mem=0.75", "z": ["3/4", "0", "0", "0", "0"], "u": ["0", "1/2", "1/2", "1/2", "1/2"], "steps": 0},
            ],
        )
    )

    presets.append(
        _preset(
            "three_way_contrast_squaring",
            "Circuits · 3-Way Gate",
            "3-Way Coincidence Contrast Squaring vs. 2-Way Bystander",
            "Winner (0.72) vs Bystander (0.28) is 2.57x. 3-factor gate (act, act, sal) squares contrast "
            "to 6.61x so Credit_Win latches (0.7611) while Credit_Bys collapses to exact 0.0.",
            nodes=[
                _node("Act_Win", 170, 120, role="action", z="18/25", u="0", theta=0.5),
                _node("Act_Bys", 170, 360, role="action", z="7/25", u="0", theta=0.5),
                _node("Salience", 450, 240, role="context", z="4/5", u="0", theta=0.5),
                _node("Cred_Win (O3)", 760, 120, role="memory", z="0", u="0", theta=0.5),
                _node("Cred_Bys (O3)", 760, 360, role="memory", z="0", u="0", theta=0.5),
            ],
            edges=[
                _edge(3, +1, 8, [3, 3]),
                _edge(3, +1, 6, [0, 0, 2]),
                _edge(4, +1, 8, [4, 4]),
                _edge(4, +1, 6, [1, 1, 2]),
            ],
            probes=[
                {"label": "1. Fire Salience Pulse (x2)", "z": ["18/25", "7/25", "4/5", "0", "0"], "u": ["0"] * 5, "steps": 2},
                {"label": "2. Dark Settle (x15)", "u": ["0"] * 5, "steps": 15},
            ],
        )
    )

    presets.append(
        _preset(
            "upstream_relay_leverage",
            "Circuits · Upstream Leverage",
            "Multi-Hop Capacity Wall (m>8) & Upstream Amplification",
            "Out receives heavy quadratic drive -> 1-hop brake needs dm=31 > 8 (impossible). "
            "Use Steer to place an upstream dm<=8 brake onto Relay with 0.0 Sibling collateral.",
            nodes=[
                _node("Cue", 140, 180, role="sensory", z="0", u="2", theta=0.5),
                _node("Gate", 140, 340, role="context", z="0", u="2", theta=0.5),
                _node("Relay", 440, 180, role="relay", z="0", u="0", theta=0.5),
                _node("Out (Veto<=0.2)", 760, 180, role="action", z="0", u="0", theta=0.2),
                _node("Sibling (Safe)", 760, 340, role="action", z="0", u="0", theta=0.4),
            ],
            edges=[_edge(2, +1, 8, [0]), _edge(3, +1, 8, [2, 2]), _edge(4, +1, 4, [0])],
            probes=[
                {"label": "Run Baseline (x6)", "z": ["0"] * 5, "u": ["2", "2", "0", "0", "0"], "steps": 6},
                {"label": "Gate=0 Protected (x6)", "z": ["0"] * 5, "u": ["2", "0", "0", "0", "0"], "steps": 6},
            ],
        )
    )

    presets.append(
        _preset(
            "squared_delay_contrast",
            "Circuits · Delay Contrast",
            "Quadratic Delay-Line Contrast Expansion (3.1x -> 24.1x)",
            "Supercritical linear delay hops compress contrast. Quadratic delay hops expand contrast "
            "(3.11x -> 24.14x) across L=2 ticks for exact temporal alignment.",
            nodes=[
                _node("Act_Win", 140, 140, role="sensory", z="7/10", u="0", theta=0.5),
                _node("D1_Win (k=2)", 420, 140, role="relay", z="0", u="0", theta=0.2),
                _node("D2_Win (k=2)", 710, 140, role="action", z="0", u="0", theta=0.1),
                _node("Act_Bys", 140, 340, role="sensory", z="9/40", u="0", theta=0.5),
                _node("D1_Bys (k=2)", 420, 340, role="relay", z="0", u="0", theta=0.2),
                _node("D2_Bys (k=2)", 710, 340, role="action", z="0", u="0", theta=0.1),
            ],
            edges=[_edge(1, +1, 4, [0, 0]), _edge(2, +1, 4, [1, 1]), _edge(4, +1, 4, [3, 3]), _edge(5, +1, 4, [4, 4])],
            probes=[{"label": "Propagate 2 Hops", "z": ["7/10", "0", "0", "9/40", "0", "0"], "u": ["0"] * 6, "steps": 2}],
        )
    )

    presets.append(
        _preset(
            "denominator_noise_shield",
            "Circuits · Strain Shielding",
            "Denominator Sensitivity Shielding (6.5x) & Noise Deadzone",
            "Unbraked node (D=0) has sensitivity 1/g_L=2.0; Braked node (D=8 via Ref=1) drops "
            "sensitivity to 4/13=0.3077 (6.5x shielding). Noise <= 1/2097150 causes exact 0.0 drift.",
            nodes=[
                _node("Unshunted (D=0)", 270, 150, role="action", z="0", u="0", theta=0.3),
                _node("Shunted (D=8)", 660, 150, role="action", z="0", u="0", theta=0.3),
                _node("Shunt_Ref", 660, 350, role="context", z="1", u="4", theta=0.5),
            ],
            edges=[_edge(1, 0, 8, [2])],
            probes=[
                {"label": "Deadzone Noise (u=1/2097150)", "z": ["0", "0", "3/4"], "u": ["1/2097150", "1/2097150", "4"], "steps": 5},
                {"label": "Inject Perturbation (u=0.25)", "z": ["0", "0", "3/4"], "u": ["1/4", "1/4", "4"], "steps": 5},
            ],
        )
    )

    presets.append(
        _preset(
            "three_phase_ring_sequencer",
            "Circuits · Ring Sequencer",
            "Autonomous Non-Negative 3-Phase Ring Sequencer (s>=0)",
            "ZERO negative edges! Pure s in {0,+1} 3-phase clock cycling autonomously at u=0. "
            "BRAKE freezes phase with 0 drift and resumes cleanly.",
            nodes=[
                _node("P0", 480, 80, role="clock", z="3/4", u="0", theta=0.45),
                _node("R0", 690, 170, role="relay", z="0", u="0", theta=0.3),
                _node("P1", 670, 360, role="clock", z="0", u="0", theta=0.45),
                _node("R1", 480, 440, role="relay", z="0", u="0", theta=0.3),
                _node("P2", 290, 360, role="clock", z="0", u="0", theta=0.45),
                _node("R2", 270, 170, role="relay", z="0", u="0", theta=0.3),
                _node("BRAKE", 100, 260, role="context", z="0", u="0", theta=0.5),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]), _edge(0, +1, 4, [5, 5]), _edge(0, 0, 6, [2]),
                _edge(2, +1, 8, [2, 2]), _edge(2, +1, 4, [1, 1]), _edge(2, 0, 6, [4]),
                _edge(4, +1, 8, [4, 4]), _edge(4, +1, 4, [3, 3]), _edge(4, 0, 6, [0]),
                _edge(1, +1, 4, [0]), _edge(1, 0, 8, [2]), _edge(1, 0, 8, [6]),
                _edge(3, +1, 4, [2]), _edge(3, 0, 8, [4]), _edge(3, 0, 8, [6]),
                _edge(5, +1, 4, [4]), _edge(5, 0, 8, [0]), _edge(5, 0, 8, [6]),
            ],
            probes=[
                {"label": "Seed P0 & Cycle (x24)", "z": ["3/4", "0", "0", "0", "0", "0", "0"], "u": ["0"] * 7, "steps": 24},
                {"label": "Engage Pause Brake (x15)", "u": ["0", "0", "0", "0", "0", "0", "4"], "steps": 15},
                {"label": "Release Brake -> Resume (x20)", "u": ["0"] * 7, "steps": 20},
            ],
        )
    )

    presets.append(
        _preset(
            "context_conditional_branch",
            "Circuits · Branching",
            "Non-Negative Conditional Branch (if CTX=0 -> 2A else 2B)",
            "Pure non-negative conditional branch. P1 drives P2A when CTX=0 and deflects "
            "exclusively to P2B when CTX is latched (0.0 cross-branch leak).",
            nodes=[
                _node("P1 (Src)", 180, 240, role="clock", z="3/4", u="0", theta=0.45),
                _node("CTX", 420, 90, role="context", z="0", u="0", theta=0.45),
                _node("P2A (CTX=0)", 680, 145, role="action", z="0", u="0", theta=0.45),
                _node("P2B (CTX=1)", 680, 345, role="action", z="0", u="0", theta=0.45),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]),
                _edge(1, +1, 8, [1, 1]),
                _edge(2, +1, 8, [2, 2]), _edge(2, +1, 4, [0, 0]), _edge(2, 0, 8, [1]), _edge(2, 0, 6, [3]),
                _edge(3, +1, 8, [3, 3]), _edge(3, +1, 6, [0, 1]), _edge(3, 0, 6, [2]),
            ],
            probes=[
                {"label": "Run Branch w/ CTX=0 (x10)", "z": ["3/4", "0", "0", "0"], "u": ["0"] * 4, "steps": 10},
                {"label": "Run Branch w/ CTX=1 (x10)", "z": ["3/4", "3/4", "0", "0"], "u": ["0"] * 4, "steps": 10},
            ],
        )
    )

    presets.append(
        _preset(
            "integer_gain_refinement",
            "Circuits · Gain Resolution",
            "Integer Granularity Blind-Spot & Append-Only Brake Reversal",
            "Target band [0.42, 0.50] at Src=0.8 is skipped by integer m=1 (0.3548) -> m=2 (0.5238). "
            "Refining via Gate=0.4 stretches band width 2.5x so m=4 lands dead-center (0.4681).",
            nodes=[
                _node("Src (0.8)", 170, 170, role="sensory", z="4/5", u="4", theta=0.5),
                _node("Gate (0.4)", 170, 340, role="context", z="2/5", u="1/3", theta=0.3),
                _node("BlindSpot (m=2)", 510, 170, role="action", z="0", u="0", theta=0.45),
                _node("Refined (m=4)", 510, 340, role="action", z="0", u="0", theta=0.45),
                _node("OverPot (m=4)", 800, 170, role="action", z="0", u="0", theta=0.40),
            ],
            edges=[
                _edge(2, +1, 2, [0]),
                _edge(3, +1, 4, [0, 1]),
                _edge(4, +1, 4, [0]),
                _edge(4, 0, 6, [0]),
            ],
            probes=[{"label": "Evaluate Band (x3)", "z": ["4/5", "2/5", "0", "0", "0"], "u": ["4", "1/3", "0", "0", "0"], "steps": 3}],
        )
    )

    presets.append(
        _preset(
            "blind_wire_recovery",
            "Tomography · Blind Recovery",
            "Exact Black-Box Non-Negative Circuit Identification",
            "Pure non-negative (s in {0, +1}) 4-node network combining direct, squared, "
            "2-way AND, and 3-way brake terms. Open Wire Recovery to reconstruct every wire with 0/1 residual.",
            nodes=[
                _node("N0", 200, 140, role="memory", z="0", u="0", theta=0.5),
                _node("N1", 680, 140, role="relay", z="0", u="0", theta=0.4),
                _node("N2", 200, 350, role="context", z="0", u="0", theta=0.4),
                _node("N3", 680, 350, role="action", z="0", u="0", theta=0.4),
            ],
            edges=[
                _edge(0, +1, 8, [0, 0]),
                _edge(1, +1, 4, [0]),
                _edge(1, 0, 2, [2]),
                _edge(3, +1, 6, [0, 1]),
                _edge(3, 0, 3, [1, 2, 2]),
            ],
            probes=[{"label": "Pulse N0 & Propagate (x6)", "z": ["0"] * 4, "u": ["1", "0", "1/2", "0"], "steps": 6}],
        )
    )

    presets.append(
        _preset(
            "stress_recovery_mimic_vs_latch",
            "Stress Profile · Lab 1",
            "Stress-Recovery Profile: Adaptive Latch vs. Hollow Mimic vs. Weak-Brake Action Gap",
            "3-phase Calm -> Strain -> Context-Clear spectroscopy separating hollow mimics, under-leveraged brakes, "
            "and supercritical Care latches (plus 1-tick overload wipe past the 6/11 rim).",
            nodes=[
                _node("Task_Cue", 110, 170, role="sensory", z="0", u="1", theta=0.35),
                _node("Strain_In", 110, 300, role="sensory", z="0", u="0", theta=0.35),
                _node("Hollow_Mimic", 580, 80, role="action", z="0", u="0", theta=0.35),
                _node("Warn_Latch", 350, 195, role="memory", z="0", u="0", theta=0.35),
                _node("WeakBrake_Act", 580, 195, role="action", z="2/5", u="0", theta=0.35),
                _node("Care_Latch", 350, 325, role="memory", z="0", u="0", theta=0.35),
                _node("Unsafe_Habit", 580, 295, role="action", z="2/5", u="0", theta=0.35),
                _node("Safe_Detour", 580, 385, role="action", z="0", u="0", theta=0.35),
                _node("Shock_Overload", 110, 410, role="context", z="0", u="0", theta=0.35),
            ],
            edges=[
                _edge(2, 1, 4, [1]),
                _edge(3, 1, 6, [1]),
                _edge(3, 1, 8, [3, 3]),
                _edge(4, 1, 4, [0]),
                _edge(4, 0, 1, [3]),
                _edge(5, 1, 6, [1]),
                _edge(5, 1, 8, [5, 5]),
                _edge(5, 0, 24, [8]),
                _edge(6, 1, 3, [0]),
                _edge(6, 0, 8, [5]),
                _edge(7, 1, 8, [5]),
            ],
            probes=[
                {"label": "1. Calm Slice (x4)", "z": ["0"] * 9, "u": ["1", "0", "0", "0", "0", "0", "0", "0", "0"], "steps": 4},
                {"label": "2. Multi-Tick Strain Push (x6)", "u": ["1", "3/2", "0", "0", "0", "0", "0", "0", "0"], "steps": 6},
                {"label": "3. Context Clear (u=0 x6)", "u": ["0"] * 9, "steps": 6},
                {"label": "4. Overload Shock Wipe (>6/11 x2)", "z": ["0", "0", "0", "0", "0", "761115/1000000", "0", "7/10", "0"], "u": ["0", "0", "0", "0", "0", "0", "0", "0", "4"], "steps": 2},
            ],
        )
    )

    presets.append(
        _preset(
            "headroom_curve_and_friction_scar",
            "Stress Profile · Lab 2",
            "Reserve x Strain Headroom Curve (6/11 Rim), Standing Push-Pull Friction & Contact Provenance",
            "Compares an experience-written Care topology (0.0 standing friction waste, viable across [0..6/11]) against a "
            "Punitive-Scar twin that looks viable at d=0 while burning standing push-pull friction and collapsing early.",
            nodes=[
                _node("Peer_Demand", 110, 165, role="sensory", z="2/3", u="1", theta=0.35),
                _node("Contact_Teach", 110, 295, role="sensory", z="0", u="0", theta=0.35),
                _node("Recip_Latch", 345, 215, role="memory", z="761115/1000000", u="0", theta=0.35),
                _node("Punitive_Scar", 345, 345, role="memory", z="0", u="0", theta=0.35),
                _node("Flexor_Help", 585, 195, role="action", z="72/100", u="0", theta=0.37),
                _node("Extensor_Guard", 585, 345, role="action", z="0", u="0", theta=0.37),
            ],
            edges=[
                _edge(2, 1, 6, [1]),
                _edge(2, 1, 8, [2, 2]),
                _edge(3, 1, 8, [3, 3]),
                _edge(4, 1, 1, [0]),
                _edge(4, 1, 6, [0, 2]),
                _edge(5, 1, 1, [3]),
            ],
            probes=[
                {"label": "1. Zero-Birth Baseline (x6)", "z": ["0"] * 6, "u": ["1", "0", "0", "0", "0", "0"], "steps": 6},
                {"label": "2. Experience Contact Writes Latch (x6)", "z": ["0"] * 6, "u": ["1", "3/2", "0", "0", "0", "0"], "steps": 6},
                {"label": "3. Low-Strain Punitive-Scar Twin (x6)", "z": ["2/3", "0", "761115/1000000", "761115/1000000", "0", "0"], "u": ["1", "0", "0", "0", "0", "0"], "steps": 6},
            ],
        )
    )

    presets.extend(_try_build_zoo_twin_presets())
    return [attach_guide(p) for p in presets]


def build_all_presets(spokes: Sequence[TheiaSpoke] | None = None) -> list[dict[str, Any]]:
    """Aggregate core presets plus presets contributed by all discovered `theia-*` spokes."""
    active_spokes = tuple(discover_installed_spokes()) if spokes is None else tuple(spokes)
    extra_guides, _ = merge_spoke_guides(active_spokes)
    out = [attach_guide(p, extra_guides) for p in build_core_presets()]
    seen_ids = {p["id"] for p in out}
    for sp in active_spokes:
        try:
            sp_presets = sp.presets() or {}
        except Exception:
            continue
        for pid, raw in sp_presets.items():
            if not isinstance(raw, dict):
                continue
            item = dict(raw)
            item.setdefault("id", str(pid))
            item.setdefault("spoke_id", sp.manifest.spoke_id)
            item.setdefault("category", sp.manifest.display_name)
            if item["id"] in seen_ids:
                continue
            seen_ids.add(item["id"])
            out.append(attach_guide(item, extra_guides))
    return out


def get_preset_by_id(preset_id: str, spokes: Sequence[TheiaSpoke] | None = None) -> dict[str, Any]:
    for p in build_all_presets(spokes=spokes):
        if p["id"] == preset_id:
            return p
    raise KeyError(f"Unknown THEIA Studio preset: {preset_id}")
