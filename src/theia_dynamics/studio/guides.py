"""theia_dynamics.studio.guides -- Plain-English Field Guide, Basics Map, Findings Atlas & Ecosystem Directory.

Pure Python stdlib. Written for general systems thinkers first: explains every visual control on the
warm-tungsten bench in plain language before surfacing exact closed-form rational laws and Lean 4
theorem anchors.
"""
from __future__ import annotations

from typing import Any, Mapping, Sequence


ECOSYSTEM_DIRECTORY: list[dict[str, Any]] = [
    {
        "repo_name": "arche-dynamics",
        "package_name": "arche_dynamics",
        "spoke_id": "arche",
        "display_name": "ARCHĒ (Foundational Mathematics)",
        "audience": "Mathematicians, theorists, formal verification engineers, and systems scientists",
        "summary": (
            "Standalone Pillar I mathematical core and Mathlib-only Lean 4 formalization of Saturating Hypergraph "
            "Dynamics (SHD): exact Fraction and 0.0-ULP float32 steppers, 8 lifters, quotient hierarchy, and CTS_01..14."
        ),
        "install_hint": "pip install arche-dynamics",
        "relative_path": "../arche-dynamics/",
        "installed_by_default": True,
    },
    {
        "repo_name": "theia",
        "package_name": "theia_dynamics",
        "spoke_id": "core",
        "display_name": "THEIA Core & Systems Zoo",
        "audience": "Individuals, scientists, systems thinkers, physicists, biologists, economists, students",
        "summary": (
            "Universal Cost-and-Strain circuit physics (exact Fraction + 0-ULP float32), 8 gain-restored lifters, "
            "4-pillar exact quotients, 3-phase stress-recovery spectroscopy, blind forest tomography, 24-system Cross-Domain Zoo "
            "(K* = 7 emergent morphologies), and the offline Warm-Tungsten Studio workbench."
        ),
        "install_hint": "pip install theia-dynamics",
        "relative_path": "../theia/",
        "installed_by_default": True,
    },
    {
        "repo_name": "theia-communities",
        "package_name": "theia_communities",
        "spoke_id": "communities",
        "display_name": "Communities & Institutions",
        "audience": "Open-source maintainers, civic stewards, organizational leaders, behavioral economists",
        "summary": (
            "Air-gapped zero-text behavioral early-warning observatory (L1-L9 lenses), queue-censoring cure, "
            "post-shock scar-ratchet hysteresis, open-exit migration & hypergrowth assimilation cliffs, "
            "budgeted multi-stage repair scheduling, and public dataset adapters (GitHub, ASFI, OCEL ERP, civic commons)."
        ),
        "install_hint": "pip install theia-communities",
        "relative_path": "../theia-communities/",
        "installed_by_default": False,
    },
    {
        "repo_name": "theia-swarms",
        "package_name": "theia_swarms",
        "spoke_id": "swarms",
        "display_name": "AI Swarms & Governance",
        "audience": "AI safety & eval teams, multi-agent framework builders, post-training & governance engineers",
        "summary": (
            "Zero-text multi-agent trajectory oversight, Hodge suppressed-edge chord locators, Doob zero-dilution "
            "fork pinpointing, 5-layer closed-loop Constitutional Swarm Governor, Farkas pre-damage perverse-incentive "
            "certification, multi-ledger Say-Do sheaf fusion, and upstream SFT/RL training-corpus hygiene."
        ),
        "install_hint": "pip install theia-swarms",
        "relative_path": "../theia-swarms/",
        "installed_by_default": False,
    },
    {
        "repo_name": "theia-silicon",
        "package_name": "theia_silicon",
        "spoke_id": "silicon",
        "display_name": "Digital Silicon & Compilers",
        "audience": "Compiler engineers, formal-methods researchers, asynchronous QDI silicon & EDA designers",
        "summary": (
            "Fail-closed typed bounded Python-to-THEIA compiler, 5-pass ROBDD/cohort/CEGAR exact middle-end with "
            "incompressibility certificates, clockless QDI logic & ALU/ECC/Horn-SAT/Datalog blocks, hybrid Mode-A/B "
            "co-processor synthesis, Verilog export, and standard-cell RATIONAL-CELL EDA datasheets."
        ),
        "install_hint": "pip install theia-silicon",
        "relative_path": "../theia-silicon/",
        "installed_by_default": False,
    },
]


BASICS_SECTIONS: list[dict[str, Any]] = [
    {
        "title": "1. What Is a Node (Each Circle)?",
        "body": (
            "A node is a single dial whose level z lives strictly inside (-1, +1) "
            "(in non-negative circuits, simply 0 = OFF up to 1 = FULL ON). "
            "The number inside the circle is its current value. "
            "The dashed inner circle marks its decision threshold theta: once z climbs past theta, "
            "the outer ring glows bright orange to show the node has FIRED. "
            "A golden dashed outer ring marks a self-sustaining memory latch that stays ON even in the dark."
        ),
    },
    {
        "title": "2. The Two Drag Handles: z (State) vs. u (External Push)",
        "body": (
            "When you click any node, two vertical rails appear beside it:\n"
            "- Left gold rail (z): The node's current activity right now. Drag it to drop the node at any starting level.\n"
            "- Right orange rail (u): An external push from the outside world (a sensory cue, load, or shock). "
            "Setting u = 0 ('Dark') reveals what the system holds completely on its own."
        ),
    },
    {
        "title": "3. The Three Wire Types & Multiplication (^2, ^3, Diamond)",
        "body": (
            "- Green solid arrow (+1): Pushes the target node UP.\n"
            "- Orange dashed T-bar (0 Shunt / Brake): Never pushes negative! Instead it divides the target down toward 0, "
            "like opening a drain valve or pressing a brake.\n"
            "- Red solid arrow (-1): Actively pulls the target DOWN (can drive it negative).\n"
            "- x8 (multiplicity m): How many integer copies of that wire exist. Scroll on a badge to adjust m live; "
            "click to cycle +1 / 0 / -1; Alt-click to mute.\n"
            "- ^2 / ^3 or Brass Diamond: Multiplication! Squaring (^2) suppresses tiny noise while keeping strong signals loud. "
            "A Brass Diamond (A x B) is an AND-gate: it only passes flux when every connected factor is active simultaneously."
        ),
    },
    {
        "title": "4. Cost-and-Strain Balance (Why Nothing Ever Blows Up)",
        "body": (
            "Every single node obeys the exact same rational balance every tick:\n"
            "next level ~ (external push u + green pushes - red pulls) / (resting leak g_L + |u| + ALL incoming wires).\n"
            "Because every incoming wire adds to the denominator as well, no node can ever explode past 1. "
            "And because orange brakes (0) only add to the denominator, they cleanly damp a node toward 0 without "
            "ever overshooting negative."
        ),
    },
    {
        "title": "5. How to Read the Two Bottom Screens (CRTs)",
        "body": (
            "- Left Screen (Oscilloscope): History over time (left to right = ticks; up/down = node level). "
            "The orange dashed horizontal line marks the selected node's firing threshold theta.\n"
            "- Right Screen (1D Return Map): A 'where does this node go next?' crystal ball. "
            "Where the green curve crosses the dashed diagonal is a resting point: solid green dots (STABLE) are valleys; "
            "hollow yellow rings (SEPARATRIX) are hilltops/tipping points. Click anywhere on the plot to drop z there.\n"
            "- Right Screen (2D Phase Portrait): Same crystal ball for two nodes at once (X across bottom, Y up side). "
            "Colored basins show which attractor wins from any starting pair."
        ),
    },
    {
        "title": "6. Core Bench Tabs & Pluggable Domain Spokes",
        "body": (
            "- Balance: Live exact-rational microscope on the selected node's numerator, denominator, and per-wire force balance.\n"
            "- Steer: Invert 1-step inputs u*, run exact sensitivity gradients, or synthesize minimal zero-collateral integer wire edits.\n"
            "- Strain & Rim: 3-phase Calm -> Strain -> Recovery spectroscopy, 6/11 reserve headroom curves, and latch-writer provenance.\n"
            "- Wire Recovery: Hide the wires behind a curtain and recover the hidden circuit via active/passive probes or forest tomography.\n"
            "- Systems Zoo: Compare 24 cross-domain systems across K* = 7 emergent morphologies and test cross-domain twins vs. wrong-medicine backfires.\n"
            "- Domain Switcher: Install spoke packages (theia-communities, theia-swarms, theia-silicon) to snap specialized drawers right onto this bench."
        ),
    },
]


SPOTLIGHT_TOUR_STEPS: list[dict[str, Any]] = [
    {
        "selector": "#layerNodes",
        "title": "1. A Single Node (Just One Dial)",
        "body": (
            "Start completely clean: just ONE circle (Z0). It holds a single level z from 0 (off) to 1 (full on). "
            "Right now its border is calm and dull at 0.000 because nothing is active."
        ),
    },
    {
        "selector": "#layerHandles",
        "title": "2. Turning a Node ON (Crossing Its Threshold)",
        "body": (
            "The faint dashed circle inside Z0 is its firing threshold (0.50). Drag the left gold slider (z) "
            "past 0.50 — watch the dull ring ignite bright warm orange with a second outer glow ring!"
        ),
    },
    {
        "selector": "#transportGroup",
        "title": "3. Stepping Time Forward (One Tick at a Time)",
        "body": (
            "Time moves in discrete ticks. Click Step — the tick display counts up, and because nothing is holding "
            "Z0 up yet, it naturally drains back to 0.000 and dims off."
        ),
    },
    {
        "selector": "#canvasBay",
        "title": "4. Connecting Nodes With a Green Push Wire (+1)",
        "body": (
            "Add a second node (Out) and ONE green arrow (+1) from Z0 to Out. A green arrow pushes activity forward. "
            "Scroll your mouse wheel over the x4 badge to make the wire stronger or weaker."
        ),
    },
    {
        "selector": "#layerHandles",
        "title": "5. Feeding an Outside Signal (u)",
        "body": (
            "The right orange slider (u) feeds a continuous outside signal into a node — like incoming customer demand, "
            "sunlight, or holding down a button from outside the system."
        ),
    },
    {
        "selector": "#canvasBay",
        "title": "6. Muting a Node With an Orange Brake (0 Shunt)",
        "body": (
            "An orange dashed T-bar (0) is a divisive brake: it never pulls a node negative. Instead it adds weight to "
            "the denominator, smoothly damping Out toward 0 even while Z0 keeps pushing."
        ),
    },
    {
        "selector": "#canvasBay",
        "title": "7. Memory & Noise Filtering (^2 Self-Loop)",
        "body": (
            "Looping a squared green wire (+x8^2) from Z0 back into itself creates clean memory: tiny 0.10 bumps fade "
            "to 0, while strong pushes above 0.24 lock ON at 0.76 even in complete darkness (u = 0)."
        ),
    },
    {
        "selector": ".crt-bay",
        "title": "8. The Two Bottom Screens (History & Next-Step Crystal Ball)",
        "body": (
            "Left screen tracks node history over time. Right screen shows where the selected node goes next — "
            "click anywhere on the Return Map or 2D Basin Portrait to test any starting point!"
        ),
    },
    {
        "selector": ".rack",
        "title": "9. Instrument Rack, Cross-Domain Zoo & Domain Spokes",
        "body": (
            "Inspect the live top-over-bottom fraction, test strain cliffs (Strain & Rim), recover hidden wires behind a curtain "
            "(Wire Recovery), compare 24 real-world systems side-by-side (Systems Zoo), or switch domain spokes."
        ),
    },
]


PRESET_GUIDES: dict[str, dict[str, Any]] = {
    "memory_latch_tipping": {
        "headline": "A Single Self-Wired Switch: Memory, Tipping Points & Two Traps",
        "concept": (
            "A single dial (Z0) looped back into itself with a green x8 quadratic wire (z * z). "
            "Tiny nudges decay cleanly back to 0, but crossing the 0.2389 separatrix snaps Z0 ON to 0.7611 "
            "forever — even in complete darkness (u = 0)."
        ),
        "math_note": (
            "F(z) = (8g z^2) / (g_L + 8g z^2) has exact fixed points 0 (stable), z_- = 0.2389 (separatrix), "
            "and z_+ = 0.7611 (stable latch). Critical self-latch threshold is m_crit = 64/11."
        ),
        "theorems": [
            "r0_single_node_k2_exact_saddle_node_roots",
            "r0_positive_cone_single_node_erase_impossibility",
            "r0_kstep_hold_beats_one_step_pulse_canonical",
            "r0_even_order_rebound_trap",
            "msl2_canonical_six_elevenths_rim",
        ],
        "steps": [
            {
                "title": "1. Read the Tipping Point on the 1D Return Map",
                "detail": "Look at the bottom-right Return Map: solid green dots at 0.00 and 0.76, hollow yellow separatrix at 0.24.",
                "watch": "Click just left vs. just right of 0.24 on the return map to see opposite basins.",
                "action": {"z": ["0"], "u": ["0"], "crt_mode": "return", "pos_zoom": True, "tab": "eq"},
            },
            {
                "title": "2. Ignite With a Gentle Sustained Hold (5.23x Lower Peak)",
                "detail": "Hold u = 0.035 for 25 ticks — far weaker than the 1-step pulse threshold — until Z0 crosses 0.24 and locks at 0.76.",
                "watch": "Oscilloscope slowly climbs past 0.24, then accelerates and stays locked after u returns to 0.",
                "action": {"z": ["0"], "u": ["7/200"], "steps": 25, "clear_u_after": True, "crt_mode": "return", "pos_zoom": True},
            },
            {
                "title": "3. Non-Negative Erase Impossibility",
                "detail": "Ask Steer for a non-negative input u >= 0 to erase Z0 to 0. It proves infeasible without a 2nd brake node.",
                "watch": "Steer tab reports an exact infeasibility certificate.",
                "action": {"z": ["3/4"], "u": ["0"], "tab": "steer", "invert": {"target": 0, "z_target": "0", "nonnegative_only": True}},
            },
            {
                "title": "4. Even-Order Rebound Trap (u = -4 Backfires)",
                "detail": "Slamming u = -4 overshoots past -0.24; because z^2 is positive for negative z, letting go snaps Z0 right back to +0.76!",
                "watch": "Run u = -4 for 1 tick, then let go (u = 0) for 6 ticks.",
                "action": {"z": ["3/4"], "u": ["-4"], "steps": 1, "clear_u_after": True, "crt_mode": "return", "pos_zoom": False},
            },
        ],
    },
    "blinker_and_cubic_limit": {
        "headline": "Period-2 Blinker vs. The Single-Wire Cubic Memory Wall",
        "concept": (
            "Node 0 has a red (-1) self-wire and blinks at exact +/-7/11. Node 1 cubes itself (z^3) with x8 "
            "and always collapses (8 < 108/11). Node 2 combines 8 + 2 = 10 to break the cubic wall."
        ),
        "math_note": "For k = 3, max z^2(1-z) = 4/27 forces m >= 108/11 ~ 9.818.",
        "theorems": ["r0_single_node_k1_neg_period2_oscillator", "r0_single_node_k3_cubic_wall_no_latch_le8"],
        "steps": [
            {
                "title": "Run 12 Dark Ticks",
                "detail": "Watch Node 0 oscillate cleanly while Node 1 collapses to 0 and Node 2 holds 0.7173.",
                "watch": "Oscilloscope separates all three regimes in 12 ticks.",
                "action": {"z": ["1/2", "3/4", "3/4"], "u": ["0", "0", "0"], "steps": 12, "tab": "eq"},
            },
        ],
    },
    "brake_erase_and_read_disturb": {
        "headline": "Safe Non-Negative Shunt Erase & The 6/11 Read-Disturb Rim",
        "concept": (
            "A single pure orange shunt (sign = 0) erases a locked m = 8 latch cleanly under u >= 0 whenever "
            "denominator load crosses 6/11 (~0.5455). Quadratic back-load raises safe read headroom to sqrt(6/11) ~ 0.7385."
        ),
        "math_note": "Universal saddle-node headroom rim D_ext < m_s/4 - g_L/g = 6/11 at m_s = 8.",
        "theorems": ["r1_read_disturb_phase_boundary_and_quadratic_expansion", "msl2_canonical_six_elevenths_rim"],
        "steps": [
            {
                "title": "Test Safe Read vs. Over-Rim Shunt Erase",
                "detail": "Drive u_Action = 0.25 (Mem stays locked) vs. u_Erase = 1.2 (load > 6/11 collapses Mem cleanly to 0).",
                "watch": "Mem stays near 0.76 under safe read, then drops smoothly to 0 under shunt erase.",
                "action": {"z": ["3/4", "0", "0"], "u": ["0", "6/5", "0"], "steps": 6, "clear_u_after": True, "tab": "eq"},
            },
        ],
    },
    "signed_three_cycle_clock": {
        "headline": "Negative 3-Cycle Clock (-++) & Exact Hopf Damping Boundary",
        "concept": (
            "Three nodes in a signed loop with odd parity (-++) admit only 0 as a fixed point and spin as a "
            "Period-6 clock at r = 1. Lowering the Speed/Rate slider below r_Hopf = 40/97 (~0.4124) damps the clock."
        ),
        "math_note": "Unique zero equilibrium; discrete Hopf boundary at r_Hopf = 40/97 for m = 2.",
        "theorems": ["r2_negative_three_cycle_exact_period6_clock", "r6_leaky_neg_three_cycle_hopf_boundary"],
        "steps": [
            {
                "title": "Spin the Clock, Then Damp Below r = 0.41",
                "detail": "Run 24 ticks at r = 1.00 to see sustained oscillation, then lower the Rate slider below 0.41.",
                "watch": "Oscilloscope transitions from sustained Period-6 wave to damped convergence.",
                "action": {"z": ["1/2", "0", "0"], "u": ["0", "0", "0"], "steps": 24, "tab": "eq"},
            },
        ],
    },
    "shared_fanout_strain_budget": {
        "headline": "Conserved Fan-Out Budget: Why 4 Linear Consumers Collapse Memory",
        "concept": (
            "Four active linear consumers shunting back onto a single m = 8 latch exceed the universal 6/11 "
            "back-load ceiling and extinguish memory. Converting back-load shunts to quadratic (k, k) rescues the latch."
        ),
        "math_note": "B_tot = sum_k m_k z_k < 6/11 is sharp for m_s = 8.",
        "theorems": ["msl2_canonical_six_elevenths_rim"],
        "steps": [
            {
                "title": "Watch Linear Fan-Out Collapse Mem",
                "detail": "Run 15 ticks with all 4 consumers driven at u = 1/2: Mem drains past 6/11 and collapses.",
                "watch": "Inspect tab shows B_tot > 6/11 and headroom < 0.",
                "action": {"z": ["3/4", "0", "0", "0", "0"], "u": ["0", "1/2", "1/2", "1/2", "1/2"], "steps": 15, "tab": "eq"},
            },
        ],
    },
    "three_phase_ring_sequencer": {
        "headline": "Zero-Negative-Edge 3-Phase Ring Sequencer & Drift-Free Pause Brake",
        "concept": (
            "A 3-phase autonomous ring built strictly from non-negative push-and-brake wires (s in {0, +1}, zero red wires). "
            "Engaging BRAKE freezes the active phase indefinitely with 0 drift; releasing resumes seamlessly."
        ),
        "math_note": "Pure non-negative trailing-erase ring with zero-factor firewall protection.",
        "theorems": ["msl1_zero_factor_step_firewall", "msl3_positive_cone_relative_complement_bandpass"],
        "steps": [
            {
                "title": "Cycle Autonomously in the Dark, Then Pause With BRAKE",
                "detail": "Run 24 ticks at u = 0 to watch P0 -> P1 -> P2 handover; then set u_BRAKE = 4 to hold phase.",
                "watch": "Kirchhoff power lamp stays in pure 2-rail non-negative mode.",
                "action": {"z": ["3/4", "0", "0", "0", "0", "0", "0"], "u": ["0"] * 7, "steps": 24, "tab": "eq"},
            },
        ],
    },
    "blind_wire_recovery": {
        "headline": "Black-Box Non-Negative Tomography: Recover Every Hidden Wire Exactly",
        "concept": (
            "Because pure non-negative networks (s in {0, +1}) have zero (+1)+(-1) cancellation ambiguity, "
            "probing the circuit as an opaque black box recovers every single hyperedge and integer multiplicity with 0 residual."
        ),
        "math_note": "Unique non-negative identifiability vs. signed (+1)+(-1) cancellation ambiguity.",
        "theorems": ["ftm04_bipartite_sign_conjugation_m_matrix_positivity_and_bipartition_free_recovery"],
        "steps": [
            {
                "title": "Open Wire Recovery and Run Exact Reconstruction",
                "detail": "Switch to the Wire Recovery tab to mask the schematic behind the curtain and reconstruct every wire from scratch.",
                "watch": "Held-out exact residual reports 0/1 and 100% edge recovery.",
                "action": {"tab": "recovery"},
            },
        ],
    },
    "stress_recovery_mimic_vs_latch": {
        "headline": "3-Phase Strain Spectroscopy: Real Care Latch vs. Hollow Mimic vs. Weak-Brake Action Gap",
        "concept": (
            "Three non-negative circuits face identical routine cue and temporary strain. "
            "Context-clear (u -> 0) exposes the hollow mimic; preimage tubes expose the under-leveraged brake; "
            "only the supercritical Care latch sustains the safe detour without burning excess co-contraction."
        ),
        "math_note": "3-phase Calm -> Strain -> Recovery spectroscopy + 6/11 overload rim.",
        "theorems": ["msl2_canonical_six_elevenths_rim", "msl7_convex_relaxation_fixed_point_and_separatrix_invariance"],
        "steps": [
            {
                "title": "Open the Strain & Rim Tab and Sweep Calm -> Strain -> Recovery",
                "detail": "Run the 3-Phase Strain Test to compare Hollow_Mimic, WeakBrake_Act, and Care_Latch across all three phases.",
                "watch": "Hollow_Mimic drops to 0 on Clear while Care_Latch holds Safe_Detour.",
                "action": {"tab": "stress"},
            },
        ],
    },
    "morph_cross_domain_twins_cytokine_firesale": {
        "headline": "Cross-Domain Structural Twins: Cytokine Storm (Top) == Margin Fire-Sale (Bottom)",
        "concept": (
            "Two phenomena from completely different textbooks — an immune cytokine storm and a financial margin "
            "fire-sale spiral — compile to isomorphic non-negative hypergraphs and evolve with exact 0/1 drift."
        ),
        "math_note": "Permutation bisimulation GA ~= GB across all ticks.",
        "theorems": ["sm_cross_domain_structural_twin_all_time_trajectory_bisimulation", "ftm06_blind_forest_tomography_cycle_birth_alarm_and_morphology_capstone"],
        "steps": [
            {
                "title": "Step Both Twins Together & Open Systems Zoo",
                "detail": "Advance 8 ticks and compare top vs. bottom vital traces: exact 0/1 trajectory identity.",
                "watch": "Switch to the Systems Zoo tab to inspect all 24 models and K* = 7 morphologies.",
                "action": {"steps": 8, "tab": "morph"},
            },
        ],
    },
    "morph_wrong_medicine_open_vs_locked": {
        "headline": "Intra-Domain Split: Why Open-Exit Commons & Locked Firms Reject Each Other's Medicine",
        "concept": (
            "Both systems are called 'Organizations', yet Open-Exit Commons fails by silent maintainer departure "
            "(helped by load-splitting; ruined by coercive audits) while Locked Split-Ledger Firms fail by off-book drift."
        ),
        "math_note": "Exit permeability bifurcation & wrong-medicine iatrogenic backfire.",
        "theorems": [
            "sm_exit_permeability_open_hollowing_vs_locked_shadow_discrepancy",
            "sm_wrong_medicine_coercive_audit_collapses_open_community_vs_load_split",
        ],
        "steps": [
            {
                "title": "Compare Matched Repair vs. Wrong Medicine in Systems Zoo",
                "detail": "Step 8 ticks to watch the two failure signatures diverge, then compare repairs in the Zoo tab.",
                "watch": "Applying locked-firm coercive shunts pushes open-exit retention below the 4/11 floor.",
                "action": {"steps": 8, "tab": "morph"},
            },
        ],
    },
}


FINDINGS_ATLAS: list[dict[str, Any]] = [
    {
        "id": "F01_ZERO_FACTOR_FIREWALL",
        "category": "Core Law · Firewall",
        "title": "Multiplicative Zero-Factor Firewall & All-Time Capability Diode",
        "summary": "Zeroing a single gating factor annihilates every incoming conjunctive flux under arbitrary schedules and unbounded surges on all other ports.",
        "theorems": ["msl1_zero_factor_step_firewall"],
        "preset_id": "three_phase_ring_sequencer",
    },
    {
        "id": "F02_SIX_ELEVENTHS_RIM",
        "category": "Core Law · Tipping Rim",
        "title": "Universal 6/11 Quadratic Latch Headroom Rim",
        "summary": "Every supercritical m = 8 quadratic latch holds cleanly below external denominator load D_ext = 6/11 (~0.5455) and contracts strictly above it.",
        "theorems": ["msl2_canonical_six_elevenths_rim", "r1_read_disturb_phase_boundary_and_quadratic_expansion"],
        "preset_id": "brake_erase_and_read_disturb",
    },
    {
        "id": "F03_NONNEGATIVE_BANDPASS",
        "category": "Core Law · Divisive Brake",
        "title": "Zero-Negative-Weight Relative-Complement Bandpass (A and not B)",
        "summary": "Pure denominator brakes (s = 0) implement exact veto/bandpass gating without negative weights, eliminating 3-rail standing burn and negative overshoot.",
        "theorems": ["msl3_positive_cone_relative_complement_bandpass"],
        "preset_id": "context_conditional_branch",
    },
    {
        "id": "F04_WEBER_SCALE_INVARIANCE",
        "category": "Core Law · Scale Balance",
        "title": "Weber Ratiometric Scale-Invariance & O(1/M) Saturation Compression",
        "summary": "Co-scaling drive and denominator by c preserves ratios with exact O(1/c) convergence while compressing huge absolute shocks as O(1/M).",
        "theorems": ["msl4_weber_order_scale_invariance_and_compression", "sm_bounded_box_extensive_ceiling_and_high_amplitude_weber_compression"],
        "preset_id": "denominator_noise_shield",
    },
    {
        "id": "F05_QUORUM_DEGREE_WALL",
        "category": "Core Law · Quorums",
        "title": "Single-Hop Arity-3 Quorum Wall & Depth-ceil(log_3 K) Tree Rescue",
        "summary": "No degree-<=3 single-hop numerator vanishing on {0,1,2,3} can ignite at 4, whereas a gain-restored depth-ceil(log_3 K) relay tree certifies exact K-of-K quorums.",
        "theorems": ["sm_arity3_single_hop_four_way_quorum_polynomial_obstruction_and_tree_rescue"],
        "preset_id": "three_way_contrast_squaring",
    },
    {
        "id": "F06_EXACT_QUOTIENT_BISIMULATION",
        "category": "Core Law · Quotients & Twins",
        "title": "Zero-Leak Exact Quotients & Cross-Domain Structural Twins",
        "summary": "Equitable graph quotients and permutation-isomorphic cross-domain twins commute with arbitrary input words across all t >= 0 with exact Fraction(0) drift.",
        "theorems": ["sm_cross_domain_structural_twin_all_time_trajectory_bisimulation"],
        "preset_id": "morph_cross_domain_twins_cytokine_firesale",
    },
    {
        "id": "F07_TWO_TIMESCALE_HYSTERESIS",
        "category": "Core Law · Hysteresis",
        "title": "Fast-Masking Slow-Stock Collapse & Post-Stressor Hysteresis",
        "summary": "Fast consumer outputs stay green while slow foundation stock erodes; once stock falls below 4/11, merely removing the stressor fails to halt collapse.",
        "theorems": ["sm_two_timescale_slow_foundation_fast_masking_and_post_stressor_hysteresis"],
        "preset_id": "headroom_curve_and_friction_scar",
    },
    {
        "id": "F08_FOREST_TOMOGRAPHY_AND_K3_CURL",
        "category": "Tomography · Forest & Curl",
        "title": "Bipartition-Free Forest Tomography vs. Exact K3 Triangle Hodge-Curl Defect",
        "summary": "Scalar determinant probes (L, L_i, L_ij) reconstruct any diagonally dominant bipartite forest without knowing its 2-coloring, while a triangle K3 injects a unary-width-invariant 2*gamma_01*gamma_12*gamma_20 cycle-birth alarm.",
        "theorems": [
            "ftm02_k3_triangle_hodge_curl_defect_unary_shift_invariance_and_potential_obstruction",
            "ftm04_bipartite_sign_conjugation_m_matrix_positivity_and_bipartition_free_recovery",
            "ftm06_blind_forest_tomography_cycle_birth_alarm_and_morphology_capstone",
        ],
        "preset_id": "blind_wire_recovery",
    },
    {
        "id": "F09_PLATEAU_SHEAR_AND_DUAL_SCALE",
        "category": "Tomography · Multi-Scale",
        "title": "Two-Level Plateau Stopping, Exact m + min(a, b) Shear Wall & Two-Graph Energy Gap",
        "summary": "Consecutive-level plateau certifies finite-rank span and exponent bounds, while upper-triangular shears remain indistinguishable below height m + min(a, b) and shifted pairs halve variance with identical marginals.",
        "theorems": [
            "psg01_finite_tower_growth_decomposition_and_two_level_plateau_stopping_certificate",
            "psg02_exact_m_plus_min_ab_upper_triangular_gauge_shear_unidentifiability_wall",
            "psg05_two_graph_multiscale_energy_gap_camouflage_unmasking",
        ],
        "preset_id": "stress_recovery_mimic_vs_latch",
    },
    {
        "id": "F10_BOHR_COSH_AND_CHIRAL_PHASE",
        "category": "Tomography · Phase & Parity",
        "title": "Bohr Recurrence Dichotomy, Cosh Frequency Annihilators & Parity Gluing Wall",
        "summary": "Divergent reciprocal weights certify non-negative recurrence while convergent weights admit Cauchy-Schwarz negative counterexamples; parity splitting over Z misses (1, 0) unless 2 is invertible.",
        "theorems": [
            "bcc_01_banach_bohr_cone_positivity_dichotomy_and_s_lemma_bridge",
            "bcc_02_rademacher_cosh_positive_cone_annihilator_and_radau_bridge",
            "bcc_04_parity_idempotent_integral_gluing_obstruction_and_sheaf_bridge",
        ],
        "preset_id": "signed_three_cycle_clock",
    },
    {
        "id": "F11_WRONG_MEDICINE_REFUSAL",
        "category": "Morphology · Matched Repair",
        "title": "Morphology-Matched Repair & Iatrogenic Wrong-Medicine Refusal",
        "summary": "Interventions are certified by dynamical morphology rather than discipline labels: applying coercive audits to open-exit commons or fast stimulus to eroded slow stock accelerates collapse.",
        "theorems": [
            "sm_wrong_medicine_coercive_audit_collapses_open_community_vs_load_split",
            "sm_wrong_medicine_fast_stimulus_accelerates_slow_stock_collapse_vs_restoration",
        ],
        "preset_id": "morph_wrong_medicine_open_vs_locked",
    },
    {
        "id": "F12_EXPRESSIVE_BOUNDARIES",
        "category": "Morphology · Honest Limits",
        "title": "Mandatory Honest Limits of Pure Cost-and-Strain Circuits",
        "summary": "Deadzone tau > 0 prevents exact lossless symplectic reversibility without dual-rail/pumped lifting; 1D excitatory non-negative nodes forbid Period-2 oscillation; bounded boxes compress large shocks as O(1/M).",
        "theorems": [
            "sm_symplectic_reversible_flow_obstruction_deadzone_many_to_one_collapse",
            "sm_pure_excitatory_positive_cone_scalar_no_period_two_oscillation",
        ],
        "preset_id": "blinker_and_cubic_limit",
    },
]


def attach_guide(preset: dict[str, Any], extra_guides: Mapping[str, dict[str, Any]] | None = None) -> dict[str, Any]:
    """Attach matching plain-English field guide metadata to a preset dict (non-mutating copy)."""
    out = dict(preset)
    pid = str(out.get("id", ""))
    guide = PRESET_GUIDES.get(pid)
    if guide is None and extra_guides is not None:
        guide = extra_guides.get(pid)
    if guide is not None:
        out["guide"] = guide
    elif "guide" not in out:
        out["guide"] = {
            "headline": out.get("title", pid),
            "concept": out.get("law_summary", "Interactive THEIA circuit preset."),
            "math_note": out.get("law_summary", ""),
            "theorems": [],
            "steps": [],
        }
    return out


def merge_spoke_guides(spokes: Sequence[Any]) -> tuple[dict[str, dict[str, Any]], list[dict[str, Any]]]:
    """Collect extra preset guides and findings atlas rows from discovered spoke plugins."""
    extra_guides: dict[str, dict[str, Any]] = {}
    findings = list(FINDINGS_ATLAS)
    seen_finding_ids = {f["id"] for f in findings}
    for sp in spokes:
        try:
            gmap = sp.guides() or {}
        except Exception:
            continue
        for key, val in gmap.items():
            if key == "__findings__" and isinstance(val, list):
                for item in val:
                    if isinstance(item, dict) and item.get("id") not in seen_finding_ids:
                        findings.append(item)
                        seen_finding_ids.add(item.get("id"))
            elif isinstance(val, dict):
                extra_guides[str(key)] = val
    return extra_guides, findings
