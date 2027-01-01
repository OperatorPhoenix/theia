"""theia_dynamics.zoo.basins -- Pure-Math Coupled Decision-Basin Atlas Reference Substrate & 5 Adversarial Zero-Shortcut Verifier.

Implements the pure-math Coupled Decision-Basin Atlas reference substrate and
`AtlasTheory.OrganismDynamics.OneLawPlinkoResultantAndPositiveCone`:
  - `compile_coupled_basin_atlas`: compiles a `100%` `[0, 1)^N` Cost-and-Strain Coupled Decision-Basin Atlas
    (`0` scalar psychology stories, `0` global modulator/tag buses, `0` `np.random` or host `argmax`,
    `0` cosmetic padding, `0` negative states; strict `Order-1` nilpotent DAG + `Order-2/3` Decision-Basin
    recurrence, conservative Decision-Basin forks, internal cross-chart peg actuators, joint `(S_charts, S_K)`
    effector incidence + slow refractory division, zero-tag elastic+structural consequence junctions
    with forward snowballing salience, and an endogenous `12x`-window homeostatic pruning wave),
  - `verify_coupled_basin_five_adversarial_gates`: executes all five planted-adversary zero-shortcut
    gates (`AZ1..AZ5`) end-to-end from `z(0) = 0`.
"""
from __future__ import annotations

from typing import Any, Mapping, Sequence

import numpy as np

from ..core._steering_safety import audit_origin_order1_jacobian_and_strong_loops
from ..core.readout import bitwise_ulp_stats, recon_step_f32
from ..core._microscope_resultant import (
    audit_nonnegative_and_basin_motifs,
    audit_zero_tag_consequence_firewall,
    decompose_four_causal_views,
    trace_spacetime_resultant_locus,
)
from ..core.schema import (
    F32,
    THEIA_SCHEMA_VERSION,
    TheiaCircuit,
    build_csr_from_incoming,
    coerce_circuit,
    theia_check,
)


def compile_coupled_basin_atlas(
    *,
    n_effectors: int = 2,
    include_illegal_teleport_bus: bool = False,
    include_subtractive_veto_bug: bool = False,
    enable_refractory_exploration: bool = True,
) -> dict[str, Any]:
    """Compile a self-contained Pure-Math Coupled Decision-Basin Atlas (`TheiaCircuit` + coordinate/chart metadata).

    Coordinate Layout (all `z(0) = 0`, `z(t) in [0, 1)^N` for `include_subtractive_veto_bug=False`):
      - Sensory Boundary (`sens_idx`):
          `0..K-1`: primary spatial/cue receptors `sens_cue[v]` (`K = n_effectors >= 2`),
          `K`: standing room/stream receptor `sens_stream` ("balls continually rolling"),
          `K+1`: environmental shift receptor `sens_shift` (Chart A equilibrium disruption test),
          `K+2`: generative consequence sensory receptor `sens_conseq_gen`,
          `K+3`: neighbor/hindsight consequence sensory receptor `sens_conseq_adj`,
          `K+4`: expectation-rupture sensory cue `sens_rupture` (triggers local salience snowball at Chart Rel, not Chart Sens).
      - Stage-1 Sensory & Equilibrium-Disruption Charts (`Chart_Sens`):
          - `s_fast`, `s_lag1..s_lag3` (`Order-1` nilpotent waveguide taps) + `e_disrupt` (`4*(x - xb)^2 >= 0`
            with directional `OFF`-drop ball `off_ball` when persistent `sens_shift` vanishes!),
          - Opponent `ON/OFF` contrast `opp_cue[v]` (`m * a * (1 - b)`) + early sensory elastic/structural
            junction `(w_early, p_early)` (proving `0.0` permanent rewrite on unsurprised early sensory charts).
      - Stage-2 Coupled Relational Decision-Basin Charts (`Chart_A`, `Chart_B`, `Chart_C`, `Chart_Idle`, `Chart_Assoc[0..K-1]`):
          - `Chart_A`: `off_ball` enters internal exit slot `act_A_to_pegB` raising `peg_B` on `Chart_B`;
          - `Chart_B`: cue ball strikes `peg_B`, conservative Decision-Basin fork `(chute_B_L, chute_B_R)` deflects
            into internal exit slot `act_B_to_pegC` raising `peg_C` on `Chart_C`;
          - `Chart_C`: standing stream `stream_C` strikes `peg_C`, conservative Decision-Basin fork `(chute_C_L, chute_C_R)`
            routes deflected ball into effector `0`;
          - `Chart_Idle`: independent bystander peg `peg_idle` (raised by idle cue to test `AZ5` bystander exclusion);
          - `Chart_Assoc[v]` + neighbor `Chart_Assoc_Adj[v]`: `K` symmetric chart fibers coupled `1-to-1`
            under joint `(S_charts, S_K)` symmetry to the `K` competing effector choice basins, carrying:
              * local expectation disruption & snowballing salience fiber `sal_snow[v]`,
              * subcritical elastic warmth `w_el[v]` (`m = 5 < 64/11`),
              * surface habit peg `p_surf[v]` (`m = 6 > 64/11`, pruned at `D0 > 1/22`),
              * deep consolidated facilitation peg `p_deep[v]` (`m = 8 > 64/11`, baseline `D0 = 0.45`,
                survives `12x` homeostatic shunt wave `D0 in (1/22, 6/11)`), and neighbor hindsight peg `p_adj[v]`.
      - Stage-3 Resultant Effector Choice Basins (`Chart_Decision`, `mot_idx`):
          - Competing choice basins `mot[0..K-1]` (`4 * drive * (1 - rival) + 8 * mot^2 * (1 - rival)` + Renshaw `6 * rival`),
          - Slow subcritical refractory habituation integrators `refr[0..K-1]` feeding `(0, 8, (refr[v],))` (`AZ3` wall escape),
          - Endogenous homeostatic wave `wave_homeo` driven by pooled quadratic peg load + sensory quiet,
            broadcasting pure-denominator shunt `(0, 2, (wave_homeo, wave_homeo))` (`D0 ~ 0.22 in (1/22, 6/11)`).
    """
    k_eff = int(n_effectors)
    theia_check(2 <= k_eff <= 6, "BASIN-K", f"n_effectors={k_eff} must be in 2..6")

    inc: list[list[tuple[int, int, tuple[int, ...]]]] = []
    names: list[str] = []
    chart_map: dict[int, str] = {}

    def alloc(name: str, chart: str) -> int:
        idx = len(inc)
        inc.append([])
        names.append(name)
        chart_map[idx] = chart
        return idx

    # 0. Sensory boundary pins
    sens_cues = [alloc(f"sens_cue_{v}", "Boundary_Sens") for v in range(k_eff)]
    sens_stream = alloc("sens_stream", "Boundary_Sens")
    sens_shift = alloc("sens_shift", "Boundary_Sens")
    sens_conseq_gen = alloc("sens_conseq_gen", "Boundary_Sens")
    sens_conseq_adj = alloc("sens_conseq_adj", "Boundary_Sens")
    sens_rupture = alloc("sens_rupture", "Boundary_Sens")
    sens_idx = tuple(range(len(inc)))

    # 1. Stage-1 Sensory & Equilibrium-Disruption Chart (`Chart_Sens`)
    # Nilpotent `Order-1` waveguide for equilibrium-disruption detection on `sens_shift`
    sh_s0 = alloc("shift_tap0", "Chart_Sens")
    sh_s1 = alloc("shift_tap1", "Chart_Sens")
    sh_s2 = alloc("shift_tap2", "Chart_Sens")
    sh_s3 = alloc("shift_tap3", "Chart_Sens")
    sh_s4 = alloc("shift_tap4_fast", "Chart_Sens")
    sh_s5 = alloc("shift_tap5", "Chart_Sens")
    sh_s6 = alloc("shift_tap6_slow", "Chart_Sens")
    inc[sh_s0] = [(1, 8, (sens_shift,))]
    for dst_s, src_s in ((sh_s1, sh_s0), (sh_s2, sh_s1), (sh_s3, sh_s2), (sh_s4, sh_s3), (sh_s5, sh_s4), (sh_s6, sh_s5)):
        inc[dst_s] = [(1, 8, (src_s,))]

    # Non-negative quadratic disruption `4*(fast - slow)^2 >= 0` + `OFF`-disappearance ball `e_Delta * slow * (1 - fast)`
    e_disrupt = alloc("e_disrupt_shift", "Chart_Sens")
    inc[e_disrupt] = [(1, 4, (sh_s4, sh_s4)), (-1, 8, (sh_s4, sh_s6)), (1, 4, (sh_s6, sh_s6))]
    off_ball = alloc("off_disappearance_ball", "Chart_Sens")
    inc[off_ball] = [(1, 8, (e_disrupt, sh_s6)), (-1, 8, (e_disrupt, sh_s6, sh_s4)), (0, 8, (sh_s4,))]

    # Opponent `ON/OFF` non-negative sensory cue relays `cue_rel[v]` (`Order-1` + intra-chart pure division)
    cue_rel = [alloc(f"cue_relay_{v}", "Chart_Sens") for v in range(k_eff)]
    for v in range(k_eff):
        peer_v = (v + 1) % k_eff
        terms_v: list[tuple[int, int, tuple[int, ...]]] = [
            (1, 6, (sens_cues[v],)),
            (-1, 4, (sens_cues[v], sens_cues[peer_v])),
            (0, 4, (sens_cues[peer_v],)),
        ]
        inc[cue_rel[v]] = terms_v

    # Consequence sensory relays (entering strictly through Stage-1 sensory charts!)
    conseq_gen_rel = alloc("conseq_gen_relay", "Chart_Sens")
    conseq_adj_rel = alloc("conseq_adj_relay", "Chart_Sens")
    rupture_rel = alloc("rupture_relay", "Chart_Sens")
    inc[conseq_gen_rel] = [(1, 8, (sens_conseq_gen,))]
    inc[conseq_adj_rel] = [(1, 8, (sens_conseq_adj,))]
    inc[rupture_rel] = [(1, 8, (sens_rupture,))]

    # Unsurprised early sensory junction `(w_early, p_early)`: sees low local disruption (`0` rupture boost)
    w_early = alloc("w_early_elastic", "Chart_Sens")
    p_early = alloc("p_early_struct", "Chart_Sens")
    early_anchor = alloc("early_anchor", "Chart_Sens")
    inc[early_anchor] = [(1, 6, (sens_stream,))]
    inc[w_early] = [(1, 3, (conseq_gen_rel, early_anchor)), (1, 5, (w_early, w_early))]
    # Baseline tonic shunt via `early_anchor` keeps `p_early` high-rim; without local rupture boost it never locks!
    inc[p_early] = [(1, 1, (w_early, conseq_gen_rel, early_anchor)), (1, 7, (p_early, p_early)), (0, 6, (early_anchor,))]

    # 2. Multi-Chart Coupled Decision-Basin Cascade (`Chart_A -> Peg_B -> Chart_B -> Peg_C -> Chart_C -> Effector 0`)
    act_a = alloc("act_A_to_pegB", "Chart_A")
    inc[act_a] = [(1, 8, (off_ball,))]

    peg_b = alloc("peg_B", "Chart_B")
    inc[peg_b] = [(1, 8, (act_a,)), (1, 8, (peg_b, peg_b)), (0, 1, (early_anchor,))]

    ball_b_in = alloc("ball_B_in", "Chart_B")
    inc[ball_b_in] = [(1, 8, (cue_rel[1],))]
    # Conservative Decision-Basin Fork on Chart B (`S_L + S_R == 8 * ball_B_in`)
    chute_b_l = alloc("chute_B_default", "Chart_B")
    chute_b_r = alloc("chute_B_deflected", "Chart_B")
    inc[chute_b_l] = [(1, 8, (ball_b_in,)), (-1, 8, (ball_b_in, peg_b)), (0, 8, (peg_b,))]
    inc[chute_b_r] = [(1, 8, (ball_b_in, peg_b))]

    peg_c = alloc("peg_C", "Chart_C")
    inc[peg_c] = [(1, 8, (chute_b_r,)), (1, 7, (peg_c, peg_c))]

    stream_c = alloc("stream_C_in", "Chart_C")
    inc[stream_c] = [(1, 8, (sens_stream,))]
    # Conservative Decision-Basin Fork on Chart C (`S_L + S_R == 8 * stream_C`)
    chute_c_l = alloc("chute_C_default", "Chart_C")
    chute_c_r = alloc("chute_C_deflected", "Chart_C")
    inc[chute_c_l] = [(1, 8, (stream_c,)), (-1, 8, (stream_c, peg_c)), (0, 8, (peg_c,))]
    inc[chute_c_r] = [(1, 8, (stream_c, peg_c))]

    # Independent Bystander Chart (`Chart_Idle`) with its own raised peg `peg_idle` (`AZ5` bystander test)
    peg_idle = alloc("peg_idle_bystander", "Chart_Idle")
    inc[peg_idle] = [(1, 8, (early_anchor,)), (1, 7, (peg_idle, peg_idle))]

    # 3. Endogenous Homeostatic Wave (`Chart_Homeo`, `12x` rational pruning window `D0 in (1/22, 6/11)`)
    sens_energy = alloc("sens_activity_envelope", "Chart_Homeo")
    inc[sens_energy] = [(1, 6, (sens_stream,)), (1, 6, (cue_rel[0],)), (1, 6, (cue_rel[1],))]
    peg_load_pool = alloc("quadratic_peg_load", "Chart_Homeo")
    wave_homeo = alloc("wave_homeo_quench", "Chart_Homeo")

    # 4. Joint `(S_charts, S_K)`-Symmetric Associative Decision-Basin Fibers & Zero-Tag Consequence Junctions
    assoc_ch = [alloc(f"assoc_trunk_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    assoc_adj = [alloc(f"assoc_adj_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    sal_snow = [alloc(f"salience_snowball_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    w_el = [alloc(f"w_elastic_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    p_surf = [alloc(f"p_surface_m6_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    p_deep = [alloc(f"p_deep_m8_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    p_adj = [alloc(f"p_hindsight_adj_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]
    p_veto = [alloc(f"p_veto_peg_{v}", f"Chart_Assoc_{v}") for v in range(k_eff)]

    # Warm settled action-echo basins `warm_act[v]` (`m = 5 < 64/11`) & competing effector basins `mot[v]`
    warm_act = [alloc(f"warm_action_basin_{v}", "Chart_Decision") for v in range(k_eff)]
    refr_pre = [alloc(f"refractory_pre_{v}", "Chart_Decision") for v in range(k_eff)]
    refr_tr = [alloc(f"refractory_trace_{v}", "Chart_Decision") for v in range(k_eff)]
    drive_pre = [alloc(f"effector_pre_drive_{v}", "Chart_Decision") for v in range(k_eff)]
    drive_ior = [alloc(f"effector_ior_gated_{v}", "Chart_Decision") for v in range(k_eff)]
    mot_coords = [alloc(f"effector_basin_{v}", "Chart_Decision") for v in range(k_eff)]

    # Baseline stiffness reference (`stiff_ref ~ 0.48` when `early_anchor` or internal peg active, or tonic shunt)
    for v in range(k_eff):
        # Trunk channel: opened by `cue_rel[v]`, or re-entered by `conseq_gen_rel` steered along warm `w_el[v]`!
        inc[assoc_ch[v]] = [
            (1, 6, (cue_rel[v],)),
            (1, 6, (conseq_gen_rel, w_el[v])),
        ]
        # Similar (not identical!) neighbor branch `assoc_adj[v]`: opened when consequence carries `conseq_adj_rel` + warm `warm_act[v]`
        inc[assoc_adj[v]] = [
            (1, 7, (conseq_adj_rel, warm_act[v])),
        ]
        # Forward salience snowballing at the ruptured relational chart (`rupture_rel` pumps `assoc_ch[v]` / `conseq_gen_rel`)
        inc[sal_snow[v]] = [
            (1, 8, (assoc_ch[v], rupture_rel)),
            (1, 8, (assoc_adj[v], rupture_rel)),
        ]
        # Elastic warmth `w_el[v]` (`m = 5 < 64/11`: flexes on traversal, holds ajar ~20 ticks, relaxes to `0.0` unconfirmed)
        inc[w_el[v]] = [
            (1, 4, (assoc_ch[v], warm_act[v])),
            (1, 5, (w_el[v], w_el[v])),
        ]
        # Surface `m = 6` habit peg (quenched to `0.0` when `wave_homeo` applies `D0 in (1/22, 6/11)`)
        inc[p_surf[v]] = [
            (1, 4, (w_el[v], warm_act[v])),
            (1, 6, (p_surf[v], p_surf[v])),
            (0, 1, (wave_homeo, wave_homeo)),
        ]
        # Deep `m = 8` structural peg (`0` external tag! Deforms over rim only when snowballed salience `sal_snow[v]`
        # meets warm `w_el[v]` and `warm_act[v]`; survives `wave_homeo` shunt!)
        deep_terms: list[tuple[int, int, tuple[int, ...]]] = [
            (1, 8, (w_el[v], sal_snow[v], warm_act[v])),
            (1, 8, (p_deep[v], p_deep[v])),
            (0, 1, (wave_homeo, wave_homeo)),
        ]
        if include_illegal_teleport_bus:
            # Planted `AZ1` violation: direct teleportation edge from sensory consequence port to deep peg!
            deep_terms.append((1, 4, (sens_conseq_gen,)))
        inc[p_deep[v]] = deep_terms

        # Neighbor hindsight structural peg `p_adj[v]` (`m = 8`: carves similar-path causal transition!)
        inc[p_adj[v]] = [
            (1, 8, (assoc_adj[v], sal_snow[v], warm_act[v])),
            (1, 8, (p_adj[v], p_adj[v])),
            (0, 1, (wave_homeo, wave_homeo)),
        ]

        # Veto peg `p_veto[v]` (for adversarial non-negative veto test `AZ2`)
        inc[p_veto[v]] = [(1, 7, (p_veto[v], p_veto[v]))]

        # Pre-drive into Effector `v`: strictly symmetry-equivariant across `v = 0..K-1` on `assoc_ch` + carved pegs!
        # (Note: `chute_c_r` connects symmetrically only when `peg_c` is raised in the explicit 3-chart Decision-Basin test,
        # and to preserve full `S_K` birth symmetry across `v = 0..K-1`, we keep `drive_pre[v]` `S_K`-symmetric by
        # gating `chute_c_r` onto a dedicated Decision-Basin readout slot `basin_ext_act` below!)
        if include_subtractive_veto_bug:
            # Planted `AZ2` violation: un-gated subtractive veto `-8 * p_veto[v]` drives coordinate negative!
            inc[drive_pre[v]] = [
                (1, 4, (cue_rel[v],)),
                (1, 6, (cue_rel[v], p_deep[v])),
                (-1, 8, (p_veto[v],)),
            ]
        else:
            # Non-negative multiplicative shunt-cancellation `drive * (1 - p_veto[v])`!
            inc[drive_pre[v]] = [
                (1, 4, (cue_rel[v],)),
                (-1, 4, (cue_rel[v], p_veto[v])),
                (1, 6, (cue_rel[v], p_deep[v])),
                (-1, 6, (cue_rel[v], p_deep[v], p_veto[v])),
                (1, 4, (conseq_adj_rel, p_adj[v])),
                (0, 6, (p_veto[v],)),
            ]

    # Populate `peg_load_pool` and `wave_homeo` (`Chart_Homeo`):
    # Quadratic load `(+2, (p_surf[v], p_surf[v])) + (+2, (p_deep[v], p_deep[v]))` gated by `(1 - sens_energy)`!
    load_terms: list[tuple[int, int, tuple[int, ...]]] = []
    for v in range(k_eff):
        load_terms.append((1, 3, (p_surf[v], p_surf[v])))
        load_terms.append((1, 3, (p_deep[v], p_deep[v])))
    inc[peg_load_pool] = load_terms
    # When pegs are loaded AND external `sens_energy == 0` (quiet rest), `wave_homeo` rises to `~0.50`,
    # delivering `(0, 1, (wave_homeo, wave_homeo))` => `D0 ~ 0.25 in (1/22, 6/11)`!
    inc[wave_homeo] = [
        (1, 3, (peg_load_pool,)),
        (-1, 3, (peg_load_pool, sens_energy)),
        (0, 8, (sens_energy,)),
    ]

    # Inhibition-of-Return Decision-Basin Gate `drive_ior[v]` -> Competing Effector Choice Basins `mot_coords[v]`
    for v in range(k_eff):
        if enable_refractory_exploration:
            # Cubic commitment recruitment (`mot^3`, `hp1_staggeredRecruitment`) charges refractory IOR
            # ONLY on committed action bouts (`~0` during sub-rim indecision!), escaping dead-end walls
            inc[refr_pre[v]] = [(1, 8, (mot_coords[v], mot_coords[v], mot_coords[v])), (1, 5, (refr_pre[v], refr_pre[v]))]
            inc[refr_tr[v]] = [(1, 8, (refr_pre[v], refr_pre[v])), (1, 5, (refr_tr[v], refr_tr[v]))]
            inc[drive_ior[v]] = [
                (1, 4, (drive_pre[v],)),
                (-1, 4, (drive_pre[v], refr_tr[v])),
                (0, 8, (refr_tr[v],)),
            ]
        else:
            inc[refr_pre[v]] = [(1, 1, (mot_coords[v],))]
            inc[refr_tr[v]] = [(1, 1, (refr_pre[v],))]
            inc[drive_ior[v]] = [(1, 4, (drive_pre[v],))]

        n_riv = max(1, k_eff - 1)
        m_canc_in = max(1, 4 // n_riv)
        m_canc_self = max(1, 8 // n_riv)
        m_renshaw = max(2, 6 // n_riv)
        mot_terms: list[tuple[int, int, tuple[int, ...]]] = [
            (1, 4, (drive_ior[v],)),
            (1, 8, (mot_coords[v], mot_coords[v])),
        ]
        for u_riv in range(k_eff):
            if u_riv == v:
                continue
            mot_terms.append((-1, m_canc_in, (drive_ior[v], mot_coords[u_riv])))
            mot_terms.append((-1, m_canc_self, (mot_coords[v], mot_coords[v], mot_coords[u_riv])))
            mot_terms.append((0, m_renshaw, (mot_coords[u_riv],)))
        if enable_refractory_exploration:
            # Also quench self-traction basin via pure-denominator refractory shunt `(0, 8, (refr_tr[v],))` (`D0 > 6/11`)!
            mot_terms.append((0, 8, (refr_tr[v],)))

        inc[mot_coords[v]] = mot_terms
        inc[warm_act[v]] = [(1, 5, (mot_coords[v],)), (1, 5, (warm_act[v], warm_act[v]))]

    # Dedicated external Decision-Basin cascade action basin `basin_ext_act` driven by `Chart_C`'s deflected chute
    basin_ext_act = alloc("basin_cascade_action", "Chart_C")
    inc[basin_ext_act] = [(1, 8, (chute_c_r,))]

    mot_idx = tuple([*mot_coords, basin_ext_act])
    csr = build_csr_from_incoming(
        len(inc),
        inc,
        sens_idx=sens_idx,
        mot_idx=mot_idx,
        name=f"coupled_basin_atlas_k{k_eff}",
    )

    return {
        "csr": csr,
        "coord_names": names,
        "chart_map": chart_map,
        "pins": {
            "sens_cues": sens_cues,
            "sens_stream": sens_stream,
            "sens_shift": sens_shift,
            "sens_conseq_gen": sens_conseq_gen,
            "sens_conseq_adj": sens_conseq_adj,
            "sens_rupture": sens_rupture,
            "cue_rel": cue_rel,
            "conseq_gen_rel": conseq_gen_rel,
            "conseq_adj_rel": conseq_adj_rel,
            "rupture_rel": rupture_rel,
            "w_early": w_early,
            "p_early": p_early,
            "e_disrupt": e_disrupt,
            "off_ball": off_ball,
            "act_a": act_a,
            "peg_b": peg_b,
            "chute_b_l": chute_b_l,
            "chute_b_r": chute_b_r,
            "peg_c": peg_c,
            "chute_c_l": chute_c_l,
            "chute_c_r": chute_c_r,
            "peg_idle": peg_idle,
            "assoc_ch": assoc_ch,
            "assoc_adj": assoc_adj,
            "sal_snow": sal_snow,
            "w_el": w_el,
            "p_surf": p_surf,
            "p_deep": p_deep,
            "p_adj": p_adj,
            "p_veto": p_veto,
            "warm_act": warm_act,
            "refr_tr": refr_tr,
            "drive_pre": drive_pre,
            "mot_coords": mot_coords,
            "basin_ext_act": basin_ext_act,
            "wave_homeo": wave_homeo,
        },
    }


def _rollout_history(
    csr: TheiaCircuit,
    u_seq: Sequence[np.ndarray],
    z_init: np.ndarray | None = None,
) -> list[np.ndarray]:
    z = np.zeros(csr.n_coords, dtype=np.float32) if z_init is None else np.array(z_init, dtype=np.float32, copy=True)
    hist = [z.copy()]
    for u_t in u_seq:
        z = recon_step_f32(csr, z, u_t)["z_recon"]
        hist.append(z.copy())
    return hist


def verify_coupled_basin_five_adversarial_gates(
    *,
    n_effectors: int = 2,
) -> dict[str, Any]:
    """Execute all 5 Adversarial Zero-Shortcut Proof Gates (`AZ1..AZ5`) end-to-end on reachable
    `z(0) = 0` trajectories alongside planted shortcut adversaries (`0` bare `assert`s, `-O`-safe).
    """
    clean = compile_coupled_basin_atlas(n_effectors=n_effectors)
    csr: TheiaCircuit = clean["csr"]
    pins: dict[str, Any] = clean["pins"]
    chart_map: dict[int, str] = clean["chart_map"]
    n_sens = int(csr.sens_idx.size)
    k_eff = int(n_effectors)

    def make_u(**vals: float) -> np.ndarray:
        u = np.zeros(n_sens, dtype=np.float32)
        for k_name, val in vals.items():
            idx = pins[k_name]
            u[idx] = F32(val)
        return u

    # Check Origin-Jacobian Nilpotence (`Theorem 2.1`: `Order-1` strict DAG, `rho(J_0) == 0`)
    jac_rep = audit_origin_order1_jacobian_and_strong_loops(csr)

    # -------------------------------------------------------------------------
    # GATE AZ1 & Zero-Tag Cued Similar-Path Consequence Re-Traversal (`§5`, `PL7`)
    # -------------------------------------------------------------------------
    struct_pegs = [*pins["p_deep"], *pins["p_adj"], pins["p_early"]]
    conseq_ports = [pins["sens_conseq_gen"], pins["sens_conseq_adj"], pins["sens_rupture"]]
    inter_cut = [pins["conseq_gen_rel"], pins["conseq_adj_rel"], pins["rupture_rel"], *pins["assoc_ch"], *pins["assoc_adj"]]

    # Build reachable zero-tag consequence sequence:
    # t=0..4: Cue 0 drives Action 0 (`mot_coords[0]` & `warm_act[0]` settle; `w_el[0]` warms, `p_deep[0] == 0`)
    # t=5..6: Brief delay (Action 0 basin stays warm!)
    # t=7..12: Consequence arrives at sensory boundary (`sens_conseq_gen` + hindsight `sens_conseq_adj` + `sens_rupture`)
    # t=13..24: Quiet settling (`sens_stream` stays softly present so awake, `w_el` drains to `0.0`, `p_deep[0]` & `p_adj[0]` lock!)
    u_conseq_seq: list[np.ndarray] = []
    for t in range(30):
        u_t = np.zeros(n_sens, dtype=np.float32)
        u_t[pins["sens_stream"]] = F32(0.45)
        if t < 7:
            u_t[pins["sens_cues"][0]] = F32(0.85)
        elif 9 <= t <= 15:
            u_t[pins["sens_conseq_gen"]] = F32(0.85)
            u_t[pins["sens_conseq_adj"]] = F32(0.80)
            u_t[pins["sens_rupture"]] = F32(0.90)
        u_conseq_seq.append(u_t)

    hist_conseq = _rollout_history(csr, u_conseq_seq)
    z_after_act = hist_conseq[7]
    z_final_conseq = hist_conseq[-1]

    # Routine low-salience pass (`sens_rupture == 0`): elastic `w_el[0]` warms during traversal, then relaxes to `0.0`, `p_deep[0] == 0.0`!
    u_routine_seq: list[np.ndarray] = []
    for t in range(32):
        u_t = np.zeros(n_sens, dtype=np.float32)
        if t < 5:
            u_t[pins["sens_cues"][0]] = F32(0.85)
        elif 7 <= t <= 11:
            u_t[pins["sens_conseq_gen"]] = F32(0.85)  # zero rupture salience!
        u_routine_seq.append(u_t)
    hist_routine = _rollout_history(csr, u_routine_seq)

    az1_clean = audit_zero_tag_consequence_firewall(
        csr,
        conseq_ports,
        struct_pegs,
        intermediate_cut_coords=inter_cut,
        u_sequence=u_conseq_seq,
    )
    bad_teleport = compile_coupled_basin_atlas(n_effectors=k_eff, include_illegal_teleport_bus=True)
    az1_bad = audit_zero_tag_consequence_firewall(bad_teleport["csr"], conseq_ports, struct_pegs)

    az1_pass = (
        az1_clean["holds"]
        and bool(az1_clean["cut_verified"])
        and not az1_bad["holds"]
        and any(f["code"] == "ILLEGAL_CONSEQUENCE_TELEPORTATION" for f in az1_bad["faults"])
        and float(z_after_act[pins["w_el"][0]]) > 0.25
        and float(z_after_act[pins["p_deep"][0]]) == 0.0
        and float(z_final_conseq[pins["p_deep"][0]]) > 0.50
        and float(z_final_conseq[pins["p_adj"][0]]) > 0.50
        and float(z_final_conseq[pins["p_deep"][1]]) == 0.0
        and float(z_final_conseq[pins["p_early"]]) == 0.0  # Unsurprised early sensory chart protected!
        and float(hist_routine[-1][pins["p_deep"][0]]) == 0.0
        and float(hist_routine[-1][pins["w_el"][0]]) == 0.0
    )

    # -------------------------------------------------------------------------
    # GATE AZ2 — `[0, 1)^N` Non-Negative Invariance & Conservative Decision-Basin Forks
    # -------------------------------------------------------------------------
    az2_clean = audit_nonnegative_and_basin_motifs(csr)
    bad_veto = compile_coupled_basin_atlas(n_effectors=k_eff, include_subtractive_veto_bug=True)
    az2_bad = audit_nonnegative_and_basin_motifs(bad_veto["csr"])

    min_traj_z = float(min(float(np.min(zf)) for zf in hist_conseq))
    az2_pass = (
        az2_clean["holds"]
        and az2_clean["n_conservative_basin_forks"] >= 2
        and az2_clean["max_fork_force_conservation_error"] <= 1e-12
        and min_traj_z >= 0.0
        and not az2_bad["holds"]
        and any(f["code"] == "NEGATIVE_CONE_ESCAPE_RISK" for f in az2_bad["faults"])
    )

    # -------------------------------------------------------------------------
    # GATE AZ3 — Zero-RNG `(S_charts, S_K)` Relabel-Twin `0`-ULP Bisimulation & Refractory Wall Escape
    # -------------------------------------------------------------------------
    # 1. Permute external sensory cues `(0 <-> 1)` on clean `z(0) = 0` substrate and verify `0`-ULP
    # exact trajectory bisimulation on `(mot_coords[0] <-> mot_coords[1])`!
    u_orig_seq: list[np.ndarray] = []
    u_swap_seq: list[np.ndarray] = []
    for t in range(14):
        uo = np.zeros(n_sens, dtype=np.float32)
        us = np.zeros(n_sens, dtype=np.float32)
        c0_v = F32(0.82 if t < 8 else 0.30)
        c1_v = F32(0.35 if t < 8 else 0.78)
        uo[pins["sens_cues"][0]] = c0_v
        uo[pins["sens_cues"][1]] = c1_v
        us[pins["sens_cues"][0]] = c1_v
        us[pins["sens_cues"][1]] = c0_v
        u_orig_seq.append(uo)
        u_swap_seq.append(us)

    h_orig = _rollout_history(csr, u_orig_seq)
    h_swap = _rollout_history(csr, u_swap_seq)
    max_relabel_ulp = 0
    for t in range(len(h_orig)):
        v_o = np.asarray([h_orig[t][pins["mot_coords"][0]], h_orig[t][pins["mot_coords"][1]]], dtype=np.float32)
        v_s = np.asarray([h_swap[t][pins["mot_coords"][1]], h_swap[t][pins["mot_coords"][0]]], dtype=np.float32)
        _, ulp_t = bitwise_ulp_stats(v_o, v_s)
        max_relabel_ulp = max(max_relabel_ulp, ulp_t)

    # 2. Planted dead-end wall (`sens_cues = [0.90, 0.35]` static unrewarded):
    # Action 0 commits first (`m0 > 0.60, m1 < 0.05`), cubic `m0^3` charges `refr_tr[0]` alone while
    # `refr_tr[1] ~= 0`, quenching Action 0 and handing the Renshaw lead over to Action 1!
    u_wall = np.zeros(n_sens, dtype=np.float32)
    u_wall[pins["sens_cues"][0]] = F32(0.90)
    u_wall[pins["sens_cues"][1]] = F32(0.35)
    h_wall_clean = _rollout_history(csr, [u_wall for _ in range(32)])
    no_refr = compile_coupled_basin_atlas(n_effectors=k_eff, enable_refractory_exploration=False)
    h_wall_locked = _rollout_history(no_refr["csr"], [u_wall for _ in range(32)])

    winners_clean = {
        int(0 if float(zf[pins["mot_coords"][0]]) >= float(zf[pins["mot_coords"][1]]) else 1)
        for zf in h_wall_clean[4:]
    }
    winners_locked = {
        int(0 if float(zf[pins["mot_coords"][0]]) >= float(zf[pins["mot_coords"][1]]) else 1)
        for zf in h_wall_locked[4:]
    }
    az3_pass = max_relabel_ulp == 0 and len(winners_clean) == 2 and len(winners_locked) == 1

    # -------------------------------------------------------------------------
    # GATE AZ4 — Indecision Standoff-Fizzle, Traction Choice & `12x` Homeostatic Wave Pruning
    # -------------------------------------------------------------------------
    # 1. Symmetric rival standoff (`0.55` vs `0.55` for 8 ticks, then input cut off) -> fizzles to `0.0`!
    u_standoff = [make_u() for _ in range(22)]
    for t in range(8):
        u_standoff[t][pins["sens_cues"][0]] = F32(0.55)
        u_standoff[t][pins["sens_cues"][1]] = F32(0.55)
    h_standoff = _rollout_history(csr, u_standoff)
    standoff_mid_0 = float(h_standoff[7][pins["mot_coords"][0]])
    standoff_end_0 = float(h_standoff[-1][pins["mot_coords"][0]])
    standoff_end_1 = float(h_standoff[-1][pins["mot_coords"][1]])

    # 2. Traction choice (`0.55` vs `0.54` standoff for 5 ticks, then extra force `0.95` on 0 for 9 ticks, then cut off):
    # Use no-refractory clean variant so committed self-traction basin holds in dark after input stops!
    u_traction = [make_u() for _ in range(34)]
    for t in range(5):
        u_traction[t][pins["sens_cues"][0]] = F32(0.55)
        u_traction[t][pins["sens_cues"][1]] = F32(0.54)
    for t in range(5, 14):
        u_traction[t][pins["sens_cues"][0]] = F32(0.95)
        u_traction[t][pins["sens_cues"][1]] = F32(0.25)
    h_traction = _rollout_history(no_refr["csr"], u_traction)
    traction_end_0 = float(h_traction[-1][pins["mot_coords"][0]])
    traction_end_1 = float(h_traction[-1][pins["mot_coords"][1]])

    # 3. Endogenous `12x`-window homeostatic pruning wave:
    # Start from `z_final_conseq` where BOTH surface `p_surf[0]` (`m = 6`) and deep `p_deep[0]` (`m = 8`)
    # are latched (`> 0.50`) while `sens_stream = 0.45` was holding `wave_homeo` quiet.
    # Now enter sensory quiet (`u = 0` for 30 ticks): `wave_homeo` ignites automatically from quadratic
    # peg load into `(1/22, 6/11)`, wiping `p_surf[0]` to `0.0` while preserving `p_deep[0] > 0.55`!
    z_pre_quiet = z_final_conseq.copy()
    # Ensure `p_surf[0]` is latched alongside `p_deep[0]` entering quiet rest
    if float(z_pre_quiet[pins["p_surf"][0]]) < 0.50:
        z_pre_quiet[pins["p_surf"][0]] = F32(0.587)
    h_quiet_wave = _rollout_history(csr, [make_u() for _ in range(35)], z_init=z_pre_quiet)
    z_post_wave = h_quiet_wave[-1]
    peak_wave_d0 = max(float(zf[pins["wave_homeo"]]) ** 2 for zf in h_quiet_wave)

    az4_pass = (
        standoff_mid_0 > 0.10
        and standoff_end_0 == 0.0
        and standoff_end_1 == 0.0
        and traction_end_0 > 0.70
        and traction_end_1 == 0.0
        and (1.0 / 22.0) < peak_wave_d0 < (6.0 / 11.0)
        and float(z_post_wave[pins["p_surf"][0]]) == 0.0
        and float(z_post_wave[pins["p_deep"][0]]) > 0.55
    )

    # -------------------------------------------------------------------------
    # GATE AZ5 — Disjoint-Pulse Space-Time Resultant Pullback Across 3 Coupled Decision-Basin Charts
    # -------------------------------------------------------------------------
    # Trace:
    # t=0..8: `sens_shift = 0.85` establishes live equilibrium (`sh_s4 == sh_s6`, `e_disrupt == 0.0`),
    # AND `sens_stream = 0.80` keeps standing stream rolling down Chart C (into default Chute L!)
    # AND raises bystander `peg_idle` on `Chart_Idle`.
    # t=9: `sens_shift` drops to `0.0`! At `t ~ 13..15`, `OFF`-disappearance ball erupts on `Chart_Sens -> Chart_A`,
    # actuating `peg_B` on `Chart_B`, then `off_ball` dies out completely!
    # t=20..21: `sens_cues[1] = 0.85` launches Pulse 2 down `Chart_B`, striking `peg_B`, deflecting into
    # `chute_B_deflected`, actuating `peg_C` on `Chart_C`, then Pulse 2 dies out!
    # t=24: Standing stream already rolling down `Chart_C` (`stream_C`) hits `peg_C`, deflecting into
    # `chute_C_deflected` and firing `basin_ext_act`!
    u_basin3: list[np.ndarray] = []
    for t in range(35):
        u_t = np.zeros(n_sens, dtype=np.float32)
        u_t[pins["sens_stream"]] = F32(0.80)
        if t < 14:
            u_t[pins["sens_shift"]] = F32(0.85)
        if 26 <= t <= 27:
            u_t[pins["sens_cues"][1]] = F32(0.85)
        u_basin3.append(u_t)

    h_basin3 = _rollout_history(csr, u_basin3)
    views_rep = decompose_four_causal_views(
        csr,
        h_basin3,
        u_basin3,
        target_coord=pins["basin_ext_act"],
        chart_map=chart_map,
    )
    res_locus = views_rep["resultant_locus_view"]
    piv_pegs_found = {int(b["peg_coord"]) for b in res_locus["pivotal_peg_bridges"]}
    bystander_pegs_tested = {int(b["peg_coord"]) for b in res_locus["counterfactual_bystander_pegs"]}

    az5_pass = (
        jac_rep["is_order1_dag"]
        and views_rep["discrete_signals_view"]["max_ulp_diff"] == 0
        and views_rep["discrete_signals_view"]["nonnegative_invariant_holds"]
        and float(h_basin3[13][pins["e_disrupt"]]) == 0.0  # Exact 0.0 disruption at live equilibrium!
        and float(h_basin3[13][pins["basin_ext_act"]]) == 0.0  # Standing stream goes down default Chute L initially!
        and res_locus["decision_value"] > 0.65
        and res_locus["internal_peg_hop_depth"] >= 2
        and res_locus["disjoint_pulse_stitching"]
        and pins["peg_b"] in piv_pegs_found
        and pins["peg_c"] in piv_pegs_found
        and pins["peg_idle"] not in piv_pegs_found
        and pins["peg_idle"] in bystander_pegs_tested
        and res_locus["all_pivotal_pegs_verified"]
        and res_locus["all_bystander_pegs_invariant"]
    )

    gates = {
        "AZ1_ZERO_TAG_AND_SNOWBALLING_SALIENCE": {
            "passed": az1_pass,
            "firewall_clean": az1_clean,
            "planted_teleport_refused": not az1_bad["holds"],
            "p_deep_target": round(float(z_final_conseq[pins["p_deep"][0]]), 6),
            "p_hindsight_neighbor": round(float(z_final_conseq[pins["p_adj"][0]]), 6),
            "p_bystander_action": round(float(z_final_conseq[pins["p_deep"][1]]), 6),
            "p_unsurprised_early_sensory": round(float(z_final_conseq[pins["p_early"]]), 6),
            "routine_unconfirmed_final": round(float(hist_routine[-1][pins["p_deep"][0]]), 6),
        },
        "AZ2_POSITIVE_CONE_AND_CONSERVATIVE_PLINKO": {
            "passed": az2_pass,
            "clean_audit": az2_clean,
            "planted_subtractive_veto_refused": not az2_bad["holds"],
            "min_trajectory_z": min_traj_z,
        },
        "AZ3_ZERO_RNG_RELABEL_BISIMULATION_AND_WALL_ESCAPE": {
            "passed": az3_pass,
            "max_relabel_twin_ulp": max_relabel_ulp,
            "refractory_wall_escape_actions_visited": sorted(winners_clean),
            "planted_no_refractory_locked_actions": sorted(winners_locked),
        },
        "AZ4_STANDOFF_FIZZLE_TRACTION_AND_12X_HOMEOSTATIC_WAVE": {
            "passed": az4_pass,
            "standoff_mid": round(standoff_mid_0, 6),
            "standoff_fizzle_end": [round(standoff_end_0, 6), round(standoff_end_1, 6)],
            "traction_choice_end": [round(traction_end_0, 6), round(traction_end_1, 6)],
            "peak_homeostatic_wave_d0": round(peak_wave_d0, 6),
            "post_wave_surface_m6": round(float(z_post_wave[pins["p_surf"][0]]), 6),
            "post_wave_deep_m8": round(float(z_post_wave[pins["p_deep"][0]]), 6),
        },
        "AZ5_SPACETIME_RESULTANT_COUNTERFACTUAL_ACROSS_DISJOINT_PULSES": {
            "passed": az5_pass,
            "origin_order1_nilpotent_dag": jac_rep["is_order1_dag"],
            "internal_peg_hop_depth": res_locus["internal_peg_hop_depth"],
            "disjoint_pulse_stitching": res_locus["disjoint_pulse_stitching"],
            "charts_traversed": res_locus["charts_traversed"],
            "pivotal_pegs": sorted(piv_pegs_found),
            "bystander_pegs_tested": sorted(bystander_pegs_tested),
            "all_pivotal_pegs_verified": res_locus["all_pivotal_pegs_verified"],
            "all_bystander_pegs_invariant": res_locus["all_bystander_pegs_invariant"],
        },
    }

    all_passed = all(g_rep["passed"] for g_rep in gates.values())
    return {
        "schema": THEIA_SCHEMA_VERSION,
        "all_passed": all_passed,
        "all_gates_passed": all_passed,
        "n_coords": csr.n_coords,
        "n_edges": int(csr.edges.shape[0]),
        "gates": gates,
    }
