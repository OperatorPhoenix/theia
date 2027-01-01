"""theia_dynamics.zoo.systems -- 24-System Cross-Domain Representation Zoo, `Physics` Plans & Micro-Witnesses.

Houses all 24 domain-verified `TheiaCircuit` systems spanning 14 scientific disciplines (exact `Fraction`
and IEEE-754 `float32` multi-rate / conserved-simplex evaluation), `compile_zoo_physics_plan` returning
a `theia.core.physics.Physics` execution plan, `O_E / O_L` energy-rigidity witnesses, and `ONE_LAW_GUIDE`
minimal-inference & Weber-contrast micro-witnesses.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

import numpy as np

from ..core.physics import Physics
from ..core.readout import recon_step_exact, recon_step_f32, noise_deadzone_exact
from ..core.schema import (
    F32,
    GL_EXACT,
    GL_F32,
    G_EXACT,
    G_F32,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    TAU_F32,
    TheiaRefusal,
    build_csr_from_incoming,
    coerce_exact_fraction,
    csr_to_exact_incoming,
    decode_edge_meta,
    edge_factors,
    format_exact_fraction,
    term_exact,
    theia_check,
)


DIVISIVE_CLIFF_BUDGET: Fraction = Fraction(6, 11)

MAX_EXACT_TICKS: int = 12

INVARIANT_AXIS_NAMES: tuple[str, ...] = (
    "conjunctive_siphon_lock",
    "cyclic_positive_feedback",
    "slow_foundation_timescale_gap",
    "parallel_load_redistribution",
    "bottleneck_shunt_fanin",
    "serial_delay_feedback_lag",
    "boundary_exit_permeability",
    "sheaf_hidden_channel_split",
    "tonic_coercive_shunt_ratio",
    "parallel_source_collinearity",
)

REPRESENTATION_TIERS: tuple[str, ...] = (
    "TIER_A_DIRECT_NONNEGATIVE",
    "TIER_B1_OPPONENT_OR_RING_LIFT",
    "TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
    "TIER_B3_DELAY_OR_SHEAF_FIBER_LIFT",
)

STRUCTURAL_MORPHOLOGIES_SCHEMA_VERSION: str = "theia_structural_morphologies_v1"


LATCH_SEPARATRIX_APPROX: Fraction = Fraction(4, 11)


@dataclass(frozen=True)
class ZooNodeSpec:
    label: str
    role: str
    x: float
    y: float
    rate: Fraction = Fraction(1, 1)
    z_calm: Fraction = Fraction(0, 1)
    z_stress: Fraction = Fraction(0, 1)
    open_exit: bool = False
    unobserved_ledger: bool = False


@dataclass(frozen=True)
class ZooSystemSpec:
    sys_id: str
    human_discipline: str
    title: str
    summary: str
    representation_tier: str
    lifting_primitives: tuple[str, ...]
    lean_backing: str
    nodes: tuple[ZooNodeSpec, ...]
    edges: tuple[tuple[int, int, int, tuple[int, ...]], ...]  # (target, sign, mult, factors)
    vital_idx: int
    secondary_idx: int
    u_calm: Mapping[int, Fraction]
    u_stress: Mapping[int, Fraction]
    u_benign_twin: Mapping[int, Fraction]
    matched_repair_label: str
    matched_repair_edges: tuple[tuple[int, int, int, tuple[int, ...]], ...]
    matched_repair_u: Mapping[int, Fraction]
    wrong_medicine_label: str
    wrong_medicine_source_domain: str
    wrong_medicine_edges: tuple[tuple[int, int, int, tuple[int, ...]], ...]
    wrong_medicine_u: Mapping[int, Fraction]
    complement_pairs: tuple[tuple[int, int], ...] = ()


def step_multirate_exact(
    incoming: Sequence[Sequence[CircuitTerm]] | ZooSystemSpec,
    z_prev: Sequence[Fraction],
    rates: Sequence[Fraction] | None = None,
    u_full: Sequence[Fraction] | None = None,
    *,
    complement_pairs: Sequence[tuple[int, int]] = (),
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> list[Fraction]:
    """Single leaky + optional conserved-simplex complement step in exact `Fraction`."""
    if isinstance(incoming, ZooSystemSpec):
        sp = incoming
        u_arg = rates if u_full is None else u_full
        inc_rows = csr_to_exact_incoming(compile_zoo_csr(sp.sys_id, len(sp.nodes), sp.edges))
        r_vec: Sequence[Fraction] = [nd.rate for nd in sp.nodes]
        cp = complement_pairs or sp.complement_pairs
        return step_multirate_exact(inc_rows, z_prev, r_vec, u_arg, complement_pairs=cp, g=g, g_l=g_l, tau=tau)
    assert_rates = () if rates is None else rates
    n = len(incoming)
    theia_check(len(z_prev) == n and len(assert_rates) == n, "SM-EXACT-LEN", "Mismatched state/rate length")
    rates = assert_rates
    base = recon_step_exact(incoming, z_prev, u_full, g=g, g_l=g_l, tau=tau)
    z_raw = list(base["z_recon"])
    for a_idx, b_idx in complement_pairs:
        z_raw[b_idx] = Fraction(1, 1) - z_raw[a_idx]
    out: list[Fraction] = []
    for i in range(n):
        r_i = rates[i]
        theia_check(Fraction(0, 1) < r_i <= Fraction(1, 1), "SM-RATE-BOUNDS", f"Invalid rate {r_i}")
        out.append((Fraction(1, 1) - r_i) * Fraction(z_prev[i]) + r_i * z_raw[i])
    return out


def rollout_multirate_exact(
    incoming: Sequence[Sequence[CircuitTerm]],
    z0: Sequence[Fraction],
    rates: Sequence[Fraction],
    u_vec: Sequence[Fraction],
    *,
    ticks: int = 8,
    complement_pairs: Sequence[tuple[int, int]] = (),
) -> list[list[Fraction]]:
    theia_check(1 <= int(ticks) <= MAX_EXACT_TICKS, "SM-TICKS-CAP", f"ticks={ticks} exceeds {MAX_EXACT_TICKS}")
    traj: list[list[Fraction]] = [[Fraction(x) for x in z0]]
    cur = traj[0]
    for _ in range(int(ticks)):
        cur = step_multirate_exact(incoming, cur, rates, u_vec, complement_pairs=complement_pairs)
        traj.append(cur)
    return traj


def rollout_multirate_f32(
    csr: TheiaCircuit,
    z0: Sequence[float] | np.ndarray,
    rates: Sequence[float] | np.ndarray,
    u_full: Sequence[float] | np.ndarray,
    *,
    ticks: int = 8,
    complement_pairs: Sequence[tuple[int, int]] = (),
) -> np.ndarray:
    n = csr.n_coords
    cur = np.asarray(z0, dtype=np.float32).copy()
    r_arr = np.asarray(rates, dtype=np.float32)
    u_arr = np.asarray(u_full, dtype=np.float32)
    theia_check(cur.shape == (n,) and r_arr.shape == (n,) and u_arr.shape == (n,), "SM-F32-SHAPE", "Bad shape")
    # Build an all-sensory view so arbitrary coordinate drives u_full feed recon_step_f32 directly
    csr_u = TheiaCircuit(
        name=csr.name,
        n_coords=n,
        row_off=csr.row_off,
        edges=csr.edges,
        sens_idx=np.arange(n, dtype=np.int32),
        mot_idx=csr.mot_idx,
    )
    traj = np.zeros((int(ticks) + 1, n), dtype=np.float32)
    traj[0] = cur
    one = F32(1.0)
    for t in range(int(ticks)):
        step_z = recon_step_f32(csr_u, cur, u_arr)["z_recon"].copy()
        for a_idx, b_idx in complement_pairs:
            step_z[b_idx] = one - step_z[a_idx]
        cur = (one - r_arr) * cur + r_arr * step_z
        traj[t + 1] = cur
    return traj


def compile_zoo_csr(
    name: str,
    n_coords: int,
    edges: Sequence[tuple[int, int, int, Sequence[int]]],
    *,
    vital_idx: int = 0,
) -> TheiaCircuit:
    inc: dict[int, list[tuple[int, int, list[int]]]] = defaultdict(list)
    for tgt, sg, mult, facs in edges:
        theia_check(int(sg) in (0, 1), "ZOO-NONNEGATIVE-SIGN", f"Non-non-negative sign {sg} in {name}")
        theia_check(1 <= int(mult) <= 8, "ZOO-DESIGN-MULT", f"Multiplicity {mult} outside 1..8 in {name}")
        theia_check(1 <= len(facs) <= 3, "ZOO-DESIGN-ARITY", f"Arity {len(facs)} outside 1..3 in {name}")
        inc[int(tgt)].append((int(sg), int(mult), [int(f) for f in facs]))
    return build_csr_from_incoming(
        n_coords=n_coords,
        incoming=inc,
        sens_idx=tuple(range(n_coords)),
        mot_idx=(int(vital_idx),),
        name=name,
    )


def _nd(
    label: str,
    role: str,
    x: float,
    y: float,
    *,
    r: str = "1",
    zc: str = "3/4",
    zs: str | None = None,
    exit_open: bool = False,
    unobs: bool = False,
) -> ZooNodeSpec:
    zf = Fraction(zc)
    return ZooNodeSpec(
        label=label,
        role=role,
        x=float(x),
        y=float(y),
        rate=Fraction(r),
        z_calm=zf,
        z_stress=zf if zs is None else Fraction(zs),
        open_exit=bool(exit_open),
        unobserved_ledger=bool(unobs),
    )


def _u_map(pairs: Mapping[int, str]) -> dict[int, Fraction]:
    return {int(k): Fraction(v) for k, v in pairs.items()}


def build_24_system_zoo_registry() -> tuple[ZooSystemSpec, ...]:
    """Return 24 executable cross-domain real-system THEIA circuits (`s in {0, +1}`)."""
    F = Fraction
    specs: list[ZooSystemSpec] = [
        # ── 1. BIOCHEMISTRY & CELL PHYSIOLOGY (3) ─────────────────────────────
        ZooSystemSpec(
            sys_id="bio_michaelis_hill_inhib",
            human_discipline="biochemistry",
            title="Cooperative Hill Enzyme & Competitive Inhibitor",
            summary="Cooperative k=2 enzymatic catalysis where a competitive inhibitor binds the denominator without negative edges.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("nonnegative_divisive_shunt", "order2_cooperativity"),
            lean_backing="sm_cooperative_hill_and_competitive_inhibitor_positive_cone_embedding",
            nodes=(
                _nd("substrate_S", "sensory", 130, 110, zc="4/5", zs="3/5"),
                _nd("cofactor_C", "context", 130, 230, zc="3/4", zs="3/4"),
                _nd("comp_inhib_I", "sensory", 130, 350, zc="0", zs="4/5"),
                _nd("enzyme_vel_V", "action", 410, 180, zc="3/4", zs="1/3"),
                _nd("allosteric_clear", "relay", 410, 330, zc="0"),
                _nd("product_yield", "memory", 680, 180, zc="3/4", zs="1/3"),
            ),
            edges=(
                (0, 1, 6, (0, 0)),
                (1, 1, 8, (1, 1)),
                (3, 1, 8, (0, 0)),
                (3, 0, 8, (2,)),
                (2, 0, 8, (4,)),
                (5, 1, 8, (3,)),
            ),
            vital_idx=3,
            secondary_idx=5,
            u_calm=_u_map({0: "1/3"}),
            u_stress=_u_map({2: "3/2"}),
            u_benign_twin=_u_map({0: "1/2", 2: "1/10"}),
            matched_repair_label="Substrate saturation + competitive clearance enzyme (allosteric_clear)",
            matched_repair_edges=((0, 1, 8, (0, 0)), (1, 1, 8, (1, 1)), (3, 1, 8, (0, 0)), (3, 1, 4, (0, 1)), (3, 0, 8, (2, 4)), (4, 1, 8, (4, 4)), (5, 1, 8, (3,))),
            matched_repair_u=_u_map({0: "1", 2: "3/2"}),
            wrong_medicine_label="Coercive downstream product brake (shunting enzyme_vel_V further)",
            wrong_medicine_source_domain="organizations_commons",
            wrong_medicine_edges=((0, 1, 6, (0, 0)), (1, 1, 8, (1, 1)), (3, 1, 8, (0, 0)), (3, 0, 8, (2,)), (3, 0, 6, (1,)), (5, 1, 8, (3,))),
            wrong_medicine_u=_u_map({2: "3/2"}),
        ),
        ZooSystemSpec(
            sys_id="bio_atp_glycolytic_siphon",
            human_discipline="biochemistry",
            title="Autocatalytic Glycolytic ATP Investment-Payoff Ring",
            summary="3-stage conjunctive metabolic ring requiring upfront ATP investment (Order-2) to regenerate downstream ATP; freezes dead at 0 if depleted below 4/11.",
            representation_tier="TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
            lifting_primitives=("order2_conjunctive_siphon", "conserved_complement_pool"),
            lean_backing="sm_autocatalytic_siphon_ring_dead_trap_vs_all_time_autonomy",
            nodes=(
                _nd("atp_pool", "memory", 180, 150, zc="4/5", zs="1/6"),
                _nd("f16bp_invest", "relay", 430, 110, zc="4/5", zs="1/6"),
                _nd("pep_payoff", "relay", 430, 280, zc="4/5", zs="1/6"),
                _nd("adp_complement", "context", 180, 310, zc="1/5", zs="5/6"),
                _nd("glucose_feed", "sensory", 80, 230, zc="4/5", zs="4/5"),
                _nd("biosynth_drain", "action", 670, 190, zc="0", zs="1/2"),
            ),
            edges=(
                (4, 1, 8, (4, 4)),
                (0, 1, 8, (0, 2)),
                (0, 0, 4, (5,)),
                (1, 1, 8, (0, 4)),
                (2, 1, 8, (1, 1)),
            ),
            vital_idx=0,
            secondary_idx=2,
            u_calm=_u_map({}),
            u_stress=_u_map({5: "1"}),
            u_benign_twin=_u_map({0: "1/4"}),
            matched_repair_label="2-tick catalytic FVS ATP/PEP spark above 4/11 + temporary drain pause",
            matched_repair_edges=((4, 1, 8, (4, 4)), (0, 1, 8, (0, 2)), (1, 1, 8, (0, 4)), (2, 1, 8, (1, 1))),
            matched_repair_u=_u_map({0: "3/2", 2: "3/2"}),
            wrong_medicine_label="Sub-separatrix uniform glucose trickle without ATP spark (stays in dead siphon)",
            wrong_medicine_source_domain="ecology_earth",
            wrong_medicine_edges=((4, 1, 8, (4, 4)), (0, 1, 8, (0, 2)), (0, 0, 4, (5,)), (1, 1, 8, (0, 4)), (2, 1, 8, (1, 1))),
            wrong_medicine_u=_u_map({4: "2", 5: "1"}),
            complement_pairs=((0, 3),),
        ),
        ZooSystemSpec(
            sys_id="bio_cytokine_immune_storm",
            human_discipline="biochemistry",
            title="Innate Immune Clearance vs. Septic Cytokine Storm",
            summary="Autocatalytic IL-6/TNF recruitment loop that clears moderate pathogens but self-ignites into tissue-shunting cytokine runaway when Treg brake saturates.",
            representation_tier="TIER_B1_OPPONENT_OR_RING_LIFT",
            lifting_primitives=("cyclic_positive_amplification", "opponent_resolution_shunt"),
            lean_backing="sm_cross_domain_structural_twin_all_time_trajectory_bisimulation",
            nodes=(
                _nd("tissue_integrity", "memory", 670, 160, zc="4/5", zs="3/4"),
                _nd("il6_macrophage", "relay", 380, 130, zc="1/8", zs="4/5"),
                _nd("tnf_neutrophil", "relay", 380, 290, zc="1/8", zs="4/5"),
                _nd("treg_brake", "context", 670, 310, zc="3/4", zs="0"),
                _nd("pathogen_load", "sensory", 130, 200, zc="1/6", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 6, (1,)),
                (0, 0, 6, (2,)),
                (1, 1, 6, (1, 2)),
                (1, 1, 4, (4,)),
                (1, 0, 8, (3,)),
                (2, 1, 6, (1, 2)),
                (2, 0, 8, (3,)),
                (3, 1, 8, (3, 3)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({1: "1", 2: "1"}),
            u_benign_twin=_u_map({3: "1"}),
            matched_repair_label="Targeted Treg / IL-6R pure-shunt damper breaking autocatalytic loop",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (1, 3)), (1, 1, 6, (1, 2)), (1, 0, 8, (3,)), (2, 1, 6, (1, 2)), (2, 0, 8, (3,)), (3, 1, 8, (3, 3))),
            matched_repair_u=_u_map({0: "1/2", 3: "2"}),
            wrong_medicine_label="Broad immune stimulation (fuels autocatalytic cytokine denominator)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 6, (1,)), (0, 0, 6, (2,)), (1, 1, 8, (1, 2)), (2, 1, 8, (1, 2))),
            wrong_medicine_u=_u_map({1: "3/2", 2: "3/2"}),
        ),

        # ── 2. NEUROBIOLOGY & ENDOCRINE HOMEOSTASIS (3) ───────────────────────
        ZooSystemSpec(
            sys_id="neuro_ei_kwta_column",
            human_discipline="neuro_endocrine",
            title="Cortical E/I Divisive k-WTA Decision Column",
            summary="Three competing pyramidal pools coupled through PV basket-cell pure shunts; collapses into mutual-shunt catatonia if unselective peer inhibition floods downstream.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("mutual_peer_shunt_kwta", "bistable_winner_latch"),
            lean_backing="sm_cooperative_hill_and_competitive_inhibitor_positive_cone_embedding",
            nodes=(
                _nd("pyr_winner", "action", 420, 110, zc="4/5", zs="3/5"),
                _nd("pyr_rival_a", "relay", 420, 230, zc="0", zs="3/5"),
                _nd("pyr_rival_b", "relay", 420, 350, zc="0", zs="3/5"),
                _nd("pv_basket_pool", "context", 670, 230, zc="1/4", zs="4/5"),
                _nd("thalamic_cue", "sensory", 140, 170, zc="4/5", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 1, 4, (4,)),
                (0, 0, 6, (1,)),
                (0, 0, 6, (2,)),
                (0, 0, 6, (3,)),
                (1, 1, 6, (1, 1)),
                (1, 0, 6, (0,)),
                (2, 1, 6, (2, 2)),
                (2, 0, 6, (0,)),
                (3, 1, 6, (1,)),
                (3, 1, 6, (2,)),
            ),
            vital_idx=0,
            secondary_idx=3,
            u_calm=_u_map({}),
            u_stress=_u_map({1: "1", 2: "1", 3: "1"}),
            u_benign_twin=_u_map({0: "1/2"}),
            matched_repair_label="Selective quadratic Order-2 peer competition freeing primary winner",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 1, 4, (4,)), (0, 0, 3, (1, 1)), (0, 0, 3, (2, 2)), (1, 0, 8, (0,)), (2, 0, 8, (0,))),
            matched_repair_u=_u_map({0: "1/2"}),
            wrong_medicine_label="Global tonic GABA sedation blanket (shunts winner & rivals alike < 4/11)",
            wrong_medicine_source_domain="polities_epistemics",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (3,)), (1, 0, 8, (3,)), (2, 0, 8, (3,)), (3, 1, 8, (3, 3))),
            wrong_medicine_u=_u_map({3: "2"}),
        ),
        ZooSystemSpec(
            sys_id="endo_hpa_cortisol_burnout",
            human_discipline="neuro_endocrine",
            title="HPA-Axis Cortisol Feedback & Receptor-Downregulation Burnout",
            summary="Fast CRH->ACTH->Cortisol mobilization masks slow (r=1/8) glucocorticoid receptor erosion until feedback fails and chronic burnout locks in.",
            representation_tier="TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
            lifting_primitives=("multirate_slow_foundation", "lagged_homeostatic_shunt"),
            lean_backing="sm_two_timescale_slow_foundation_fast_masking_and_post_stressor_hysteresis",
            nodes=(
                _nd("gr_receptor_stock", "memory", 420, 120, r="1/6", zc="4/5", zs="1/5"),
                _nd("fast_alertness", "action", 680, 120, r="1", zc="4/5", zs="1/4"),
                _nd("crh_acth_drive", "relay", 160, 260, r="1", zc="1/4", zs="4/5"),
                _nd("cortisol_load", "context", 420, 290, r="1", zc="1/5", zs="4/5"),
                _nd("chronic_stressor", "sensory", 130, 120, r="1", zc="0", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (3,)),
                (1, 1, 8, (0,)),
                (2, 1, 6, (4,)),
                (2, 0, 8, (0, 3)),
                (3, 1, 8, (2,)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({4: "3/2"}),
            u_benign_twin=_u_map({0: "1/3"}),
            matched_repair_label="Stressor moratorium + slow GR receptor resensitization harbor",
            matched_repair_edges=((0, 1, 8, (0, 0)), (1, 1, 8, (0,)), (2, 0, 8, (0, 3))),
            matched_repair_u=_u_map({0: "1"}),
            wrong_medicine_label="Acute stimulant / catecholamine push (inflates cortisol shunt on eroded GR stock)",
            wrong_medicine_source_domain="infrastructure_flow",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (3,)), (1, 1, 8, (0,)), (3, 1, 8, (2,))),
            wrong_medicine_u=_u_map({2: "2", 3: "2"}),
        ),
        ZooSystemSpec(
            sys_id="synth_repressilator_clock",
            human_discipline="neuro_endocrine",
            title="3-Phase Non-Negative Genetic Clock Ring (Repressilator Lift)",
            summary="Resolves the 1D non-negative anti-oscillation wall via a 3-node cyclic excitation + trailing pure-shunt erasure ring.",
            representation_tier="TIER_B1_OPPONENT_OR_RING_LIFT",
            lifting_primitives=("three_phase_trailing_erase_ring", "order2_phase_latch"),
            lean_backing="sm_pure_excitatory_positive_cone_scalar_no_period_two_oscillation",
            nodes=(
                _nd("tetR_phase0", "clock", 200, 130, zc="4/5", zs="4/5"),
                _nd("cI_phase1", "clock", 450, 130, zc="0", zs="4/5"),
                _nd("lacI_phase2", "clock", 325, 310, zc="0", zs="4/5"),
                _nd("clock_readout", "action", 670, 180, zc="3/4", zs="1/5"),
                _nd("co_calcify_jam", "sensory", 110, 290, zc="0", zs="4/5"),
            ),
            edges=(
                (0, 1, 6, (0, 0)),
                (0, 1, 4, (2,)),
                (0, 0, 8, (1,)),
                (1, 1, 6, (1, 1)),
                (1, 1, 4, (0,)),
                (1, 0, 8, (2,)),
                (2, 1, 6, (2, 2)),
                (2, 1, 4, (1,)),
                (2, 0, 8, (0,)),
                (3, 1, 8, (0,)),
                (3, 0, 8, (4,)),
            ),
            vital_idx=3,
            secondary_idx=0,
            u_calm=_u_map({0: "1/3"}),
            u_stress=_u_map({0: "1", 1: "1", 2: "1", 4: "5/2"}),
            u_benign_twin=_u_map({0: "1/2"}),
            matched_repair_label="Anti-co-calcification trailing-erase restoration + phase-0 reset pulse",
            matched_repair_edges=((0, 1, 8, (0, 0)), (1, 0, 8, (0,)), (2, 0, 8, (0,)), (3, 1, 8, (0,))),
            matched_repair_u=_u_map({0: "1"}),
            wrong_medicine_label="Uniform 3-phase simultaneous boost (locks all 3 phases into co-shunt jam)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 6, (0, 0)), (0, 0, 8, (1,)), (1, 1, 6, (1, 1)), (1, 0, 8, (2,)), (2, 1, 6, (2, 2)), (2, 0, 8, (0,)), (3, 1, 8, (0,)), (3, 0, 8, (1,)), (3, 0, 8, (2,))),
            wrong_medicine_u=_u_map({0: "1", 1: "1", 2: "1"}),
        ),

        # ── 3. ECOLOGY, EPIDEMIOLOGY & EARTH STOCKS (4) ───────────────────────
        ZooSystemSpec(
            sys_id="eco_kelp_urchin_otter",
            human_discipline="ecology_earth",
            title="Keystone Trophic Cascade (Sea Otter - Urchin - Kelp Forest)",
            summary="Slow-regenerating kelp foundation latch (r=1/6) protected by otter shunt on grazing urchins; otter loss flips ecosystem into irreversible urchin barren.",
            representation_tier="TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
            lifting_primitives=("multirate_slow_foundation", "keystone_trophic_shunt"),
            lean_backing="sm_wrong_medicine_fast_stimulus_accelerates_slow_stock_collapse_vs_restoration",
            nodes=(
                _nd("kelp_rootstock", "memory", 410, 120, r="1/6", zc="4/5", zs="1/5"),
                _nd("fishery_yield", "action", 680, 120, r="1", zc="4/5", zs="1/5"),
                _nd("urchin_herd", "relay", 410, 300, r="1", zc="1/8", zs="4/5"),
                _nd("sea_otter_keystone", "context", 150, 300, r="1", zc="4/5", zs="0"),
                _nd("harvest_fleet", "sensory", 150, 120, r="1", zc="0", zs="3/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (2,)),
                (0, 0, 4, (4,)),
                (1, 1, 8, (0,)),
                (2, 1, 6, (2, 2)),
                (2, 0, 8, (3,)),
                (3, 1, 8, (3, 3)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({2: "1", 4: "1"}),
            u_benign_twin=_u_map({3: "1/2"}),
            matched_repair_label="Keystone sea-otter restoration + kelp seeding + harvest moratorium",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (2, 3)), (1, 1, 8, (0,)), (2, 0, 8, (3,)), (3, 1, 8, (3, 3))),
            matched_repair_u=_u_map({0: "1", 3: "3/2"}),
            wrong_medicine_label="Fishery fleet subsidy / fast-consumer stimulus (accelerates kelp collapse 4x)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (2,)), (0, 0, 6, (4,)), (1, 1, 8, (0,))),
            wrong_medicine_u=_u_map({2: "1", 4: "2"}),
        ),
        ZooSystemSpec(
            sys_id="eco_shallow_lake_phosphorus",
            human_discipline="ecology_earth",
            title="Shallow-Lake Eutrophication & Sediment Recycling Hysteresis",
            summary="Submerged macrophytes (r=1/8) seal sediment phosphorus; fertilizer runoff flips lake below 4/11 into turbid algal lock-in that persists after runoff stops.",
            representation_tier="TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
            lifting_primitives=("multirate_slow_foundation", "bistable_sediment_hysteresis"),
            lean_backing="sm_two_timescale_slow_foundation_fast_masking_and_post_stressor_hysteresis",
            nodes=(
                _nd("macrophyte_bed", "memory", 410, 130, r="1/8", zc="4/5", zs="1/5"),
                _nd("water_clarity", "action", 680, 130, r="1", zc="4/5", zs="1/5"),
                _nd("sediment_P_release", "relay", 410, 300, r="1", zc="1/8", zs="4/5"),
                _nd("algal_turbidity", "relay", 680, 300, r="1", zc="1/8", zs="4/5"),
                _nd("ag_runoff_pulse", "sensory", 140, 220, r="1", zc="0", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (3,)),
                (1, 1, 8, (0,)),
                (1, 0, 6, (3,)),
                (2, 1, 6, (2, 2)),
                (2, 1, 4, (4,)),
                (2, 0, 8, (0,)),
                (3, 1, 8, (2,)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({4: "1"}),
            u_benign_twin=_u_map({0: "1/3"}),
            matched_repair_label="Runoff cutoff + active sediment alum/dredge shunt + macrophyte replanting",
            matched_repair_edges=((0, 1, 8, (0, 0)), (1, 1, 8, (0,)), (2, 0, 8, (0,))),
            matched_repair_u=_u_map({0: "3/2"}),
            wrong_medicine_label="Restock surface consumers while continuing runoff without restoring macrophytes (< 4/11 hysteresis)",
            wrong_medicine_source_domain="infrastructure_flow",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (3,)), (1, 1, 8, (0,)), (2, 1, 6, (2, 2)), (2, 1, 4, (4,)), (3, 1, 8, (2,))),
            wrong_medicine_u=_u_map({3: "3/2", 4: "3/2"}),
        ),
        ZooSystemSpec(
            sys_id="epi_sirs_behavioral_fatigue",
            human_discipline="ecology_earth",
            title="SIRS Epidemic Contagion With Lagged Caution & Quarantine Fatigue",
            summary="3-stage hospital reporting delay causes public caution to arrive late and erode early, driving multi-wave epidemic rebounds unless early wastewater sensing is wired.",
            representation_tier="TIER_B3_DELAY_OR_SHEAF_FIBER_LIFT",
            lifting_primitives=("transport_delay_ladder", "lagged_negative_feedback_shunt"),
            lean_backing="sm_transport_delay_lagged_brake_overshoot_vs_anticipatory_shunt_damping",
            nodes=(
                _nd("public_health_cap", "memory", 680, 130, zc="4/5", zs="1/4"),
                _nd("infectious_wave", "relay", 200, 130, zc="1/8", zs="4/5"),
                _nd("hosp_lag_stage1", "relay", 360, 290, zc="0", zs="3/5"),
                _nd("hosp_lag_stage2", "relay", 520, 290, zc="0", zs="0"),
                _nd("delayed_caution", "context", 680, 290, zc="1/2", zs="0"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (1,)),
                (1, 1, 6, (1,)),
                (1, 0, 8, (4,)),
                (2, 1, 8, (1,)),
                (3, 1, 8, (2,)),
                (4, 1, 8, (3,)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({4: "1/2"}),
            u_stress=_u_map({1: "1"}),
            u_benign_twin=_u_map({0: "1/2", 4: "1"}),
            matched_repair_label="Zero-lag wastewater anticipatory shunt directly from infectious_wave",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (1,)), (1, 1, 6, (1,)), (1, 0, 8, (1, 1)), (1, 0, 8, (4,)), (4, 1, 8, (1,))),
            matched_repair_u=_u_map({0: "1/2", 1: "1"}),
            wrong_medicine_label="Late hospital-triggered blanket shutdown after hub already collapsed",
            wrong_medicine_source_domain="polities_epistemics",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (1,)), (0, 0, 6, (4,)), (1, 1, 6, (1,))),
            wrong_medicine_u=_u_map({1: "1", 4: "1"}),
        ),
        ZooSystemSpec(
            sys_id="hydro_aquifer_tragedy",
            human_discipline="ecology_earth",
            title="Common-Pool Groundwater Aquifer Under Competitive Pumping",
            summary="Three uncoordinated irrigators shunt a slow-recharging aquifer head (r=1/8); falling water table forces deeper pumping until sudden well collapse.",
            representation_tier="TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
            lifting_primitives=("multirate_slow_foundation", "shared_pool_spillover"),
            lean_backing="sm_two_timescale_slow_foundation_fast_masking_and_post_stressor_hysteresis",
            nodes=(
                _nd("aquifer_head", "memory", 420, 140, r="1/8", zc="4/5", zs="1/5"),
                _nd("basin_crop_security", "action", 690, 140, r="1", zc="4/5", zs="1/4"),
                _nd("pump_user_A", "sensory", 140, 90, r="1", zc="1/6", zs="4/5"),
                _nd("pump_user_B", "sensory", 140, 210, r="1", zc="1/6", zs="4/5"),
                _nd("pump_user_C", "sensory", 140, 330, r="1", zc="1/6", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 5, (2,)),
                (0, 0, 5, (3,)),
                (0, 0, 5, (4,)),
                (1, 1, 8, (0,)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({2: "1", 3: "1", 4: "1"}),
            u_benign_twin=_u_map({0: "1/3"}),
            matched_repair_label="Water-table-indexed Order-2 extraction quota + recharge injection",
            matched_repair_edges=((0, 1, 8, (0, 0)), (1, 1, 8, (0,))),
            matched_repair_u=_u_map({0: "1"}),
            wrong_medicine_label="Deeper well-drilling energy subsidy (intensifies competitive extraction)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (2,)), (0, 0, 8, (3,)), (0, 0, 8, (4,)), (1, 1, 8, (0,))),
            wrong_medicine_u=_u_map({2: "3/2", 3: "3/2", 4: "3/2"}),
        ),

        # ── 4. ENGINEERED INFRASTRUCTURE & PHYSICAL FLOW NETWORKS (4) ─────────
        ZooSystemSpec(
            sys_id="grid_n1_relay_cascade",
            human_discipline="infrastructure_flow",
            title="Transmission Power Grid N-1 Thermal Relay Domino Cascade",
            summary="Three parallel transmission corridors where one line tripping dumps convex L/(k-1) thermal overload onto sibling corridors, triggering domino blackout.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("parallel_convex_load_redistribution", "bistable_breaker_latch"),
            lean_backing="sm_cross_domain_structural_twin_all_time_trajectory_bisimulation",
            nodes=(
                _nd("corridor_main", "memory", 400, 110, zc="4/5", zs="1/2"),
                _nd("corridor_east", "memory", 400, 230, zc="4/5", zs="1/4"),
                _nd("corridor_west", "memory", 400, 350, zc="4/5", zs="0"),
                _nd("trip_spillover", "relay", 160, 230, zc="0", zs="4/5"),
                _nd("grid_frequency_ok", "action", 680, 200, zc="4/5", zs="1/4"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (3,)),
                (1, 1, 8, (1, 1)),
                (1, 0, 8, (3,)),
                (2, 1, 8, (2, 2)),
                (3, 1, 6, (3, 3)),
                (3, 0, 8, (2,)),
                (4, 1, 5, (0,)),
                (4, 1, 5, (1,)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({}),
            u_stress=_u_map({3: "3/2"}),
            u_benign_twin=_u_map({0: "1/3", 1: "1/3", 2: "1/3"}),
            matched_repair_label="Order-2 islanding circuit-breaker isolating tripped spillover before 6/11 rim",
            matched_repair_edges=((0, 1, 8, (0, 0)), (1, 1, 8, (1, 1)), (2, 1, 8, (2, 2)), (4, 1, 5, (0,)), (4, 1, 5, (1,))),
            matched_repair_u=_u_map({0: "1/2", 1: "1/2"}),
            wrong_medicine_label="Disable thermal breakers while forcing extra cross-tie coupling (global blackout)",
            wrong_medicine_source_domain="organizations_commons",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (3,)), (1, 1, 8, (1, 1)), (1, 0, 8, (3,)), (3, 1, 8, (3, 3)), (4, 1, 5, (0,))),
            wrong_medicine_u=_u_map({3: "2"}),
        ),
        ZooSystemSpec(
            sys_id="trans_braess_shortcut",
            human_discipline="infrastructure_flow",
            title="Urban Commuter Network With Braess Shortcut Paradox",
            summary="Opening an unthrottled expressway shortcut routes selfish traffic onto one shared merge interchange, dropping citywide throughput below 2/5.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("bottleneck_denominator_flood", "capkey_ramp_metering"),
            lean_backing="sm_hybrid_swarm_to_human_hub_seam_fracture_and_impedance_adapter",
            nodes=(
                _nd("central_merge_hub", "memory", 430, 180, zc="4/5", zs="1/3"),
                _nd("north_arterial", "sensory", 140, 100, zc="2/5", zs="4/5"),
                _nd("braess_shortcut", "sensory", 140, 220, zc="0", zs="4/5"),
                _nd("south_arterial", "sensory", 140, 340, zc="2/5", zs="4/5"),
                _nd("ramp_meter_cert", "context", 430, 340, zc="0", zs="0"),
                _nd("city_throughput", "action", 690, 180, zc="4/5", zs="1/4"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 6, (1,)),
                (0, 0, 8, (2,)),
                (0, 0, 6, (3,)),
                (5, 1, 8, (0,)),
            ),
            vital_idx=0,
            secondary_idx=5,
            u_calm=_u_map({0: "1/2"}),
            u_stress=_u_map({1: "1", 2: "3/2", 3: "1"}),
            u_benign_twin=_u_map({0: "1/2"}),
            matched_repair_label="Close/meter Braess shortcut via Order-2 ramp-meter gate [shortcut, cert]",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (1, 4)), (0, 0, 8, (2, 4)), (0, 0, 2, (3, 4)), (5, 1, 8, (0,))),
            matched_repair_u=_u_map({1: "1", 2: "3/2", 3: "1"}),
            wrong_medicine_label="Widen feeder ramps into the congested merge hub (worsens bottleneck denominator)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (1,)), (0, 0, 8, (2,)), (0, 0, 8, (3,)), (5, 1, 8, (0,))),
            wrong_medicine_u=_u_map({1: "3/2", 2: "2", 3: "3/2"}),
        ),
        ZooSystemSpec(
            sys_id="scm_bullwhip_4echelon",
            human_discipline="infrastructure_flow",
            title="4-Echelon Supply-Chain Bullwhip Delay Ladder",
            summary="4-stage order/shipment delay ladder (Retail -> Wholesaler -> Distributor -> Factory) turns a retail surge into lagged factory panic & inventory crash.",
            representation_tier="TIER_B3_DELAY_OR_SHEAF_FIBER_LIFT",
            lifting_primitives=("transport_delay_ladder", "anticipatory_pos_sharing_shunt"),
            lean_backing="sm_transport_delay_lagged_brake_overshoot_vs_anticipatory_shunt_damping",
            nodes=(
                _nd("factory_fulfillment", "action", 690, 140, zc="4/5", zs="1/4"),
                _nd("retail_pos_surge", "sensory", 120, 140, zc="1/6", zs="4/5"),
                _nd("wholesaler_lag1", "relay", 280, 290, zc="0", zs="3/5"),
                _nd("distributor_lag2", "relay", 450, 290, zc="0", zs="3/5"),
                _nd("panic_backlog_lag3", "relay", 620, 290, zc="0", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (4,)),
                (2, 1, 1, (1,)),
                (3, 1, 1, (2,)),
                (4, 1, 2, (3,)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({0: "1/4"}),
            u_stress=_u_map({1: "2", 4: "3/2"}),
            u_benign_twin=_u_map({0: "1/2", 1: "1/10"}),
            matched_repair_label="Direct Retail POS feed-forward sharing bypassing 3-echelon panic amplification",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (1,)), (2, 1, 2, (1,)), (3, 1, 2, (2,)), (4, 1, 2, (1, 3))),
            matched_repair_u=_u_map({0: "1/2", 1: "1/2"}),
            wrong_medicine_label="Aggressive batch-size double-ordering penalty at factory tail (amplifies crash)",
            wrong_medicine_source_domain="organizations_commons",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (3,)), (0, 0, 8, (4,)), (2, 1, 6, (1,)), (3, 1, 6, (2,)), (4, 1, 8, (3,))),
            wrong_medicine_u=_u_map({1: "3/2", 4: "2"}),
        ),
        ZooSystemSpec(
            sys_id="net_tcp_aimd_retry_storm",
            human_discipline="infrastructure_flow",
            title="Packet Ingress Queue Under Synchronized Retry Storm",
            summary="Three synchronized timeout-retry senders flood a shared ingress switch denominator past 6/11 so goodput collapses while raw packet load hits 100%.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("bottleneck_denominator_flood", "collinear_sender_clones"),
            lean_backing="sm_hybrid_swarm_to_human_hub_seam_fracture_and_impedance_adapter",
            nodes=(
                _nd("router_goodput", "memory", 450, 180, zc="4/5", zs="1/4"),
                _nd("retry_sender_0", "sensory", 140, 90, zc="1/4", zs="4/5"),
                _nd("retry_sender_1", "sensory", 140, 210, zc="1/4", zs="4/5"),
                _nd("retry_sender_2", "sensory", 140, 330, zc="1/4", zs="4/5"),
                _nd("ecn_token_credit", "context", 450, 340, zc="0", zs="0"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 6, (1,)),
                (0, 0, 6, (2,)),
                (0, 0, 6, (3,)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({0: "1/3"}),
            u_stress=_u_map({1: "3/2", 2: "3/2", 3: "3/2"}),
            u_benign_twin=_u_map({0: "1/2"}),
            matched_repair_label="ECN Order-2 credit-admission backpressure [sender, ecn_token] at ingress",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 6, (1, 4)), (0, 0, 6, (2, 4)), (0, 0, 6, (3, 4))),
            matched_repair_u=_u_map({1: "3/2", 2: "3/2", 3: "3/2"}),
            wrong_medicine_label="Shorter retry timeout (synchronizes even faster clone flood onto queue)",
            wrong_medicine_source_domain="computation_swarms",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (1,)), (0, 0, 8, (2,)), (0, 0, 8, (3,))),
            wrong_medicine_u=_u_map({1: "2", 2: "2", 3: "2"}),
        ),

        # ── 5. ECONOMICS, CLEARINGHOUSES & FINANCIAL STABILITY (3) ────────────
        ZooSystemSpec(
            sys_id="fin_eisenberg_noe_clearing",
            human_discipline="finance_clearing",
            title="Multilateral Interbank Payment-Clearing Ring (Eisenberg-Noe)",
            summary="3-bank cyclic obligation ring where every bank is solvent on net, yet clearing freezes at 0 if intraday liquidity drops below 4/11; structurally twin to ATP glycolysis!",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("order2_conjunctive_siphon", "fvs_catalytic_thaw"),
            lean_backing="sm_autocatalytic_siphon_ring_dead_trap_vs_all_time_autonomy",
            nodes=(
                _nd("bank_A_settlement", "memory", 210, 140, zc="4/5", zs="1/6"),
                _nd("bank_B_settlement", "relay", 460, 110, zc="4/5", zs="1/6"),
                _nd("bank_C_settlement", "relay", 460, 290, zc="4/5", zs="1/6"),
                _nd("precautionary_hoard", "sensory", 130, 300, zc="0", zs="1/2"),
                _nd("real_economy_credit", "action", 690, 190, zc="4/5", zs="1/6"),
            ),
            edges=(
                (0, 1, 8, (0, 2)),
                (0, 0, 4, (3,)),
                (1, 1, 8, (0, 0)),
                (2, 1, 8, (1, 1)),
                (4, 1, 8, (0, 2)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({}),
            u_stress=_u_map({3: "1"}),
            u_benign_twin=_u_map({0: "1/3", 2: "1/3"}),
            matched_repair_label="2-tick FVS cycle-anchor liquidity backstop + multilateral netting offset",
            matched_repair_edges=((0, 1, 8, (0, 2)), (1, 1, 8, (0, 0)), (2, 1, 8, (1, 1)), (4, 1, 8, (0, 2))),
            matched_repair_u=_u_map({0: "3/2", 2: "3/2"}),
            wrong_medicine_label="Procyclical capital-penalty shunt on delayed payers (locks clearing ring at 0)",
            wrong_medicine_source_domain="organizations_commons",
            wrong_medicine_edges=((0, 1, 8, (0, 2)), (0, 0, 8, (3,)), (1, 1, 8, (0, 0)), (2, 1, 8, (1, 1)), (4, 1, 8, (0, 2))),
            wrong_medicine_u=_u_map({3: "2"}),
        ),
        ZooSystemSpec(
            sys_id="fin_margin_firesale_spiral",
            human_discipline="finance_clearing",
            title="Leveraged Margin-Call & Fire-Sale Liquidity Spiral",
            summary="Automated mark-to-market margin calls feed positively into forced asset sales that shunt order-book depth; structurally twin to septic cytokine storm!",
            representation_tier="TIER_B1_OPPONENT_OR_RING_LIFT",
            lifting_primitives=("cyclic_positive_amplification", "circuit_breaker_shunt"),
            lean_backing="sm_cross_domain_structural_twin_all_time_trajectory_bisimulation",
            nodes=(
                _nd("orderbook_depth", "memory", 670, 160, zc="4/5", zs="3/4"),
                _nd("margin_call_wave", "relay", 380, 130, zc="1/8", zs="4/5"),
                _nd("forced_liquidation", "relay", 380, 290, zc="1/8", zs="4/5"),
                _nd("countercyclical_buf", "context", 670, 310, zc="3/4", zs="0"),
                _nd("vol_shock", "sensory", 130, 200, zc="1/6", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 6, (1,)),
                (0, 0, 6, (2,)),
                (1, 1, 6, (1, 2)),
                (1, 1, 4, (4,)),
                (1, 0, 8, (3,)),
                (2, 1, 6, (1, 2)),
                (2, 0, 8, (3,)),
                (3, 1, 8, (3, 3)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({1: "1", 2: "1"}),
            u_benign_twin=_u_map({3: "1"}),
            matched_repair_label="Counter-cyclical margin buffer + circuit-breaker shunt damping fire-sale loop",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (1, 3)), (1, 1, 6, (1, 2)), (1, 0, 8, (3,)), (2, 1, 6, (1, 2)), (2, 0, 8, (3,)), (3, 1, 8, (3, 3))),
            matched_repair_u=_u_map({0: "1/2", 3: "2"}),
            wrong_medicine_label="Injecting unbuffered short-term leverage into crowded trades (fuels spiral)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 6, (1,)), (0, 0, 6, (2,)), (1, 1, 8, (1, 2)), (2, 1, 8, (1, 2))),
            wrong_medicine_u=_u_map({1: "3/2", 2: "3/2"}),
        ),
        ZooSystemSpec(
            sys_id="fin_diamond_dybvig_run",
            human_discipline="finance_clearing",
            title="Maturity-Mismatch Bank Run (Open-Exit Depositor Panic)",
            summary="Zero-friction depositor withdrawal boundary drains fast liquid reserves atop slow illiquid productive loans (r=1/6), forcing early asset liquidation below 4/11.",
            representation_tier="TIER_B2_CONSERVED_OR_MULTIRATE_LIFT",
            lifting_primitives=("open_exit_drainage_shunt", "multirate_slow_foundation"),
            lean_backing="sm_exit_permeability_open_hollowing_vs_locked_shadow_discrepancy",
            nodes=(
                _nd("liquid_reserve", "memory", 410, 130, r="1", zc="4/5", zs="1/3", exit_open=True),
                _nd("long_term_loans", "memory", 410, 300, r="1/6", zc="4/5", zs="2/5"),
                _nd("withdrawal_exit", "sensory", 140, 130, r="1", zc="0", zs="9/10", exit_open=True),
                _nd("deposit_insurance", "context", 140, 300, r="1", zc="3/4", zs="0"),
                _nd("credit_solvency", "action", 680, 200, r="1", zc="4/5", zs="1/4"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (2,)),
                (1, 1, 8, (1, 1)),
                (1, 0, 6, (2,)),
                (2, 0, 8, (3,)),
                (4, 1, 6, (0,)),
                (4, 1, 4, (1,)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({}),
            u_stress=_u_map({2: "3/2"}),
            u_benign_twin=_u_map({0: "1/3", 3: "1"}),
            matched_repair_label="Credible deposit-insurance backstop + temporary gate halting fire-sale loan liquidation",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (2, 3)), (1, 1, 8, (1, 1)), (3, 1, 8, (3, 3)), (4, 1, 6, (0,)), (4, 1, 4, (1,))),
            matched_repair_u=_u_map({0: "1"}),
            wrong_medicine_label="Forcing fire-sale liquidation of slow productive loans to meet panic (destroys solvency)",
            wrong_medicine_source_domain="infrastructure_flow",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (2,)), (1, 1, 8, (1, 1)), (1, 0, 8, (2,)), (4, 1, 6, (0,))),
            wrong_medicine_u=_u_map({2: "2"}),
        ),

        # ── 6. ORGANIZATIONS, FIRMS & COMMONS (3) ─────────────────────────────
        ZooSystemSpec(
            sys_id="org_volunteer_oss_commons",
            human_discipline="organizations_commons",
            title="Open-Exit Volunteer Open-Source Apprenticeship Commons",
            summary="Free-exit maintainers absorb newcomer PR load via verified mentorship; overload triggers silent maintainer exit dominoes (twin to N-1 grid relay cascade, ruined by corporate KPIs)!",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("open_exit_drainage_shunt", "parallel_convex_load_redistribution"),
            lean_backing="sm_wrong_medicine_coercive_audit_collapses_open_community_vs_load_split",
            nodes=(
                _nd("lead_maintainer", "memory", 400, 110, zc="4/5", zs="3/5", exit_open=True),
                _nd("co_maintainer", "memory", 400, 240, zc="4/5", zs="2/5", exit_open=True),
                _nd("apprentice_pool", "relay", 400, 360, zc="3/4", zs="0", exit_open=True),
                _nd("unmentored_pr_flood", "sensory", 140, 180, zc="1/5", zs="3/5"),
                _nd("coercive_kpi_tracker", "context", 140, 330, zc="0", zs="0"),
                _nd("project_vitality", "action", 680, 180, zc="4/5", zs="1/3"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 4, (3,)),
                (0, 0, 6, (4,)),
                (1, 1, 8, (1, 1)),
                (1, 0, 6, (3,)),
                (2, 1, 8, (0, 2)),
                (5, 1, 5, (0,)),
                (5, 1, 5, (1,)),
            ),
            vital_idx=0,
            secondary_idx=5,
            u_calm=_u_map({}),
            u_stress=_u_map({3: "3/2"}),
            u_benign_twin=_u_map({0: "1/3", 2: "1/2"}),
            matched_repair_label="Apprenticeship load-splitting + newcomer triage template relieving mentor denominator",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (3,)), (1, 1, 8, (1, 1)), (2, 1, 8, (0, 2)), (5, 1, 5, (0,)), (5, 1, 5, (1,))),
            matched_repair_u=_u_map({0: "1/3", 1: "1/3", 2: "1/2"}),
            wrong_medicine_label="Impose corporate SLA/KPI coercive audit shunts on strained volunteers (pushes < 4/11)",
            wrong_medicine_source_domain="organizations_commons",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 4, (3,)), (0, 0, 6, (4,)), (1, 1, 8, (1, 1)), (1, 0, 6, (4,)), (5, 1, 5, (0,))),
            wrong_medicine_u=_u_map({3: "1", 4: "3/2"}),
        ),
        ZooSystemSpec(
            sys_id="org_split_ledger_firm",
            human_discipline="organizations_commons",
            title="Contract-Locked Split-Ledger Corporate Hierarchy (Enron / OCEL Archetype)",
            summary="Locked payroll keeps surface headcount & reported earnings > 3/4 while aggressive targets push denominator strain onto dark SPV/procurement ledgers missing a 3-way verification chord (MC_01).",
            representation_tier="TIER_B3_DELAY_OR_SHEAF_FIBER_LIFT",
            lifting_primitives=("sheaf_multi_ledger_coboundary", "locked_exit_boundary"),
            lean_backing="sm_exit_permeability_open_hollowing_vs_locked_shadow_discrepancy",
            nodes=(
                _nd("true_balance_integrity", "memory", 680, 130, zc="4/5", zs="1/4", unobs=True),
                _nd("surface_kpi_report", "action", 680, 300, zc="4/5", zs="4/5"),
                _nd("offbook_spv_strain", "relay", 410, 130, zc="0", zs="4/5", unobs=True),
                _nd("three_way_audit_chord", "context", 410, 300, zc="4/5", zs="0"),
                _nd("exec_target_pressure", "sensory", 140, 210, zc="1/5", zs="4/5"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 8, (2,)),
                (1, 1, 8, (1, 1)),
                (1, 1, 4, (4,)),
                (2, 1, 8, (4,)),
                (2, 0, 8, (3,)),
                (3, 1, 8, (3, 3)),
            ),
            vital_idx=0,
            secondary_idx=1,
            u_calm=_u_map({}),
            u_stress=_u_map({2: "1", 4: "3/2"}),
            u_benign_twin=_u_map({0: "1/3", 3: "1"}),
            matched_repair_label="Restore independent 3-way cross-ledger sheaf verification chord + TTP diode",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 2, (2, 3)), (1, 1, 8, (0, 3)), (2, 0, 8, (3,)), (3, 1, 8, (3, 3))),
            matched_repair_u=_u_map({0: "1", 3: "3/2"}),
            wrong_medicine_label="Reward surface KPI numerator further / inject unverified credit (subsidizes dark SPV gap)",
            wrong_medicine_source_domain="finance_clearing",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (2,)), (1, 1, 8, (1, 1)), (2, 1, 8, (4,))),
            wrong_medicine_u=_u_map({1: "2", 4: "2"}),
        ),
        ZooSystemSpec(
            sys_id="org_ostrom_polycentric_commons",
            human_discipline="organizations_commons",
            title="Polycentric Ostrom Federation With Co-Produced Order-2 Matching",
            summary="Nested local self-governing cells stay viable via conjunctive [local_steward, federation_aid] matching, whereas unconditional top-down takeover crowds out local latches.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("polycentric_cell_partition", "order2_coproduced_matching"),
            lean_backing="sm_cooperative_hill_and_competitive_inhibitor_positive_cone_embedding",
            nodes=(
                _nd("cell_A_steward", "memory", 390, 120, zc="4/5", zs="1/3"),
                _nd("cell_B_steward", "memory", 390, 280, zc="4/5", zs="1/3"),
                _nd("federation_aid", "context", 140, 200, zc="3/4", zs="3/4"),
                _nd("topdown_crowdout", "sensory", 140, 350, zc="0", zs="4/5"),
                _nd("commons_health", "action", 680, 200, zc="4/5", zs="1/3"),
            ),
            edges=(
                (0, 1, 6, (0, 0)),
                (0, 1, 4, (0, 2)),
                (0, 0, 8, (3,)),
                (1, 1, 6, (1, 1)),
                (1, 1, 4, (1, 2)),
                (1, 0, 8, (3,)),
                (2, 1, 8, (2, 2)),
                (4, 1, 5, (0,)),
                (4, 1, 5, (1,)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({}),
            u_stress=_u_map({3: "3/2"}),
            u_benign_twin=_u_map({0: "1/3", 1: "1/3", 2: "1/2"}),
            matched_repair_label="Unwind top-down crowding-out shunt & restore Order-2 co-produced local matching",
            matched_repair_edges=((0, 1, 6, (0, 0)), (0, 1, 6, (0, 2)), (1, 1, 6, (1, 1)), (1, 1, 6, (1, 2)), (2, 1, 8, (2, 2)), (4, 1, 5, (0,)), (4, 1, 5, (1,))),
            matched_repair_u=_u_map({0: "1/2", 1: "1/2", 2: "1"}),
            wrong_medicine_label="Double unconditional central bureaucracy takeover (atrophies local steward latches < 1/4)",
            wrong_medicine_source_domain="polities_epistemics",
            wrong_medicine_edges=((0, 1, 6, (0, 0)), (0, 0, 8, (3,)), (1, 1, 6, (1, 1)), (1, 0, 8, (3,)), (4, 1, 5, (0,))),
            wrong_medicine_u=_u_map({3: "2"}),
        ),

        # ── 7. POLITIES, LAW & EPISTEMIC INSTITUTIONS (2) ─────────────────────
        ZooSystemSpec(
            sys_id="pol_constitutional_veto_order",
            human_discipline="polities_epistemics",
            title="High-Exit-Wall Constitutional Polity With Voice Chords & Coercive Friction",
            summary="Captive boundary (zero easy exit) relies on peripheral voice chords + orthogonal quorum legitimacy; clogging voice and substituting tonic coercive friction shunts fractures constitutional consent.",
            representation_tier="TIER_B1_OPPONENT_OR_RING_LIFT",
            lifting_primitives=("tonic_coercive_2m_shunt", "locked_exit_boundary", "orthogonal_quorum_gate"),
            lean_backing="sm_exit_permeability_open_hollowing_vs_locked_shadow_discrepancy",
            nodes=(
                _nd("civic_legitimacy", "memory", 430, 130, r="1/4", zc="4/5", zs="1/4"),
                _nd("voice_feedback_chord", "relay", 160, 130, r="1", zc="4/5", zs="0"),
                _nd("coercive_2m_enforcer", "context", 160, 300, r="1", zc="1/8", zs="4/5"),
                _nd("parallel_shadow_bloc", "relay", 430, 300, r="1", zc="0", zs="4/5", unobs=True),
                _nd("constitutional_peace", "action", 690, 200, r="1", zc="4/5", zs="1/4"),
            ),
            edges=(
                (0, 1, 6, (0, 0)),
                (0, 1, 4, (1,)),
                (0, 0, 8, (2,)),
                (1, 1, 8, (1, 1)),
                (3, 1, 8, (2,)),
                (3, 0, 8, (1,)),
                (4, 1, 8, (0,)),
                (4, 0, 6, (3,)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({}),
            u_stress=_u_map({2: "3/2"}),
            u_benign_twin=_u_map({1: "1/2"}),
            matched_repair_label="Re-open peripheral voice chord + sunset emergency coercive friction shunt",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 1, 4, (1,)), (1, 1, 8, (1, 1)), (3, 0, 8, (1,)), (4, 1, 8, (0,))),
            matched_repair_u=_u_map({0: "1", 1: "1"}),
            wrong_medicine_label="Escalate permanent coercive friction shunts while keeping voice chord muted (polarizes shadow bloc)",
            wrong_medicine_source_domain="polities_epistemics",
            wrong_medicine_edges=((0, 1, 6, (0, 0)), (0, 0, 8, (2,)), (3, 1, 8, (2,)), (4, 1, 8, (0,)), (4, 0, 8, (3,))),
            wrong_medicine_u=_u_map({2: "2"}),
        ),
        ZooSystemSpec(
            sys_id="sci_peer_review_commons",
            human_discipline="polities_epistemics",
            title="Scientific Peer-Review & Replication Filter Under Publish-or-Perish Flood",
            summary="Numerator-only publication incentives generate an unthrottled manuscript flood onto finite volunteer reviewers while missing an independent replication chord (MC_01).",
            representation_tier="TIER_B3_DELAY_OR_SHEAF_FIBER_LIFT",
            lifting_primitives=("bottleneck_denominator_flood", "sheaf_multi_ledger_coboundary"),
            lean_backing="sm_hybrid_swarm_to_human_hub_seam_fracture_and_impedance_adapter",
            nodes=(
                _nd("epistemic_reliability", "memory", 440, 140, zc="4/5", zs="1/4"),
                _nd("salami_paper_stream0", "sensory", 140, 90, zc="1/5", zs="4/5"),
                _nd("salami_paper_stream1", "sensory", 140, 200, zc="1/5", zs="4/5"),
                _nd("salami_paper_stream2", "sensory", 140, 310, zc="1/5", zs="4/5"),
                _nd("prereq_repro_script", "context", 440, 320, zc="4/5", zs="0", unobs=True),
                _nd("canon_trust", "action", 690, 140, zc="4/5", zs="1/4"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 6, (1,)),
                (0, 0, 6, (2,)),
                (0, 0, 6, (3,)),
                (5, 1, 8, (0,)),
            ),
            vital_idx=0,
            secondary_idx=5,
            u_calm=_u_map({0: "1/3"}),
            u_stress=_u_map({1: "3/2", 2: "3/2", 3: "3/2"}),
            u_benign_twin=_u_map({0: "1/2"}),
            matched_repair_label="Executable pre-registration / artifact gate [submission, repro_cert] before human review",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 6, (1, 4)), (0, 0, 6, (2, 4)), (0, 0, 6, (3, 4)), (5, 1, 8, (0,))),
            matched_repair_u=_u_map({0: "1/2", 1: "3/2", 2: "3/2", 3: "3/2"}),
            wrong_medicine_label="Count raw citation/submission volume as quality KPI (rewards flood)",
            wrong_medicine_source_domain="organizations_commons",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (1,)), (0, 0, 8, (2,)), (0, 0, 8, (3,)), (5, 1, 8, (0,))),
            wrong_medicine_u=_u_map({1: "2", 2: "2", 3: "2"}),
        ),

        # ── 8. COMPUTATION, SILICON & MULTI-AGENT AI SWARMS (2) ───────────────
        ZooSystemSpec(
            sys_id="comp_qdi_muller_pipeline",
            human_discipline="computation_swarms",
            title="Clockless 3-Stage QDI Muller C-Element Handshake Ring",
            summary="Delay-insensitive silicon pipeline where each stage fires iff upstream data and downstream ACK coincide (Order-2); freezes cleanly without token loss on missing ACK.",
            representation_tier="TIER_A_DIRECT_NONNEGATIVE",
            lifting_primitives=("order2_conjunctive_siphon", "qdi_completion_handshake"),
            lean_backing="sm_autocatalytic_siphon_ring_dead_trap_vs_all_time_autonomy",
            nodes=(
                _nd("stage0_c_elem", "memory", 200, 140, zc="4/5", zs="1/6"),
                _nd("stage1_c_elem", "relay", 450, 110, zc="4/5", zs="1/6"),
                _nd("stage2_ack_ring", "relay", 450, 290, zc="4/5", zs="1/6"),
                _nd("ack_drop_fault", "sensory", 130, 300, zc="0", zs="1/2"),
                _nd("retire_valid", "action", 690, 190, zc="4/5", zs="1/6"),
            ),
            edges=(
                (0, 1, 8, (0, 2)),
                (0, 0, 4, (3,)),
                (1, 1, 8, (0, 0)),
                (2, 1, 8, (1, 1)),
                (4, 1, 8, (0, 2)),
            ),
            vital_idx=0,
            secondary_idx=4,
            u_calm=_u_map({}),
            u_stress=_u_map({3: "1"}),
            u_benign_twin=_u_map({0: "1/3", 2: "1/3"}),
            matched_repair_label="Clear ACK fault + 2-tick completion token re-seed on C-element ring",
            matched_repair_edges=((0, 1, 8, (0, 2)), (1, 1, 8, (0, 0)), (2, 1, 8, (1, 1)), (4, 1, 8, (0, 2))),
            matched_repair_u=_u_map({0: "3/2", 2: "3/2"}),
            wrong_medicine_label="Force unhandshaked single-rail clock override (breaks QDI hazard-freedom)",
            wrong_medicine_source_domain="infrastructure_flow",
            wrong_medicine_edges=((0, 1, 8, (0, 2)), (0, 0, 8, (3,)), (1, 1, 8, (0, 0)), (2, 1, 8, (1, 1)), (4, 1, 8, (0, 2))),
            wrong_medicine_u=_u_map({3: "2"}),
        ),
        ZooSystemSpec(
            sys_id="ai_recursive_agent_swarm",
            human_discipline="computation_swarms",
            title="Zero-Spawn-Cost Rank-1 Multi-Agent AI Swarm Hitting Human Verification Hub",
            summary="Three collinear cloned LLM subagents spawn at zero metabolic cost and flood a human/CI verification hub past 6/11 unless gated by a proof-carrying CAPABILITY_TOKEN impedance adapter.",
            representation_tier="TIER_B3_DELAY_OR_SHEAF_FIBER_LIFT",
            lifting_primitives=("bottleneck_denominator_flood", "collinear_sender_clones", "capkey_impedance_adapter"),
            lean_backing="sm_hybrid_swarm_to_human_hub_seam_fracture_and_impedance_adapter",
            nodes=(
                _nd("human_verifier_hub", "memory", 450, 160, zc="4/5", zs="3/4"),
                _nd("llm_clone_worker0", "sensory", 140, 80, zc="1/5", zs="4/5"),
                _nd("llm_clone_worker1", "sensory", 140, 190, zc="1/5", zs="4/5"),
                _nd("llm_clone_worker2", "sensory", 140, 300, zc="1/5", zs="4/5"),
                _nd("verify_gate_cert", "context", 450, 330, zc="0", zs="0", unobs=True),
                _nd("landed_verified_work", "action", 690, 160, zc="4/5", zs="1/4"),
            ),
            edges=(
                (0, 1, 8, (0, 0)),
                (0, 0, 6, (1,)),
                (0, 0, 6, (2,)),
                (0, 0, 6, (3,)),
                (5, 1, 8, (0,)),
            ),
            vital_idx=0,
            secondary_idx=5,
            u_calm=_u_map({0: "1/3"}),
            u_stress=_u_map({1: "3/2", 2: "3/2", 3: "3/2"}),
            u_benign_twin=_u_map({0: "1/2"}),
            matched_repair_label="Proof-carrying Order-2 impedance adapter + verified rank-weighted quorum dedup",
            matched_repair_edges=((0, 1, 8, (0, 0)), (0, 0, 6, (1, 4)), (0, 0, 6, (2, 4)), (0, 0, 6, (3, 4)), (5, 1, 8, (0,))),
            matched_repair_u=_u_map({1: "3/2", 2: "3/2", 3: "3/2"}),
            wrong_medicine_label="Spawn 2x more unverified reviewer-clone agents on the same base model (rank=1 flood)",
            wrong_medicine_source_domain="computation_swarms",
            wrong_medicine_edges=((0, 1, 8, (0, 0)), (0, 0, 8, (1,)), (0, 0, 8, (2,)), (0, 0, 8, (3,)), (5, 1, 8, (0,))),
            wrong_medicine_u=_u_map({1: "2", 2: "2", 3: "2"}),
        ),
    ]
    theia_check(len(specs) == 24, "SM-ZOO-COUNT", f"Expected 24 systems, got {len(specs)}")
    return tuple(specs)


SYSTEM_ZOO_REGISTRY: tuple[ZooSystemSpec, ...] = build_24_system_zoo_registry()


SYSTEM_ZOO_BY_ID: dict[str, ZooSystemSpec] = {s.sys_id: s for s in SYSTEM_ZOO_REGISTRY}


def _expand_u(n: int, u_map: Mapping[int, Fraction]) -> list[Fraction]:
    out = [Fraction(0, 1)] * n
    for idx, val in u_map.items():
        out[int(idx)] = Fraction(val)
    return out


def evaluate_single_zoo_system(spec: ZooSystemSpec, *, ticks: int = 8) -> dict[str, Any]:
    """Run calm, benign-twin, stressed, matched-repair, and wrong-medicine rollouts in exact
    `Fraction` (`ticks <= 12`) AND `float32`, measuring exact parity and repair divergence.
    """
    n = len(spec.nodes)
    rates_ex = [nd.rate for nd in spec.nodes]
    rates_f32 = np.asarray([float(r) for r in rates_ex], dtype=np.float32)

    csr_base = compile_zoo_csr(spec.sys_id, n, spec.edges, vital_idx=spec.vital_idx)
    inc_base = csr_to_exact_incoming(csr_base)

    csr_match = compile_zoo_csr(f"{spec.sys_id}_match", n, spec.matched_repair_edges, vital_idx=spec.vital_idx)
    inc_match = csr_to_exact_incoming(csr_match)

    csr_wrong = compile_zoo_csr(f"{spec.sys_id}_wrong", n, spec.wrong_medicine_edges, vital_idx=spec.vital_idx)
    inc_wrong = csr_to_exact_incoming(csr_wrong)

    z_calm0 = [nd.z_calm for nd in spec.nodes]
    z_stress0 = [nd.z_stress for nd in spec.nodes]

    u_calm = _expand_u(n, spec.u_calm)
    u_benign = _expand_u(n, spec.u_benign_twin)
    u_stress = _expand_u(n, spec.u_stress)
    u_match = _expand_u(n, spec.matched_repair_u)
    u_wrong = _expand_u(n, spec.wrong_medicine_u)

    tr_calm = rollout_multirate_exact(inc_base, z_calm0, rates_ex, u_calm, ticks=ticks, complement_pairs=spec.complement_pairs)
    tr_benign = rollout_multirate_exact(inc_base, z_calm0, rates_ex, u_benign, ticks=ticks, complement_pairs=spec.complement_pairs)
    tr_stress = rollout_multirate_exact(inc_base, z_stress0, rates_ex, u_stress, ticks=ticks, complement_pairs=spec.complement_pairs)
    tr_match = rollout_multirate_exact(inc_match, z_stress0, rates_ex, u_match, ticks=ticks, complement_pairs=spec.complement_pairs)
    tr_wrong = rollout_multirate_exact(inc_wrong, z_stress0, rates_ex, u_wrong, ticks=ticks, complement_pairs=spec.complement_pairs)

    # Dual float32 verification
    tr_stress_f32 = rollout_multirate_f32(
        csr_base,
        [float(x) for x in z_stress0],
        rates_f32,
        [float(x) for x in u_stress],
        ticks=ticks,
        complement_pairs=spec.complement_pairs,
    )
    max_f32_err = max(
        abs(float(tr_stress[t][i]) - float(tr_stress_f32[t, i]))
        for t in range(ticks + 1)
        for i in range(n)
    )
    theia_check(max_f32_err < 1e-4, "SM-F32-PARITY", f"{spec.sys_id} exact-vs-f32 drift {max_f32_err}")

    v = spec.vital_idx
    vital_calm_end = tr_calm[-1][v]
    vital_benign_min = min(step[v] for step in tr_benign[1:])
    vital_stress_end = tr_stress[-1][v]
    vital_match_end = tr_match[-1][v]
    vital_wrong_end = tr_wrong[-1][v]

    # Verify conservation if complement_pairs declared
    simplex_residual = Fraction(0, 1)
    for a_idx, b_idx in spec.complement_pairs:
        for step in tr_stress:
            simplex_residual = max(simplex_residual, abs((step[a_idx] + step[b_idx]) - Fraction(1, 1)))

    calm_healthy = vital_calm_end > LATCH_SEPARATRIX_APPROX
    benign_no_false_alarm = vital_benign_min > LATCH_SEPARATRIX_APPROX
    stress_ruptured = vital_stress_end < LATCH_SEPARATRIX_APPROX
    matched_rescued = vital_match_end > Fraction(1, 2)
    wrong_failed_or_backfired = (vital_wrong_end < LATCH_SEPARATRIX_APPROX) and (vital_wrong_end <= vital_stress_end)

    theia_check(calm_healthy, "SM-CALM-FAIL", f"{spec.sys_id} calm vital={float(vital_calm_end)} <= 4/11")
    theia_check(benign_no_false_alarm, "SM-BENIGN-FP", f"{spec.sys_id} benign twin vital_min={float(vital_benign_min)} <= 4/11")
    theia_check(stress_ruptured, "SM-STRESS-NO-RUPTURE", f"{spec.sys_id} stress vital={float(vital_stress_end)} >= 4/11")
    theia_check(matched_rescued, "SM-REPAIR-FAIL", f"{spec.sys_id} matched repair vital={float(vital_match_end)} <= 1/2")
    theia_check(
        wrong_failed_or_backfired,
        "SM-WRONG-MED-NO-DIVERGENCE",
        f"{spec.sys_id} wrong_vital={float(vital_wrong_end)} vs stress={float(vital_stress_end)}",
    )
    theia_check(simplex_residual == 0, "SM-SIMPLEX-DRIFT", f"{spec.sys_id} simplex residual {simplex_residual}")

    return {
        "sys_id": spec.sys_id,
        "human_discipline": spec.human_discipline,
        "title": spec.title,
        "representation_tier": spec.representation_tier,
        "lifting_primitives": list(spec.lifting_primitives),
        "lean_backing": spec.lean_backing,
        "n_coords": n,
        "n_edges": int(csr_base.edges.shape[0]),
        "vital_node": spec.nodes[v].label,
        "vital_calm_end": round(float(vital_calm_end), 6),
        "vital_benign_twin_min": round(float(vital_benign_min), 6),
        "vital_stress_end": round(float(vital_stress_end), 6),
        "vital_matched_repair_end": round(float(vital_match_end), 6),
        "vital_wrong_medicine_end": round(float(vital_wrong_end), 6),
        "wrong_medicine_source_domain": spec.wrong_medicine_source_domain,
        "iatrogenic_delta_vs_matched": round(float(vital_wrong_end - vital_match_end), 6),
        "iatrogenic_delta_vs_untreated": round(float(vital_wrong_end - vital_stress_end), 6),
        "max_exact_vs_f32_diff": round(float(max_f32_err), 9),
        "simplex_conservation_residual": str(simplex_residual),
        "benign_twin_false_alarm": not benign_no_false_alarm,
        "stress_series_vital": [round(float(st[v]), 5) for st in tr_stress],
        "matched_repair_series_vital": [round(float(st[v]), 5) for st in tr_match],
        "wrong_medicine_series_vital": [round(float(st[v]), 5) for st in tr_wrong],
    }


def zoo_system_to_studio_preset(sys_id: str, *, variant: str = "stressed") -> dict[str, Any]:
    """Export any of the 24 cross-domain systems (in `'calm'`, `'stressed'`, `'matched_repair'`,
    or `'wrong_medicine'` mode) as a directly loadable THEIA Studio Tungsten Bench preset!
    """
    theia_check(sys_id in SYSTEM_ZOO_BY_ID, "SM-UNKNOWN-SYS", f"Unknown sys_id={sys_id}")
    sp = SYSTEM_ZOO_BY_ID[sys_id]
    theia_check(
        variant in ("calm", "stressed", "matched_repair", "wrong_medicine"),
        "SM-BAD-VARIANT",
        f"Unsupported variant={variant}",
    )
    if variant == "calm":
        ed_src = sp.edges
        u_src = sp.u_calm
        use_stress_z = False
        tag = "Calm Baseline"
    elif variant == "stressed":
        ed_src = sp.edges
        u_src = sp.u_stress
        use_stress_z = True
        tag = "Stressed Rupture"
    elif variant == "matched_repair":
        ed_src = sp.matched_repair_edges
        u_src = sp.matched_repair_u
        use_stress_z = True
        tag = f"Matched Repair: {sp.matched_repair_label}"
    else:
        ed_src = sp.wrong_medicine_edges
        u_src = sp.wrong_medicine_u
        use_stress_z = True
        tag = f"Wrong Medicine ({sp.wrong_medicine_source_domain}): {sp.wrong_medicine_label}"

    nodes_out = []
    for idx, nd in enumerate(sp.nodes):
        zv = nd.z_stress if use_stress_z else nd.z_calm
        uv = u_src.get(idx, Fraction(0, 1))
        nodes_out.append({
            "label": nd.label,
            "role": nd.role,
            "x": nd.x,
            "y": nd.y,
            "z": str(zv),
            "u": str(uv),
            "theta": round(float(LATCH_SEPARATRIX_APPROX), 4),
        })
    edges_out = [
        {"target": int(t), "sign": int(sg), "mult": int(m), "factors": [int(f) for f in fs]}
        for (t, sg, m, fs) in ed_src
    ]
    min_rate = min(float(nd.rate) for nd in sp.nodes)
    return {
        "id": f"morph_{sp.sys_id}_{variant}",
        "category": f"MORPH · {sp.human_discipline}",
        "title": f"{sp.title} [{tag}]",
        "law_summary": f"{sp.summary} · Tier: {sp.representation_tier} · Lean: {sp.lean_backing}",
        "rate": round(min_rate if min_rate < 1.0 else 1.0, 4),
        "schedule": "jacobi",
        "nodes": nodes_out,
        "edges": edges_out,
        "probes": [
            {"node": sp.vital_idx, "label": f"Vital: {sp.nodes[sp.vital_idx].label}"},
            {"node": sp.secondary_idx, "label": f"Coupled: {sp.nodes[sp.secondary_idx].label}"},
        ],
    }


def compile_zoo_physics_plan(
    spec: ZooSystemSpec | str,
    *,
    variant: str = "stressed",
) -> Physics:
    """Compile any zoo system into an executable `theia.core.physics.Physics` multi-rate / simplex plan."""
    sp = SYSTEM_ZOO_BY_ID[spec] if isinstance(spec, str) else spec
    theia_check(
        variant in ("calm", "stressed", "matched_repair", "wrong_medicine"),
        "ZOO-BAD-VARIANT",
        f"Unsupported variant={variant!r}",
    )
    if variant in ("calm", "stressed"):
        edges = sp.edges
    elif variant == "matched_repair":
        edges = sp.matched_repair_edges
    else:
        edges = sp.wrong_medicine_edges
    csr = compile_zoo_csr(f"{sp.sys_id}_{variant}", len(sp.nodes), edges)
    rates = [nd.rate for nd in sp.nodes]
    return Physics(csr, rates=rates, complement_pairs=sp.complement_pairs)


# =============================================================================
# Clean-Room O_E / O_L Energy-Rigidity & ONE_LAW_GUIDE Micro-Witnesses
# =============================================================================


def build_energy_rigidity_witness(
    *,
    m_self: int = 8,
    m_shunt: int = 2,
    name: str = "energy_rigidity_oe_ol",
) -> TheiaCircuit:
    """Build a 2-node `(O_E, O_L)` energy-rigidity witness comparing Order-2 self-hold (`m_self`)
    against lateral pure-denominator shunt (`m_shunt`) at canonical Cost-and-Strain constants.
    """
    theia_check(1 <= int(m_self) <= 16 and 0 <= int(m_shunt) <= 16, "ZOO-OEOL-RANGE", "Multiplicities out of [0, 16]")
    row0 = [term_exact(+1, int(m_self), (0, 0))]
    if int(m_shunt) > 0:
        row0.append(term_exact(0, int(m_shunt), (1,)))
    row1 = [term_exact(+1, 4, (1,))]
    return build_csr_from_incoming(2, [row0, row1], sens_idx=(0, 1), mot_idx=(0,), name=name)


def audit_energy_rigidity_threshold(
    *,
    m_self: int = 8,
    m_shunt: int = 2,
    shunt_drive: Fraction | float | str = Fraction(1, 2),
) -> dict[str, Any]:
    """Certify exact `O_E / O_L` Order-2 rigidity vs. lateral-shunt plasticity separation.

    For `z_0' = g * m_self * z_0^2 / (g_L + g * (m_self * z_0^2 + m_shunt * z_1))`,
    the exact saddle-node survival threshold is `m_self >= 4 * (g_L + g * m_shunt * z_1) / g`.
    """
    z1 = coerce_exact_fraction(shunt_drive)
    theia_check(Fraction(0, 1) <= z1 <= Fraction(1, 1), "ZOO-OEOL-DRIVE", f"shunt_drive={z1} not in [0, 1]")
    eff_leak = GL_EXACT + G_EXACT * Fraction(int(m_shunt), 1) * z1
    m_crit = Fraction(4, 1) * eff_leak / G_EXACT
    rigid = Fraction(int(m_self), 1) >= m_crit
    csr = build_energy_rigidity_witness(m_self=m_self, m_shunt=m_shunt)
    incoming = csr_to_exact_incoming(csr)
    z_cur = [Fraction(3, 4), z1]
    for _ in range(8):
        z_cur = recon_step_exact(incoming, z_cur, [Fraction(0, 1), Fraction(0, 1)])["z_recon"]
        z_cur[1] = z1
    zf = np.array([0.75, float(z1)], dtype=np.float32)
    for _ in range(48):
        zf = recon_step_f32(csr, zf, None)["z_recon"]
        zf[1] = F32(float(z1))
    return {
        "m_self": int(m_self),
        "m_shunt": int(m_shunt),
        "shunt_drive_exact": format_exact_fraction(z1),
        "m_crit_exact": format_exact_fraction(m_crit),
        "is_rigid_above_saddle_node": bool(rigid),
        "terminal_z0_exact": format_exact_fraction(z_cur[0]),
        "terminal_z0_f32": float(zf[0]),
        "persistence_matches_theory": bool((float(zf[0]) > 0.15) == rigid),
    }


def build_six_var_transitive_witness() -> dict[str, Any]:
    """Minimal 6-variable Cost-and-Strain transitive inference micro-witness (`A -> B -> C` chain with
    dual inhibitory antagonists, verifying exact rational + `float32` propagation).
    """
    incoming = [
        [term_exact(+1, 8, (0, 0))],                                 # 0: A latch
        [term_exact(+1, 6, (0,)), term_exact(+1, 8, (1, 1))],        # 1: B mediator
        [term_exact(+1, 6, (1,)), term_exact(+1, 8, (2, 2))],        # 2: C transitive target
        [term_exact(0, 4, (0,)), term_exact(+1, 4, (3,))],           # 3: A-antagonist (shunted by A)
        [term_exact(0, 4, (1,)), term_exact(+1, 4, (4,))],           # 4: B-antagonist
        [term_exact(0, 4, (2,)), term_exact(+1, 4, (5,))],           # 5: C-antagonist
    ]
    csr = build_csr_from_incoming(6, incoming, sens_idx=(0, 3), mot_idx=(2, 5), name="six_var_transitive_witness")
    z = [Fraction(0, 1)] * 6
    for t in range(8):
        u = [Fraction(1, 2) if t < 3 else Fraction(0, 1)] + [Fraction(0, 1)] * 5
        z = recon_step_exact(incoming, z, u)["z_recon"]
    return {
        "csr": csr,
        "terminal_z_exact": [format_exact_fraction(v) for v in z],
        "terminal_z_f32": [float(F32(float(v))) for v in z],
        "transitive_chain_ignited": bool(z[0] > 0 and z[1] > 0 and z[2] > 0),
        "antagonists_silent": bool(z[3] == 0 and z[4] == 0 and z[5] == 0),
    }


def build_eleven_site_topology_differentiation_witness() -> dict[str, Any]:
    """Minimal 11-site uniform Cost-and-Strain graph demonstrating pure-topology role differentiation:
    identical local update law yields distinct steady-state magnitudes across hub, ring, and leaf sites.
    """
    # 0 = central hub, 1..5 = inner ring (mutual 2-cycles + hub), 6..10 = outer leaves fed by ring
    incoming: list[list[CircuitTerm]] = [[] for _ in range(11)]
    incoming[0] = [term_exact(+1, 2, (i,)) for i in range(1, 6)] + [term_exact(+1, 8, (0, 0))]
    for i in range(1, 6):
        nxt = 1 + (i % 5)
        prv = 1 + ((i - 2) % 5)
        incoming[i] = [
            term_exact(+1, 4, (0,)),
            term_exact(+1, 2, (nxt,)),
            term_exact(+1, 2, (prv,)),
            term_exact(+1, 8, (i, i)),
        ]
    for k in range(5):
        incoming[6 + k] = [term_exact(+1, 4, (1 + k,))]
    csr = build_csr_from_incoming(11, incoming, sens_idx=(0,), mot_idx=(6, 7, 8, 9, 10), name="eleven_site_diff_witness")
    z = [Fraction(0, 1)] * 11
    for t in range(7):
        u = [Fraction(1, 2) if t < 3 else Fraction(0, 1)] + [Fraction(0, 1)] * 10
        z = recon_step_exact(incoming, z, u)["z_recon"]
    hub_val = z[0]
    ring_val = z[1]
    leaf_val = z[6]
    return {
        "csr": csr,
        "hub_exact": format_exact_fraction(hub_val),
        "ring_exact": format_exact_fraction(ring_val),
        "leaf_exact": format_exact_fraction(leaf_val),
        "ring_symmetric": all(z[i] == ring_val for i in range(1, 6)),
        "leaves_symmetric": all(z[6 + k] == leaf_val for k in range(5)),
        "strictly_differentiated": bool(hub_val > 0 and ring_val > 0 and leaf_val > 0 and len({hub_val, ring_val, leaf_val}) == 3),
    }


def audit_glare_invariant_weber_contrast(
    x_a: Fraction | float | str = Fraction(3, 4),
    x_b: Fraction | float | str = Fraction(1, 4),
    glare_scales: Sequence[Fraction | float | str] = (Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)),
    *,
    mult: int = 8,
) -> dict[str, Any]:
    """Certify divisive Weber-contrast stability across multiplicative illumination (`glare_scales`):
    an opponent divisive node `S = m*(c*x_a - c*x_b)`, `D = m*(c*x_a + c*x_b)` saturates toward the
    pure Michelson contrast `(x_a - x_b) / (x_a + x_b)` as `c * m * (x_a + x_b) >> g_L / g`.
    """
    xa = coerce_exact_fraction(x_a)
    xb = coerce_exact_fraction(x_b)
    theia_check(xa > xb >= 0, "ZOO-WEBER-ORDER", "Expected x_a > x_b >= 0")
    ideal_contrast = (xa - xb) / (xa + xb)
    rows = []
    for sc_raw in glare_scales:
        c = coerce_exact_fraction(sc_raw)
        theia_check(c > 0, "ZOO-WEBER-SCALE", "Glare scale must be positive")
        s_val = Fraction(int(mult), 1) * (c * xa - c * xb)
        d_val = Fraction(int(mult), 1) * (c * xa + c * xb)
        y_val = (G_EXACT * s_val) / (GL_EXACT + G_EXACT * d_val)
        z_val = noise_deadzone_exact(TAU_EXACT, y_val)
        rows.append({
            "scale_exact": format_exact_fraction(c),
            "y_exact": format_exact_fraction(y_val),
            "y_f32": float(F32(float(y_val))),
            "z_f32": float(F32(float(z_val))),
            "gap_to_michelson_f32": float(F32(float(ideal_contrast - y_val))),
        })
    gaps = [r["gap_to_michelson_f32"] for r in rows]
    return {
        "ideal_michelson_exact": format_exact_fraction(ideal_contrast),
        "ideal_michelson_f32": float(F32(float(ideal_contrast))),
        "rows": rows,
        "monotone_convergence_under_glare": all(gaps[i + 1] < gaps[i] for i in range(len(gaps) - 1)),
    }
