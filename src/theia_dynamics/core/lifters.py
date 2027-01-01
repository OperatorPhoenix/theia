"""theia_dynamics.core.lifters -- Delegates all 8 domain-blind lifters to `arche_dynamics.lifters` and layers `NonNegativeChartManifest`."""
from __future__ import annotations

from dataclasses import dataclass

import arche_dynamics as arche
from arche_dynamics.lifters import (
    CLIQUE_REVERSAL_SHUNT_DENOM_THRESHOLD,
    DEFAULT_CONSERVED_CLIQUE_SHUNT_MULT,
    MAX_DEG_IN,
    MAX_TUPLE_MULT,
    ChartSheet,
    NonNegativeAssembler,
    NonNegativeChartAssembler,
    build_curvature_revision_network,
    build_energy_arousal_gate,
    capability_diode,
    circulant_pairs,
    decode_signed_dual_rail,
    delay_ladder,
    dual_rail_signed_pair,
    encode_signed_dual_rail,
    impedance_adapter_diode,
    phase_ring,
    quorum_tree,
    quorum_tree_latency,
    ratiometric_drive,
    sheaf_lag_fiber,
    simplex_reservoir,
    weber_ratiometric_gauge,
)


@dataclass
class NonNegativeChartManifest:
    """Structural manifest & probe index for a compiled non-negative hypergraph."""

    name: str
    grid_side: int
    n_columns: int
    n_frontier_rings: int
    n_proto_charts: int
    n_coords: int
    n_edges: int
    max_deg_in: int
    tier_counts: dict[str, int]
    chart_counts: dict[str, int]
    coord_charts: tuple[str, ...]
    coord_blocks: tuple[str, ...]
    structural_latch_coords: tuple[int, ...]
    frontier_latch_coords: tuple[int, ...]
    proto_nucleation_coords: tuple[int, ...]
    dormant_coords: tuple[int, ...]
    higher_chart_coords: tuple[int, ...]
    action_plan_coords: tuple[int, ...]
    sleep_replay_coords: tuple[int, ...]
    sleep_prune_coords: tuple[int, ...]
    probe_indices: dict[str, int]
    compile_sec: float


__all__ = [
    "CLIQUE_REVERSAL_SHUNT_DENOM_THRESHOLD",
    "ChartSheet",
    "DEFAULT_CONSERVED_CLIQUE_SHUNT_MULT",
    "MAX_DEG_IN",
    "MAX_TUPLE_MULT",
    "NonNegativeAssembler",
    "NonNegativeChartAssembler",
    "NonNegativeChartManifest",
    "arche",
    "build_curvature_revision_network",
    "build_energy_arousal_gate",
    "capability_diode",
    "circulant_pairs",
    "decode_signed_dual_rail",
    "delay_ladder",
    "dual_rail_signed_pair",
    "encode_signed_dual_rail",
    "impedance_adapter_diode",
    "phase_ring",
    "quorum_tree",
    "quorum_tree_latency",
    "ratiometric_drive",
    "sheaf_lag_fiber",
    "simplex_reservoir",
    "weber_ratiometric_gauge",
]
