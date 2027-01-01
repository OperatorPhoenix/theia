"""THEIA Representation Zoo (`theia.zoo`).

Exposes:
  - `theia.zoo.systems`: 24 cross-domain `TheiaCircuit` systems (`SYSTEM_ZOO_REGISTRY`), `Physics`
    multi-rate/simplex execution plans, arousal/curvature witnesses, and
    minimal-inference & Weber-contrast micro-witnesses;
  - `theia.zoo.morphologies`: 10D label-invariant fingerprinting, blind `K* = 7` morphology discovery,
    exact cross-domain twin bisimulations, representation-boundary proofs,
    wrong-medicine backfire lab, and clean v1 SHA-256 `zoo_release_receipt`;
  - `theia.zoo.basins`: Coupled Decision-Basin Atlas reference substrate & 5 adversarial zero-shortcut gates.
"""
from __future__ import annotations

from .morphologies import (
    classify_empirical_system_blind,
    discover_emergent_morphologies,
    evaluate_representation_obstructions,
    extract_domain_blind_fingerprint,
    simulate_wrong_medicine_backfire,
    verify_exact_cross_domain_twin_bisimulations,
    zoo_release_receipt,
)
from .basins import (
    compile_coupled_basin_atlas,
    verify_coupled_basin_five_adversarial_gates,
)
from .neuro_microcircuits import (
    build_apical_basal_firewall_microcircuit,
    build_knowledge_action_gap_microcircuit,
    build_two_regime_sleep_microcircuit,
    build_weber_photoreceptor_microcircuit,
    verify_all_neuro_microcircuits,
)
from .systems import (
    LATCH_SEPARATRIX_APPROX,
    STRUCTURAL_MORPHOLOGIES_SCHEMA_VERSION,
    SYSTEM_ZOO_BY_ID,
    SYSTEM_ZOO_REGISTRY,
    ZooNodeSpec,
    ZooSystemSpec,
    audit_energy_rigidity_threshold,
    audit_glare_invariant_weber_contrast,
    build_24_system_zoo_registry,
    build_eleven_site_topology_differentiation_witness,
    build_energy_rigidity_witness,
    build_six_var_transitive_witness,
    compile_zoo_csr,
    compile_zoo_physics_plan,
    evaluate_single_zoo_system,
    rollout_multirate_exact,
    rollout_multirate_f32,
    step_multirate_exact,
    zoo_system_to_studio_preset,
)

__all__ = [
    # Systems & Micro-Witnesses
    "STRUCTURAL_MORPHOLOGIES_SCHEMA_VERSION",
    "LATCH_SEPARATRIX_APPROX",
    "ZooNodeSpec",
    "ZooSystemSpec",
    "step_multirate_exact",
    "rollout_multirate_exact",
    "rollout_multirate_f32",
    "compile_zoo_csr",
    "compile_zoo_physics_plan",
    "build_24_system_zoo_registry",
    "SYSTEM_ZOO_REGISTRY",
    "SYSTEM_ZOO_BY_ID",
    "evaluate_single_zoo_system",
    "zoo_system_to_studio_preset",
    "build_energy_rigidity_witness",
    "audit_energy_rigidity_threshold",
    "build_six_var_transitive_witness",
    "build_eleven_site_topology_differentiation_witness",
    "audit_glare_invariant_weber_contrast",
    # Morphologies, Twins, Obstructions & Receipts
    "extract_domain_blind_fingerprint",
    "discover_emergent_morphologies",
    "classify_empirical_system_blind",
    "verify_exact_cross_domain_twin_bisimulations",
    "evaluate_representation_obstructions",
    "simulate_wrong_medicine_backfire",
    "zoo_release_receipt",
    # Decision-Basin Atlas
    "compile_coupled_basin_atlas",
    "verify_coupled_basin_five_adversarial_gates",
    # Standalone Neuroscience Microcircuits
    "build_weber_photoreceptor_microcircuit",
    "build_apical_basal_firewall_microcircuit",
    "build_two_regime_sleep_microcircuit",
    "build_knowledge_action_gap_microcircuit",
    "verify_all_neuro_microcircuits",
]
