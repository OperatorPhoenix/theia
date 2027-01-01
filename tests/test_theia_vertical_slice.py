"""Vertical-slice integration tests for THEIA on ARCHĒ (`arche-dynamics`, pure unittest)."""
from __future__ import annotations

from fractions import Fraction
import unittest

import numpy as np

import arche_dynamics as arche
import theia_dynamics as theia
from theia_dynamics.core import (
    CircuitTerm,
    NonNegativeChartManifest,
    Physics,
    build_csr_from_incoming,
    microscope,
    quotient,
    recon_step_exact,
    recon_step_f32,
    steering_and_repair,
)
from theia_dynamics.zoo import (
    SYSTEM_ZOO_REGISTRY,
    evaluate_representation_obstructions,
    simulate_wrong_medicine_backfire,
    verify_all_neuro_microcircuits,
    verify_exact_cross_domain_twin_bisimulations,
)


class TestTheiaVerticalSliceOnArche(unittest.TestCase):
    def test_1_one_canonical_physics_delegation_to_arche(self) -> None:
        self.assertIs(theia.core.Physics, arche.Physics)
        self.assertIs(theia.core.FastReconStepperF32, arche.FastReconStepperF32)
        self.assertIs(theia.core.recon_step_exact, arche.recon_step_exact)
        self.assertIs(theia.core.recon_step_f32, arche.recon_step_f32)
        self.assertIs(theia.core.build_csr_from_incoming, arche.build_csr_from_incoming)
        self.assertIs(theia.core.TheiaRefusal, arche.ArcheRefusal)
        self.assertIs(theia.core.theia_check, arche.arche_check)
        self.assertIs(theia.core.lifters.quorum_tree_latency, arche.quorum_tree_latency)
        self.assertIsNotNone(NonNegativeChartManifest)

    def test_2_four_level_quotient_hierarchy_witness_backed(self) -> None:
        rep = quotient.audit_four_level_quotient_hierarchy()
        self.assertTrue(rep["witness_backed"])
        self.assertTrue(rep["level0_summary_collision_witnessed"])
        self.assertTrue(rep["level1_equitable_span_zero_drift"])
        self.assertTrue(rep["level2_shared_wiring_leader_breaks_mean_quotient"])
        self.assertTrue(rep["level3_compensated_unscaled_macro_zero_residual"])

    def test_3_24_system_zoo_twins_obstructions_and_wrong_medicine(self) -> None:
        self.assertEqual(len(SYSTEM_ZOO_REGISTRY), 24)
        twins = verify_exact_cross_domain_twin_bisimulations()
        self.assertGreaterEqual(len(twins), 2)
        self.assertTrue(all(t["zero_drift_bisimulation"] for t in twins))

        obs = evaluate_representation_obstructions()
        self.assertEqual(obs["n_obstructions_proved_and_measured"], 4)
        q_obs = [o for o in obs["obstructions"] if o["id"] == "obs03_single_hop_4way_coincidence"][0]
        self.assertIn("2L - 1", q_obs["required_lift_or_boundary"])
        self.assertNotIn("+1..+L", q_obs["required_lift_or_boundary"])

        wm = simulate_wrong_medicine_backfire("bio_cytokine_immune_storm", ticks=8)
        self.assertIsInstance(wm, dict)

    def test_4_four_standalone_neuro_microcircuits(self) -> None:
        res = verify_all_neuro_microcircuits()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["n_microcircuits"], 4)
        self.assertEqual(res["apical_dark_hallucination"], "0")
        self.assertEqual(res["knowledge_action_gap_closed_motor"], "0")

    def test_5_microscope_tomography_plinko_and_pearl_cbf_steering(self) -> None:
        csr = build_csr_from_incoming(
            3,
            [
                [CircuitTerm(+1, 8, (0, 0)), CircuitTerm(0, 2, (1,))],
                [CircuitTerm(+1, 6, (0,))],
                [CircuitTerm(+1, 6, (1,)), CircuitTerm(0, 2, (0,))],
            ],
            sens_idx=(0,),
            mot_idx=(2,),
            name="theia_slice_probe",
        )
        z0 = np.asarray([0.75, 0.5, 0.25], dtype=np.float32)
        r32 = recon_step_f32(csr, z0, np.asarray([0.1], dtype=np.float32))
        self.assertLess(r32["max_force_balance_residual"], 1e-6)
        self.assertTrue(hasattr(microscope, "certify_dark_persistent_cores"))
        self.assertTrue(hasattr(steering_and_repair, "apply_pearl_do_surgery"))
        self.assertTrue(hasattr(steering_and_repair, "synthesize_qp_free_cbf_shield"))
        self.assertTrue(hasattr(steering_and_repair, "run_pearl_counterfactual_twin"))

        # Verify Pearl do(X) surgery and QP-free CBF shield execute cleanly on a 3-node circuit
        do_res = steering_and_repair.apply_pearl_do_surgery(
            csr,
            z_init=[Fraction(3, 4), Fraction(1, 2), Fraction(1, 4)],
            do_targets={1: Fraction(0, 1)},
            steps=4,
        )
        self.assertIsInstance(do_res, dict)
        cbf_res = steering_and_repair.synthesize_qp_free_cbf_shield(csr, actuator_coord=2, hazard_coord=0)
        self.assertIsInstance(cbf_res, dict)

        # Verify tomography and K3 Hodge-curl symbols are present on microscope
        self.assertTrue(hasattr(microscope, "bipartition_free_forest_tomography"))
        self.assertTrue(hasattr(microscope, "detect_unary_invariant_hodge_triangle_curl"))
        self.assertTrue(hasattr(microscope, "certify_sheaf_hodge"))


if __name__ == "__main__":
    unittest.main()
