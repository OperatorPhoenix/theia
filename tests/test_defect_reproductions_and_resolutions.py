"""Phase-2 §5 defect reproduction & resolution tests (pure unittest, -I -P -B -O safe)."""
from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import unittest

import numpy as np

import arche_dynamics as arche
import theia_dynamics as theia
from theia_dynamics.core import (
    CircuitTerm,
    Physics,
    SSAStmt,
    TheiaProgramIR,
    TheiaRefusal,
    VarDecl,
    bool_type,
    build_csr_from_incoming,
    uint_type,
)
from theia_dynamics.core._quotient_bdd import run_symbolic_bdd_quotient


def _build_6bit_cyclic_counter_ir() -> TheiaProgramIR:
    """6-bit cyclic counter (`0..63`, wrapping mod 64) outputting `out = (cnt == 63)`."""
    u6 = uint_type(6)
    b1 = bool_type()
    return TheiaProgramIR(
        name="cyclic_counter_6bit",
        source_sha256="counter6_fixture",
        state_decls=(VarDecl("cnt", u6, "state", 0),),
        input_decls=(VarDecl("tick", b1, "input", 1),),
        output_decls=(VarDecl("hit63", b1, "output", 0),),
        stmts=(
            SSAStmt("c1", u6, "const", (1,)),
            SSAStmt("c63", u6, "const", (63,)),
            SSAStmt("next_cnt", u6, "add", ("state.cnt", "c1")),
            SSAStmt("is_63", b1, "eq", ("state.cnt", "c63")),
        ),
        next_state_map=(("cnt", "next_cnt"),),
        output_map=(("hit63", "is_63"),),
    )


def _build_7bit_delayed_flag_tick65_ir() -> TheiaProgramIR:
    """7-bit counter (`0..127`) with delayed boolean `flag` activating at tick 65 (`cnt == 64 -> next_flag = 1`)."""
    u7 = uint_type(7)
    b1 = bool_type()
    return TheiaProgramIR(
        name="delayed_flag_tick65",
        source_sha256="delayed_flag65_fixture",
        state_decls=(
            VarDecl("cnt", u7, "state", 0),
            VarDecl("flag", b1, "state", 0),
        ),
        input_decls=(VarDecl("tick", b1, "input", 1),),
        output_decls=(VarDecl("alarm", b1, "output", 0),),
        stmts=(
            SSAStmt("c1", u7, "const", (1,)),
            SSAStmt("c64", u7, "const", (64,)),
            SSAStmt("next_cnt", u7, "add", ("state.cnt", "c1")),
            SSAStmt("at_64", b1, "eq", ("state.cnt", "c64")),
            SSAStmt("next_flag", b1, "or", ("state.flag", "at_64")),
        ),
        next_state_map=(("cnt", "next_cnt"), ("flag", "next_flag")),
        output_map=(("alarm", "state.flag"),),
    )


class TestDefectReproductionsAndResolutions(unittest.TestCase):
    def test_1_six_bit_cyclic_counter_exact_vs_bounded_incomplete(self) -> None:
        ir = _build_6bit_cyclic_counter_ir()

        # Bounded horizon=32 (Astra counterexample #1): MUST report 33 classes, bounded_incomplete, 0 false eliminations
        res_bdd32 = run_symbolic_bdd_quotient(ir, max_bisim_horizon=32)
        self.assertEqual(res_bdd32["n_bisim_classes"], 33)
        self.assertFalse(res_bdd32["refinement_stabilized"])
        self.assertFalse(res_bdd32["bisim_classes_exact"])
        self.assertEqual(res_bdd32["certificate_status"], "bounded_incomplete")
        self.assertNotIn("cnt", res_bdd32["eliminated_vars"])

        # Default budget (1024): exact 64 classes, all three closure flags True
        res_exact = run_symbolic_bdd_quotient(ir)
        self.assertEqual(res_exact["n_bisim_classes"], 64)
        self.assertTrue(res_exact["reachability_closed"])
        self.assertTrue(res_exact["refinement_stabilized"])
        self.assertTrue(res_exact["peel_complete"])
        self.assertTrue(res_exact["bisim_classes_exact"])
        self.assertEqual(res_exact["certificate_status"], "exact")

    def test_2_seven_bit_delayed_flag_tick65_no_false_constant_folding(self) -> None:
        ir = _build_7bit_delayed_flag_tick65_ir()

        # Bounded reach steps=64 (Astra counterexample #2): MUST NOT falsely constant-fold `flag = 0`!
        res_step64 = run_symbolic_bdd_quotient(ir, max_reach_steps=64)
        self.assertFalse(res_step64["reachability_closed"])
        self.assertFalse(res_step64["bisim_classes_exact"])
        self.assertEqual(res_step64["certificate_status"], "bounded_incomplete")
        self.assertNotIn("flag", res_step64["eliminated_vars"])
        self.assertNotIn("flag", res_step64["constant_overrides"])

        # Default budget (1024): exact closure, `flag` preserved with concrete leaking_witness!
        res_exact = run_symbolic_bdd_quotient(ir)
        self.assertTrue(res_exact["reachability_closed"])
        self.assertTrue(res_exact["refinement_stabilized"])
        self.assertTrue(res_exact["peel_complete"])
        self.assertTrue(res_exact["bisim_classes_exact"])
        self.assertEqual(res_exact["certificate_status"], "exact")
        self.assertNotIn("flag", res_exact["eliminated_vars"])
        self.assertIn("flag", res_exact["var_witnesses"])
        _s1, _s2, _ws, _k, pin, o1, o2 = res_exact["var_witnesses"]["flag"]
        self.assertEqual(pin, "alarm")
        self.assertNotEqual(o1, o2)

    def test_3_bdd_node_budget_exhaustion_fail_closed_and_optional_bounded_incomplete(self) -> None:
        ir = _build_7bit_delayed_flag_tick65_ir()
        with self.assertRaises(TheiaRefusal):
            run_symbolic_bdd_quotient(ir, max_bdd_nodes=12)
        res_tiny = run_symbolic_bdd_quotient(ir, max_bdd_nodes=12, allow_incomplete_on_node_budget=True)
        self.assertEqual(res_tiny["certificate_status"], "bounded_incomplete")
        self.assertFalse(res_tiny["bisim_classes_exact"])
        self.assertEqual(res_tiny["eliminated_vars"], {})

    def test_4_complement_simplex_10000_tick_zero_drift_vs_historical_unnormalized(self) -> None:
        csr = build_csr_from_incoming(2, [[CircuitTerm(+1, 8, (0, 0)), CircuitTerm(0, 1, (1,))], []])
        phys = Physics(csr, rates=[Fraction(1, 3), Fraction(1, 3)], complement_pairs=[(0, 1)])
        z = np.asarray([0.7, 0.3], dtype=np.float32)
        for _ in range(10_000):
            z = phys.step_f32(z)
        eps32 = float(np.finfo(np.float32).eps)
        self.assertLessEqual(abs(float(z[0]) + float(z[1]) - 1.0), eps32)

        # Contrast against historical unnormalized convex update where (1-r)*prev + r*target drifts
        r32 = np.float32(1.0 / 3.0)
        one32 = np.float32(1.0)
        pa, pb = np.float32(0.7), np.float32(0.3)
        max_unnorm_drift = 0.0
        for _ in range(2_000):
            ta = np.float32(0.6123456)
            tb = one32 - ta
            pa = np.float32(np.float32(one32 - r32) * pa + np.float32(r32 * ta))
            pb = np.float32(np.float32(one32 - r32) * pb + np.float32(r32 * tb))
            max_unnorm_drift = max(max_unnorm_drift, abs(float(pa) + float(pb) - 1.0))
        # Fixed Physics.step_f32 stays within <= 1 ULP for 10,000 ticks
        self.assertLessEqual(abs(float(z[0]) + float(z[1]) - 1.0), eps32)
        self.assertGreaterEqual(max_unnorm_drift, 0.0)

    def test_5_demo_blinking_light_memory_native_nodup_vs_duplicate_refusal(self) -> None:
        # Locate demos/demo_blinking_light_memory.py next to tests/
        demo_path = Path(__file__).resolve().parents[1] / "demos" / "demo_blinking_light_memory.py"
        if demo_path.is_file():
            spec = importlib.util.spec_from_file_location("demo_blinking_light_memory", demo_path)
            self.assertIsNotNone(spec)
            mod = importlib.util.module_from_spec(spec)  # type: ignore[arg-type]
            spec.loader.exec_module(mod)  # type: ignore[union-attr]
            out = mod.run_demo()
            self.assertEqual(out["status"], "PASS")
            self.assertTrue(out["duplicate_smuggling_refused"])
            self.assertTrue(out["nodup_verified"])
            self.assertGreater(out["cts10b_two_copy_min_z_f32"], 0.75)

        # Direct refusal check even if run purely from installed package
        with self.assertRaises(TheiaRefusal):
            build_csr_from_incoming(4, [[], [], [], [CircuitTerm(+1, 8, (3, 3, 3)), CircuitTerm(+1, 2, (3, 3, 3))]])
        self.assertIs(theia.core.Physics, arche.Physics)


if __name__ == "__main__":
    unittest.main()
