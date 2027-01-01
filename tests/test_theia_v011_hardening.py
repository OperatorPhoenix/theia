"""Hardening regression tests for theia v0.1.1 (B2 exact dyadic / outward enclosures, B4 admission)."""
from __future__ import annotations

from fractions import Fraction
import unittest

import numpy as np
import theia_dynamics as theia
from theia_dynamics.core import _microscope_inverse as mi
from theia_dynamics.core import _microscope_stress_recovery as msr
from theia_dynamics.core import _steering_safety as ss
from theia_dynamics.core import _steering_sturm as st
from theia_dynamics.core.schema import CircuitTerm, TheiaRefusal, build_csr_from_incoming
from theia_dynamics.studio import core_api as capi


class TestTheiaV011Hardening(unittest.TestCase):
    def test_version_is_0_1_2(self) -> None:
        self.assertEqual(theia.__version__, "0.1.6")

    def test_steering_safety_exact_dyadic_no_truncation_and_refusals(self) -> None:
        # 2^-30 MUST NOT snap to 0 (v0.1.0 defect with limit_denominator(1<<24))
        self.assertEqual(ss._to_frac(2.0 ** -30), Fraction(1, 1 << 30))
        self.assertEqual(ss._to_frac(2.0 ** -44), Fraction(1, 1 << 44))
        self.assertEqual(msr._to_frac(2.0 ** -44), Fraction(1, 1 << 44))
        self.assertEqual(capi.parse_frac(2.0 ** -44), Fraction(1, 1 << 44))

        # Reject bool and non-finite inputs
        for bad in (True, False, float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(ValueError):
                ss._to_frac(bad)

        # Outward dyadic rounding encloses exact value soundly
        x = Fraction(1, 3)
        lo = ss._round_out_dyadic(x, up=False, scale=1 << 40)
        hi = ss._round_out_dyadic(x, up=True, scale=1 << 40)
        self.assertLessEqual(lo, x)
        self.assertLessEqual(x, hi)

        # _step_exact_arbitrary_mult default is exact (cap_den=None, round_mode="exact")
        inc = [[CircuitTerm(1, 8, (0, 0))]]
        z_exact = ss._step_exact_arbitrary_mult(inc, [Fraction(3, 4)], [Fraction(0)])
        self.assertEqual(len(z_exact), 1)
        self.assertIsInstance(z_exact[0], Fraction)

    def test_noninterference_exact_leak_not_erased(self) -> None:
        inc_leak = [[CircuitTerm(0, 1, (1,))], [CircuitTerm(1, 8, (1, 1))]]
        rep = mi.audit_noninterference_and_capability_diodes(
            inc_leak, low_nodes=[0], high_nodes=[1], capability_keys=[], async_steps=4
        )
        self.assertFalse(rep["noninterference_certified"])

    def test_physics_delegation_rejects_nan_inf_bool(self) -> None:
        inc = [[CircuitTerm(1, 8, (0, 0))], [CircuitTerm(1, 4, (0,))]]
        csr = build_csr_from_incoming(2, inc, sens_idx=[0], mot_idx=[1], name="theia_v011")
        phys = theia.Physics(csr)
        for bad in ([float("nan"), 0.0], [float("inf"), 0.0], [True, False]):
            with self.assertRaises(TheiaRefusal):
                phys.step_f32(bad)


if __name__ == "__main__":
    unittest.main()
