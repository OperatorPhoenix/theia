"""Demo 3: The Universal 6/11 Headroom Rim & Blind Forest Tomography vs. K3 Hodge-Curl Alarm.

Demonstrates two signature laws formalized in Lean 4:
  1. Universal 6/11 Rim: An m = 8 quadratic latch holds cleanly at external shunt load D_ext = 5/11
     and collapses strictly to 0 at D_ext = 7/11.
  2. Bipartition-Free Forest Tomography vs. K3 Cycle-Birth Alarm:
     - On a 3-node path forest (no cycles), scalar determinant probes (L, L_i, L_ij) recover every
       diagonal width and off-diagonal coupling WITHOUT knowing the tree's 2-coloring.
     - Adding the closing chord (0, 2) creates a K3 triangle whose determinant jumps above the
       matching polynomial by exact +2 * gamma_01 * gamma_12 * gamma_20, completely invariant to
       every unary diagonal shift (w0, w1, w2).
"""
from __future__ import annotations

from fractions import Fraction
import json

import numpy as np

from theia_dynamics.core import CircuitTerm, Physics, build_csr_from_incoming, theia_check


def _sylvester_forest_reconstruct(M: np.ndarray) -> np.ndarray:
    """Reconstruct a strictly diagonally dominant bipartite matrix M from scalar determinants alone."""
    n = M.shape[0]
    L = float(np.linalg.det(M))
    Li = np.array([float(np.linalg.det(M + np.eye(n)[i : i + 1].T @ np.eye(n)[i : i + 1])) for i in range(n)])
    C = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        C[i, i] = Li[i] / L - 1.0
        for j in range(i + 1, n):
            Eij = np.zeros((n, n), dtype=np.float64)
            Eij[i, i] = 1.0
            Eij[j, j] = 1.0
            Lij = float(np.linalg.det(M + Eij))
            mag = float(np.sqrt(max(0.0, (Li[i] * Li[j] - L * Lij) / (L * L))))
            C[i, j] = mag
            C[j, i] = mag
    B = np.linalg.inv(C)
    M_rec = np.diag(np.diag(B)) - (B - np.diag(np.diag(B)))
    return M_rec


def run_demo() -> dict:
    # 1. Universal tau=0 6/11 headroom (shifting strictly below 6/11 via Delta(tau)=1+8*tau for tau>0) rim on m=8 quadratic latch (exact 1-step contraction + 40-tick f32 settling)
    def run_shunt_load(d_ext: Fraction) -> tuple[Fraction, float]:
        inc = [[CircuitTerm(+1, 8, (0, 0)), CircuitTerm(0, 1, (1,))], []]
        plan = Physics(build_csr_from_incoming(2, inc, name="rim_test"))
        z_ex = plan.step_exact([Fraction(3, 4), d_ext], [Fraction(0), Fraction(0)])[0]
        zf = np.array([0.75, float(d_ext)], dtype=np.float32)
        u0 = np.zeros(2, dtype=np.float32)
        for _ in range(40):
            zf = plan.step_f32(zf, u0)
            zf[1] = np.float32(float(d_ext))
        return z_ex, float(zf[0])

    z_below_ex, z_below = run_shunt_load(Fraction(5, 11))
    z_above_ex, z_above = run_shunt_load(Fraction(7, 11))
    theia_check(z_below_ex > Fraction(1, 2) and z_below > 0.5, "DEMO3-RIM-BELOW", f"Failed to hold at 5/11: {z_below}")
    theia_check(z_above_ex < Fraction(3, 4) and z_above < 0.01, "DEMO3-RIM-ABOVE", f"Failed to collapse at 7/11: {z_above}")

    # 2. Bipartition-free blind forest tomography (3-node path: 0 -- 1 -- 2)
    M_forest = np.array([[4.0, 1.0, 0.0], [1.0, 5.0, 1.5], [0.0, 1.5, 4.0]], dtype=np.float64)
    M_rec = _sylvester_forest_reconstruct(M_forest)
    tomo_err = float(np.max(np.abs(M_rec - M_forest)))
    theia_check(tomo_err < 1e-11, "DEMO3-FOREST-ERR", f"Forest reconstruction error {tomo_err}")

    # 3. K3 triangle Hodge-curl cycle-birth alarm (invariant under diagonal shifts!)
    g01, g12, g20 = 1.0, 1.5, 0.75

    def k3_defect(w0: float, w1: float, w2: float) -> float:
        M3 = np.array([[w0, g01, g20], [g01, w1, g12], [g20, g12, w2]], dtype=np.float64)
        matching = w0 * w1 * w2 - w0 * g12**2 - w1 * g20**2 - w2 * g01**2
        return float(np.linalg.det(M3) - matching)

    d_a = k3_defect(4.0, 5.0, 4.0)
    d_b = k3_defect(0.0, 0.0, 0.0)
    expected_curl = 2.0 * g01 * g12 * g20
    theia_check(abs(d_a - expected_curl) < 1e-12 and abs(d_b - expected_curl) < 1e-12, "DEMO3-K3-CURL", "K3 curl mismatch")

    return {
        "demo": "demo_six_elevenths_rim_and_forest_tomography",
        "status": "PASS",
        "latch_at_5_over_11": round(z_below, 5),
        "latch_at_7_over_11": round(z_above, 5),
        "forest_tomography_max_err": tomo_err,
        "k3_hodge_curl_defect": d_a,
        "k3_zero_width_defect": d_b,
        "expected_2_gamma_prod": expected_curl,
        "honest_limit": (
            "Bipartition-free M-matrix tomography requires an acyclic/bipartite strictly diagonally "
            "dominant support; once an odd cycle K3 forms, scalar unary probes cannot decompose the "
            "oriented-loop curl term 2*gamma_01*gamma_12*gamma_20 without direct cycle-breaking probes."
        ),
    }


if __name__ == "__main__":
    print(json.dumps(run_demo(), indent=2))
