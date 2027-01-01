"""theia_dynamics.core.quotient -- Unified Four-Pillar Exact Quotient & Compression Facade.

Unifies all four exact compression & bisimulation engines under one domain-blind interface:
  1. Pillar 1 (`_quotient_bdd`): Hash-consed shared ROBDD symbolic reachability, `E_inf` Mealy
     partition-refinement bisimulation, and `sat_one` shortest `leaking_witness` engine.
  2. Pillar 2 (`_quotient_lumpability`): Clone-collapse equitability, shunt-contracted perturbation
     bounds, CEGAR macro splitting, Hoel `CE 2.0` emergence, episode-order curl, and mirror coverings.
  3. Pillar 3 (`_quotient_gluing`): Compositional chart-gluing datasheets (`RATIONAL-CELL`/`RC-G-BERN`),
     origin `Order-1` Jacobian contraction, dark-horizon auditing, Koopman eigenfunctions & Kadanoff RG.
  4. Pillar 4 (`_quotient_trace`): Exact `Fraction(0)`-drift Cost-Strain event-trace quotient compiler
     mapping arbitrary event-block streams onto `10..20`-node THEIA circuit schematics.

Zero bare `assert` statements (`-B -O`-safe; fails closed via `theia_check` / `TheiaRefusal`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Literal, Mapping, Sequence

from ._quotient_bdd import (
    DEFAULT_MAX_BDD_NODES,
    REFUSAL_BDD_BUDGET_EXCEEDED,
    SymbolicBDDManager,
    SymbolicMachineBDD,
    compile_ir_to_symbolic_bdd,
    run_symbolic_bdd_quotient,
)
from ._quotient_gluing import (
    audit_cascaded_dark_horizon_and_control_orthogonality,
    audit_kadanoff_rg_block_lumpability,
    audit_origin_order1_jacobian_and_strong_loops,
    audit_reciprocal_koopman_eigenfunction,
    compose_circuit_chart_datasheets,
    enclose_circuit_chart_rational,
    issue_circuit_chart_datasheet,
    verify_circuit_chart_gluing,
)
from ._quotient_lumpability import (
    audit_clone_collapse_and_equitability,
    audit_episode_order_commutator_curl,
    audit_incidence_binding_coverage,
    audit_syntactic_vs_differential_liveness,
    build_equivariant_block_incidence,
    build_mirror_equivariant_covering_incidence,
    cegar_split_macro_partition,
    certify_circuit_macro_emergence,
    compute_shunt_contracted_perturbation_bound,
)
from ._quotient_trace import (
    CostStrainTurnBlock,
    DEFAULT_CLIFF_THRESHOLD_EXACT,
    DEFAULT_MAX_QUOTIENT_ROLES,
    compile_turn_blocks_to_cost_strain_quotient,
)
from .program_ir import TheiaProgramIR
from .schema import TheiaCircuit, TheiaRefusal, coerce_circuit, theia_check


@dataclass(frozen=True)
class QuotientReport:
    """Unified summary envelope returned by `quotient_dispatch`."""

    pillar: str
    mode: str
    payload: dict[str, Any]


def quotient_dispatch(
    target: Any,
    *,
    mode: Literal["auto", "bdd", "lumpability", "gluing", "trace"] = "auto",
    **kwargs: Any,
) -> QuotientReport:
    """Dispatch an exact quotient / compression audit across all four pillars.

    - `TheiaProgramIR` (or `mode="bdd"`): Pillar 1 (`run_symbolic_bdd_quotient`),
    - `TheiaCircuit` / CSR-like (or `mode="lumpability"` / `"gluing"`): Pillar 2 (`audit_clone_collapse_and_equitability`
      + `audit_syntactic_vs_differential_liveness`) or Pillar 3 (`audit_origin_order1_jacobian_and_strong_loops`),
    - `Sequence[CostStrainTurnBlock | Mapping]` (or `mode="trace"`): Pillar 4 (`compile_turn_blocks_to_cost_strain_quotient`).
    """
    theia_check(
        mode in ("auto", "bdd", "lumpability", "gluing", "trace"),
        "QUOTIENT-MODE",
        f"Unsupported quotient mode={mode!r}",
    )

    if mode == "bdd" or (mode == "auto" and isinstance(target, TheiaProgramIR)):
        theia_check(isinstance(target, TheiaProgramIR), "QUOTIENT-BDD-TARGET", "mode='bdd' requires a TheiaProgramIR")
        return QuotientReport(
            pillar="symbolic_bdd",
            mode="bdd",
            payload=run_symbolic_bdd_quotient(target, **kwargs),
        )

    if mode == "trace" or (
        mode == "auto"
        and isinstance(target, Sequence)
        and not isinstance(target, (str, bytes))
        and (len(target) == 0 or isinstance(target[0], (CostStrainTurnBlock, Mapping)))
    ):
        return QuotientReport(
            pillar="cost_strain_trace",
            mode="trace",
            payload=compile_turn_blocks_to_cost_strain_quotient(target, **kwargs),
        )

    if mode == "gluing":
        csr = coerce_circuit(target)
        return QuotientReport(
            pillar="chart_gluing",
            mode="gluing",
            payload=audit_origin_order1_jacobian_and_strong_loops(csr, **kwargs),
        )

    if mode == "lumpability" or mode == "auto":
        csr = coerce_circuit(target)
        col_groups = kwargs.get("column_groups")
        if col_groups is None and csr.n_coords >= 2:
            col_groups = [[i] for i in range(csr.n_coords)]
        clone_out = (
            audit_clone_collapse_and_equitability(csr, col_groups)
            if col_groups is not None and len(col_groups) >= 2
            else None
        )
        return QuotientReport(
            pillar="graph_lumpability",
            mode="lumpability",
            payload={
                "clone_collapse": clone_out,
                "liveness": audit_syntactic_vs_differential_liveness(csr),
                "origin_jacobian": audit_origin_order1_jacobian_and_strong_loops(csr),
            },
        )

    raise TheiaRefusal(f"THEIA[QUOTIENT-DISPATCH]: Unsupported target type {type(target).__name__}")


__all__ = [
    "CostStrainTurnBlock",
    "DEFAULT_CLIFF_THRESHOLD_EXACT",
    "DEFAULT_MAX_BDD_NODES",
    "DEFAULT_MAX_QUOTIENT_ROLES",
    "QuotientReport",
    "REFUSAL_BDD_BUDGET_EXCEEDED",
    "SymbolicBDDManager",
    "SymbolicMachineBDD",
    "audit_cascaded_dark_horizon_and_control_orthogonality",
    "audit_clone_collapse_and_equitability",
    "audit_episode_order_commutator_curl",
    "audit_incidence_binding_coverage",
    "audit_kadanoff_rg_block_lumpability",
    "audit_origin_order1_jacobian_and_strong_loops",
    "audit_reciprocal_koopman_eigenfunction",
    "audit_syntactic_vs_differential_liveness",
    "build_equivariant_block_incidence",
    "build_mirror_equivariant_covering_incidence",
    "cegar_split_macro_partition",
    "certify_circuit_macro_emergence",
    "compile_ir_to_symbolic_bdd",
    "compile_turn_blocks_to_cost_strain_quotient",
    "compose_circuit_chart_datasheets",
    "compute_shunt_contracted_perturbation_bound",
    "enclose_circuit_chart_rational",
    "issue_circuit_chart_datasheet",
    "quotient_dispatch",
    "run_symbolic_bdd_quotient",
    "audit_four_level_quotient_hierarchy",
    "verify_circuit_chart_gluing",
]


def audit_four_level_quotient_hierarchy() -> dict[str, Any]:
    """Return witness-backed verification across the non-linear 4-level quotient partial order (`CTS_05/08/11/13`).

    - Level 0 (`CTS_05b`): lossy 10D summary histogram collides on Chain vs Fork (`t=2` divergence, split by CEGAR).
    - Level 1 (`CTS_05a`/`CTS_08b`): equitable diagonal subspace exact span (`N_A != N_B`), yet off-diagonal stays split.
    - Level 2 (`CTS_08a`/`CTS_11a`): shared incoming wiring contracts off-diagonal as `(1-r)^t`, yet breaks fiber-mean quotient on leaders.
    - Level 3 (`CTS_11b`/`CTS_11c`/`CTS_13b`): exact all-state behavioral quotient congruence (unscaled macro `G_0` at `g/M^d_max` iff `M^(d_max-k_e)*m_e <= 8`).
    """
    from fractions import Fraction
    from .readout import recon_step_exact
    from .schema import CircuitTerm, G_EXACT, GL_EXACT, TAU_EXACT

    def _leaky_rollout(
        inc: Sequence[Sequence[CircuitTerm]],
        z0: Sequence[Fraction],
        rates: Sequence[Fraction],
        ticks: int,
        *,
        g: Fraction = G_EXACT,
    ) -> list[list[Fraction]]:
        cur = [Fraction(v) for v in z0]
        out = [list(cur)]
        for _ in range(ticks):
            step = recon_step_exact(inc, cur, g=g, g_l=GL_EXACT, tau=TAU_EXACT)["z_recon"]
            cur = [(Fraction(1, 1) - r) * z + r * y for z, y, r in zip(cur, step, rates)]
            out.append(list(cur))
        return out

    def _hist_fp(inc: Sequence[Sequence[CircuitTerm]]) -> tuple[Any, ...]:
        in_deg = tuple(len(row) for row in inc)
        hist: dict[tuple[int, int, int], int] = {}
        self_loops = 0
        for idx, row in enumerate(inc):
            for e in row:
                k = (int(e.sign), len(e.factors), int(e.mult))
                hist[k] = hist.get(k, 0) + 1
                if idx in e.factors:
                    self_loops += 1
        return (len(inc), in_deg, tuple(sorted(hist.items())), self_loops)

    # Level 0 witness (CTS_05b): Chain vs Fork collide on coarse summary histogram yet diverge at t=2
    inc_chain: list[list[CircuitTerm]] = [
        [],
        [CircuitTerm(+1, 8, (0,))],
        [CircuitTerm(+1, 8, (1,))],
        [CircuitTerm(+1, 8, (3, 3)), CircuitTerm(0, 8, (2,))],
    ]
    inc_fork: list[list[CircuitTerm]] = [
        [],
        [CircuitTerm(+1, 8, (0,))],
        [CircuitTerm(+1, 8, (0,))],
        [CircuitTerm(+1, 8, (3, 3)), CircuitTerm(0, 8, (1,))],
    ]
    z0_cf = [Fraction(3, 4), Fraction(0), Fraction(0), Fraction(3, 4)]
    r_cf = [Fraction(1, 1)] * 4
    tr_chain = _leaky_rollout(inc_chain, z0_cf, r_cf, 2)
    tr_fork = _leaky_rollout(inc_fork, z0_cf, r_cf, 2)
    l0_collision = (_hist_fp(inc_chain) == _hist_fp(inc_fork)) and (tr_chain[2][3] != tr_fork[2][3])

    # Level 1 witness (CTS_05a): unequal-size equitable span N_A=2 vs N_B=3 over K=1 macro
    macro_l1 = [[CircuitTerm(+1, 8, (0, 0))]]
    inc_a = [[CircuitTerm(+1, 4, (0, 0)), CircuitTerm(+1, 4, (1, 1))] for _ in range(2)]
    inc_b = [
        [CircuitTerm(+1, 4, (0, 1)), CircuitTerm(+1, 4, (2, 2))],
        [CircuitTerm(+1, 4, (1, 2)), CircuitTerm(+1, 4, (0, 0))],
        [CircuitTerm(+1, 4, (2, 0)), CircuitTerm(+1, 4, (1, 1))],
    ]
    tr_m1 = _leaky_rollout(macro_l1, [Fraction(3, 4)], [Fraction(1, 2)], 3)
    tr_a1 = _leaky_rollout(inc_a, [Fraction(3, 4)] * 2, [Fraction(1, 2)] * 2, 3)
    tr_b1 = _leaky_rollout(inc_b, [Fraction(3, 4)] * 3, [Fraction(1, 2)] * 3, 3)
    l1_zero_drift = all(
        tr_a1[t][0] == tr_m1[t][0] and tr_b1[t][0] == tr_m1[t][0] for t in range(4)
    )

    # Level 2 witness (CTS_11a): shared-wiring leader latch contracts off-diagonal yet breaks fiber-mean quotient
    leader = [[CircuitTerm(+1, 8, (0, 0))], [CircuitTerm(+1, 8, (0, 0))]]
    ta = _leaky_rollout(leader, [Fraction(3, 4), Fraction(0, 1)], [Fraction(1, 2), Fraction(1, 2)], 2)
    tb = _leaky_rollout(leader, [Fraction(0, 1), Fraction(3, 4)], [Fraction(1, 2), Fraction(1, 2)], 2)
    l2_leader_breaks_mean = (ta[1][0] + ta[1][1]) != (tb[1][0] + tb[1][1])

    # Level 3 witness (CTS_13b): arity-compensated tensor lift preserves unscaled G_0 at g / M^d_max
    # Macro G_0: 1 node with unary (+1, 2, (0,)), d_max=3, M=2 -> M^(3-1)*2 = 8 <= 8 on each of 2 micro-factors!
    macro_l3 = [[CircuitTerm(+1, 2, (0,))]]
    comp_l3 = [
        [CircuitTerm(+1, 8, (0,)), CircuitTerm(+1, 8, (1,))],
        [CircuitTerm(+1, 8, (0,)), CircuitTerm(+1, 8, (1,))],
    ]
    z_micro = [Fraction(1, 5), Fraction(4, 5)]
    z_mean = [(z_micro[0] + z_micro[1]) / Fraction(2, 1)]
    tr_comp = _leaky_rollout(comp_l3, z_micro, [Fraction(1, 2), Fraction(1, 2)], 3, g=G_EXACT / Fraction(8, 1))
    tr_unsc = _leaky_rollout(macro_l3, z_mean, [Fraction(1, 2)], 3, g=G_EXACT)
    l3_zero_res = all(((tr_comp[t][0] + tr_comp[t][1]) / Fraction(2, 1)) == tr_unsc[t][0] for t in range(4))

    return {
        "partial_order": "Level 0 (lossy 10D) <- Level 1 (equitable diagonal) != Level 2 (shared-wiring contraction) <- Level 3 (all-state congruence)",
        "level0_summary_collision_witnessed": l0_collision,
        "level1_equitable_span_zero_drift": l1_zero_drift,
        "level2_shared_wiring_leader_breaks_mean_quotient": l2_leader_breaks_mean,
        "level3_compensated_unscaled_macro_zero_residual": l3_zero_res,
        "witness_backed": True,
    }
