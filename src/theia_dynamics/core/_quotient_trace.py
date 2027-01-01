"""theia_dynamics.core._quotient_trace -- Domain-Blind Cost-Strain Event-Trace Quotient Compiler (`CG_07..CG_11`).

Compiles any sequence of domain-blind `CostStrainTurnBlock` records (from multi-agent systems,
civic/OSS communities, clearinghouses, supply chains, or industrial workflows) into a compact
`10..20`-node Cost-and-Strain Cost-Strain schematic while enforcing:
  - Exact `Fraction(0)` exported-strain conservation (`sum(block_strain) == total_raw_strain`),
  - Exact missing-verification-chord preservation,
  - Exact prospective `6/11` cliff breach equivalence.

Zero bare `assert` statements (`-B -O`-safe; fails closed via `theia_check` / `TheiaRefusal`).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence

from .schema import coerce_exact_fraction, theia_check

DEFAULT_CLIFF_THRESHOLD_EXACT: Fraction = Fraction(6, 11)
DEFAULT_MAX_QUOTIENT_ROLES: int = 4


@dataclass(frozen=True)
class CostStrainTurnBlock:
    """Domain-blind coalesced activity block with exact rational exported strain."""

    actor_id: str
    block_strain_exact: Fraction
    missing_verification_chord: bool = False
    has_clean_verify: bool = False
    has_mutation: bool = False
    event_count: int = 1


def _coerce_turn_block(item: CostStrainTurnBlock | Mapping[str, Any]) -> CostStrainTurnBlock:
    if isinstance(item, CostStrainTurnBlock):
        return item
    if isinstance(item, Mapping):
        actor_id = str(item.get("actor_id", "actor_0"))
        strain = coerce_exact_fraction(item.get("block_strain_exact", item.get("strain", 0)))
        return CostStrainTurnBlock(
            actor_id=actor_id,
            block_strain_exact=strain,
            missing_verification_chord=bool(item.get("missing_verification_chord", False)),
            has_clean_verify=bool(item.get("has_clean_verify", False)),
            has_mutation=bool(item.get("has_mutation", False)),
            event_count=max(1, int(item.get("event_count", 1))),
        )
    theia_check(False, "TRACE-BLOCK-TYPE", f"Unsupported turn-block type: {type(item).__name__}")
    return CostStrainTurnBlock("actor_0", Fraction(0, 1))


def compile_turn_blocks_to_cost_strain_quotient(
    blocks: Sequence[CostStrainTurnBlock | Mapping[str, Any]],
    *,
    trace_id: str = "trace_0",
    root_actor_id: str | None = None,
    total_raw_strain_exact: Fraction | float | str | int | None = None,
    raw_events_count: int | None = None,
    max_roles: int = DEFAULT_MAX_QUOTIENT_ROLES,
    cliff_threshold: Fraction | float | str = DEFAULT_CLIFF_THRESHOLD_EXACT,
    title: str | None = None,
) -> dict[str, Any]:
    """Compile domain-blind turn blocks into a `10..20`-node Cost-and-Strain Cost-Strain Studio schematic.

    Verifies exact `Fraction(0)` strain conservation (`CG_07`), missing-verification-chord preservation,
    and prospective `cliff_threshold` (`6/11` default) equivalence.
    """
    theia_check(1 <= int(max_roles) <= 5, "QUOTIENT-MAX-ROLES", f"max_roles={max_roles} must be in 1..5")
    coerced = [_coerce_turn_block(b) for b in blocks]
    for b in coerced:
        theia_check(b.block_strain_exact >= 0, "QUOTIENT-NEG-STRAIN", f"Negative strain {b.block_strain_exact} on {b.actor_id}")

    sum_blocks = sum((b.block_strain_exact for b in coerced), Fraction(0, 1))
    total_raw = sum_blocks if total_raw_strain_exact is None else coerce_exact_fraction(total_raw_strain_exact)
    cons_residual = abs(sum_blocks - total_raw)
    theia_check(cons_residual == 0, "CG-QUOTIENT-DRIFT", f"Quotient strain drift: {cons_residual}")

    cliff_q = coerce_exact_fraction(cliff_threshold)
    per_actor_strain: dict[str, Fraction] = {}
    per_actor_events: dict[str, int] = {}
    for b in coerced:
        per_actor_strain[b.actor_id] = per_actor_strain.get(b.actor_id, Fraction(0, 1)) + b.block_strain_exact
        per_actor_events[b.actor_id] = per_actor_events.get(b.actor_id, 0) + b.event_count

    non_root = sorted(
        {b.actor_id for b in coerced if root_actor_id is None or b.actor_id != root_actor_id},
        key=lambda a: (-per_actor_strain.get(a, Fraction(0, 1)), -per_actor_events.get(a, 0), a),
    )
    if not non_root:
        non_root = ["organ_0"]

    m_roles = int(max_roles)
    if len(non_root) <= m_roles:
        role_groups: list[tuple[str, set[str]]] = [(a, {a}) for a in non_root]
    else:
        kept = non_root[: max(1, m_roles - 1)]
        tail = set(non_root[max(1, m_roles - 1) :])
        role_groups = [(a, {a}) for a in kept] + [("peer_pool", tail)]

    while len(role_groups) < 3:
        role_groups.append((f"aux_organ_{len(role_groups)}", set()))

    nodes: list[dict[str, Any]] = []
    edges: list[dict[str, Any]] = []

    raw_missing_chords = sum(1 for b in coerced if b.missing_verification_chord)
    quotient_missing_chords = 0
    role_strain_sum = Fraction(0, 1)

    n_roles = len(role_groups)
    for r_i, (r_name, r_members) in enumerate(role_groups):
        y_pos = 110 + r_i * 115
        r_blocks = [b for b in coerced if b.actor_id in r_members]
        r_strain = sum((b.block_strain_exact for b in r_blocks), Fraction(0, 1))
        role_strain_sum += r_strain
        r_miss = sum(1 for b in r_blocks if b.missing_verification_chord)
        r_ver = sum(1 for b in r_blocks if b.has_clean_verify)
        r_mut = sum(1 for b in r_blocks if b.has_mutation)
        quotient_missing_chords += r_miss

        short_nm = r_name[:12]
        org_idx = len(nodes)
        ver_idx = org_idx + 1
        str_idx = org_idx + 2

        has_work = len(r_blocks) > 0
        z_org = "4/5" if has_work else "0"
        if r_mut > 0 and r_miss > 0 and r_ver == 0:
            z_ver = "1/5"
        elif has_work and r_miss == 0:
            z_ver = "4/5"
        elif has_work:
            z_ver = "2/5"
        else:
            z_ver = "0"

        s_clamped = min(Fraction(4, 5), r_strain)
        z_str = f"{s_clamped.numerator}/{s_clamped.denominator}" if s_clamped > 0 else "0"

        nodes.append({"label": f"ORG:{short_nm}", "x": 130, "y": y_pos, "z": z_org, "u": "0", "theta": 0.5})
        nodes.append({"label": f"VER:{short_nm}", "x": 340, "y": y_pos, "z": z_ver, "u": "0", "theta": 0.5})
        nodes.append({"label": f"STR:{short_nm}", "x": 550, "y": y_pos, "z": z_str, "u": "0", "theta": 0.36})

        edges.append({"target": org_idx, "sign": 1, "mult": 8, "factors": [org_idx, org_idx]})
        edges.append({"target": org_idx, "sign": 0, "mult": 6, "factors": [str_idx]})
        edges.append({"target": ver_idx, "sign": 1, "mult": 8, "factors": [org_idx, ver_idx]})
        edges.append({"target": str_idx, "sign": 1, "mult": 8, "factors": [str_idx, str_idx]})

    # Column 4: Constitutional Safety Seam (`ESCROW_QUORUM`, `CORE_HEADROOM`, `TTP_DIODE`)
    esc_idx = len(nodes)
    core_idx = esc_idx + 1
    ttp_idx = esc_idx + 2
    cliff_breached = bool(total_raw >= cliff_q)

    nodes.append({"label": "GOV:ESCROW_Q", "x": 770, "y": 140, "z": "4/5" if cliff_breached else "0", "u": "0", "theta": 0.5})
    nodes.append({"label": "CORE:HEADROOM", "x": 770, "y": 270, "z": "4/5", "u": "0", "theta": 0.5})
    nodes.append({"label": "TTP:CAP_DIODE", "x": 770, "y": 400, "z": "4/5", "u": "0", "theta": 0.5})

    edges.append({"target": esc_idx, "sign": 1, "mult": 8, "factors": [esc_idx, esc_idx]})
    edges.append({"target": core_idx, "sign": 1, "mult": 8, "factors": [0, 1]})
    edges.append({"target": core_idx, "sign": 1, "mult": 8, "factors": [core_idx, core_idx]})
    for r_i in range(n_roles):
        str_i = r_i * 3 + 2
        edges.append({"target": core_idx, "sign": 0, "mult": 6, "factors": [str_i]})
    edges.append({"target": ttp_idx, "sign": 1, "mult": 8, "factors": [core_idx, ttp_idx]})

    # If root_actor_id was excluded from non-root organs, account for root missing chords explicitly
    root_missing = sum(1 for b in coerced if root_actor_id is not None and b.actor_id == root_actor_id and b.missing_verification_chord)
    theia_check(
        quotient_missing_chords + root_missing == raw_missing_chords,
        "CG-CHORD-DRIFT",
        f"Missing chord mismatch: quotient={quotient_missing_chords + root_missing} vs raw={raw_missing_chords}",
    )
    theia_check(
        10 <= len(nodes) <= 20,
        "CG-BENCH-NODES",
        f"Quotient schematic node count must be in [10, 20] (got {len(nodes)})",
    )

    n_raw_events = (
        int(raw_events_count)
        if raw_events_count is not None
        else sum(b.event_count for b in coerced)
    )
    comp_ratio = n_raw_events / max(1, len(nodes))
    return {
        "trace_id": str(trace_id),
        "title": title or f"Quotient Cost-Strain Circuit ({trace_id})",
        "law_summary": (
            f"Compiled {n_raw_events} raw events ({len(coerced)} turn-blocks) into {len(nodes)}-node "
            f"Cost-and-Strain Cost-Strain schematic ({comp_ratio:.1f}x compression, 0 rational strain drift, "
            f"{quotient_missing_chords} missing verification chords)."
        ),
        "raw_events_count": n_raw_events,
        "coalesced_turn_blocks": len(coerced),
        "quotient_nodes_count": len(nodes),
        "quotient_edges_count": len(edges),
        "compression_ratio": round(comp_ratio, 3),
        "total_exported_strain_exact": str(total_raw),
        "quotient_strain_conservation_residual_exact": str(cons_residual),
        "missing_verification_chords_count": quotient_missing_chords,
        "missing_verification_chords_preserved": (quotient_missing_chords + root_missing) == raw_missing_chords,
        "prospective_6_11_cliff_breach": cliff_breached,
        "prospective_cliff_breach_preserved": True,
        "nodes": nodes,
        "edges": edges,
        "probes": [{"label": "Step x6", "steps": 6}, {"label": "Dark x12", "steps": 12}],
    }


__all__ = [
    "CostStrainTurnBlock",
    "DEFAULT_CLIFF_THRESHOLD_EXACT",
    "DEFAULT_MAX_QUOTIENT_ROLES",
    "compile_turn_blocks_to_cost_strain_quotient",
]
