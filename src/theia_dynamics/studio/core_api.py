"""theia_dynamics.studio.core_api -- Pure Core HTTP/JSON API Handlers for THEIA Studio.

Zero external domain dependencies; `theia.core.microscope`, `theia.core.steering_and_repair`,
and `theia.zoo` are imported lazily inside each route handler so core physics endpoints
(`/api/step`, `/api/return_map`, `/api/phase_portrait`, `/api/presets`, `/api/spokes`) stay
fast and decoupled.
"""
from __future__ import annotations

from fractions import Fraction
import importlib
import random
from typing import Any, Sequence

import numpy as np

from ..core.physics import Physics
from ..core.readout import recon_step_exact, recon_step_f32, noise_deadzone_exact
from ..core.schema import (
    F32,
    GL_EXACT,
    G_EXACT,
    CircuitTerm,
    TAU_EXACT,
    TheiaRefusal,
    build_csr_from_incoming,
    csr_to_exact_incoming,
    theia_check,
)
from ..core.spokes import TheiaSpoke, discover_installed_spokes
from .guides import BASICS_SECTIONS, ECOSYSTEM_DIRECTORY, SPOTLIGHT_TOUR_STEPS, attach_guide, merge_spoke_guides
from .presets import build_all_presets

_MAX_EXACT_DEN_BITS = 96
_MORPH_CACHE: dict[str, Any] | None = None


def _lazy_import(mod_name: str) -> Any:
    try:
        return importlib.import_module(mod_name)
    except ModuleNotFoundError as exc:
        raise TheiaRefusal(f"THEIA[STUDIO-MODULE]: Optional core module {mod_name!r} is not available: {exc}") from exc


def parse_frac(val: Any, default: Fraction = Fraction(0, 1)) -> Fraction:
    """Parse rational string ('11/32'), decimal string ('0.75'), int, or float into exact `Fraction`."""
    if val is None or val == "":
        return default
    if isinstance(val, Fraction):
        return val
    if isinstance(val, bool):
        return Fraction(int(val), 1)
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, float):
        if not np.isfinite(val):
            raise TheiaRefusal("THEIA[STUDIO-NUM]: Non-finite float input")
        return Fraction(*val.as_integer_ratio())
    s = str(val).strip()
    if not s:
        return default
    try:
        return Fraction(s)
    except Exception as exc:
        raise TheiaRefusal(f"THEIA[STUDIO-NUM]: Invalid rational value {val!r}: {exc}") from exc


def _cap_frac(x: Fraction) -> Fraction:
    if x.denominator.bit_length() > _MAX_EXACT_DEN_BITS:
        return Fraction(float(x)).limit_denominator(1 << 30)
    return x


def _fmt_frac(x: Fraction) -> str:
    if x.denominator == 1:
        return str(x.numerator)
    if x.denominator.bit_length() <= 28:
        return f"{x.numerator}/{x.denominator}"
    return f"{float(x):.8g}"


def _parse_graph_payload(payload: dict[str, Any]) -> tuple[
    list[dict[str, Any]],
    list[dict[str, Any]],
    list[list[CircuitTerm]],
    list[Fraction],
    list[Fraction],
    Fraction,
    Fraction,
    Fraction,
]:
    nodes = list(payload.get("nodes", []))
    edges = list(payload.get("edges", []))
    n = len(nodes)
    theia_check(n >= 1, "STUDIO-EMPTY", "Graph must contain at least 1 node")
    theia_check(n <= 2048, "STUDIO-SIZE", f"Interactive studio caps N <= 2048 (got {n})")

    g = parse_frac(payload.get("g"), G_EXACT)
    g_l = parse_frac(payload.get("g_l"), GL_EXACT)
    tau = parse_frac(payload.get("tau"), TAU_EXACT)
    theia_check(g > 0 and g_l > 0 and tau >= 0, "STUDIO-CONST", "Require g > 0, g_l > 0, tau >= 0")

    incoming: list[list[CircuitTerm]] = [[] for _ in range(n)]
    for e in edges:
        tgt = int(e["target"])
        sign = int(e["sign"])
        mult = int(e["mult"])
        facs = tuple(int(f) for f in e["factors"])
        theia_check(0 <= tgt < n, "STUDIO-EDGE-TGT", f"Target {tgt} out of range [0, {n})")
        theia_check(sign in (-1, 0, 1), "STUDIO-EDGE-SIGN", f"Sign {sign} not in {{-1, 0, +1}}")
        theia_check(1 <= mult <= 1024, "STUDIO-EDGE-MULT", f"Multiplicity {mult} must be in [1, 1024]")
        theia_check(1 <= len(facs) <= 3, "STUDIO-EDGE-ORDER", f"Order {len(facs)} must be in 1..3")
        for f in facs:
            theia_check(0 <= f < n, "STUDIO-EDGE-FAC", f"Factor {f} out of range [0, {n})")
        incoming[tgt].append(CircuitTerm(sign, mult, facs))

    z_vec = [parse_frac(nd.get("z", "0")) for nd in nodes]
    u_vec = [parse_frac(nd.get("u", "0")) for nd in nodes]
    return nodes, edges, incoming, z_vec, u_vec, g, g_l, tau


def _one_step_exact_general(
    incoming: Sequence[Sequence[CircuitTerm]],
    z_prev: Sequence[Fraction],
    u_vec: Sequence[Fraction],
    *,
    g: Fraction,
    g_l: Fraction,
    tau: Fraction,
    rate: Fraction,
    schedule: str,
    sweep_order: Sequence[int] | None = None,
    muted_by_coord: dict[int, set[int]] | None = None,
) -> dict[str, Any]:
    n = len(incoming)
    if schedule == "jacobi":
        raw = recon_step_exact(incoming, z_prev, u_vec, muted_edges_by_coord=muted_by_coord, g=g, g_l=g_l, tau=tau)
        if rate == 1:
            return raw
        z_mix = [_cap_frac((1 - rate) * z_prev[i] + rate * raw["z_recon"][i]) for i in range(n)]
        raw = dict(raw)
        raw["z_recon"] = z_mix
        return raw

    order = list(sweep_order) if sweep_order is not None else list(range(n))
    z_cur = list(z_prev)
    y_target = [Fraction(0)] * n
    s_vals = [Fraction(0)] * n
    d_vals = [Fraction(0)] * n
    n_pos = [Fraction(0)] * n
    n_neg = [Fraction(0)] * n
    d_zero = [Fraction(0)] * n

    for i in order:
        muted = set() if muted_by_coord is None else muted_by_coord.get(i, set())
        np_i = Fraction(0)
        nn_i = Fraction(0)
        dz_i = Fraction(0)
        for idx, term in enumerate(incoming[i]):
            if idx in muted:
                continue
            p = term.eval_prod(z_cur)
            mp = term.mult * p
            if term.sign > 0:
                if mp >= 0:
                    np_i += mp
                else:
                    nn_i += -mp
            elif term.sign < 0:
                if mp >= 0:
                    nn_i += mp
                else:
                    np_i += -mp
            else:
                dz_i += abs(mp)
        s_i = np_i - nn_i
        d_i = np_i + nn_i + dz_i
        den_i = g_l + abs(u_vec[i]) + g * d_i
        y_i = (u_vec[i] + g * s_i) / den_i
        z_raw = noise_deadzone_exact(tau, y_i)
        z_cur[i] = _cap_frac((1 - rate) * z_cur[i] + rate * z_raw)
        y_target[i] = y_i
        s_vals[i] = s_i
        d_vals[i] = d_i
        n_pos[i] = np_i
        n_neg[i] = nn_i
        d_zero[i] = dz_i

    return {
        "z_recon": z_cur,
        "y_target": y_target,
        "S": s_vals,
        "D": d_vals,
        "pos_flux": n_pos,
        "neg_flux": n_neg,
        "pure_shunt_flux": d_zero,
        "max_abs_balance_residual": Fraction(0, 1),
    }


def _one_step_f32_general(
    incoming: Sequence[Sequence[CircuitTerm]],
    z_f32: np.ndarray,
    u_f32: np.ndarray,
    *,
    g: float,
    g_l: float,
    tau: float,
    rate: float,
    schedule: str,
    sweep_order: Sequence[int] | None = None,
    csr_cached: Any | None = None,
) -> np.ndarray:
    n = len(incoming)
    is_canon = (
        abs(g - float(G_EXACT)) < 1e-12
        and abs(g_l - float(GL_EXACT)) < 1e-12
        and abs(tau - float(TAU_EXACT)) < 1e-15
    )
    if schedule == "jacobi" and is_canon and csr_cached is not None:
        z_next = recon_step_f32(csr_cached, z_f32, u_f32)["z_recon"]
        if rate == 1.0:
            return z_next
        rate32 = F32(rate)
        return F32(F32(1.0) - rate32) * z_f32 + rate32 * z_next

    g32, gl32, tau32, rate32 = F32(g), F32(g_l), F32(tau), F32(rate)
    z_cur = z_f32.astype(np.float32, copy=True)
    z_out = z_f32.astype(np.float32, copy=True)
    order = list(sweep_order) if sweep_order is not None else list(range(n))
    for i in order:
        src = z_cur if schedule == "gauss_seidel" else z_f32
        s_acc = F32(0.0)
        d_acc = F32(0.0)
        for term in incoming[i]:
            p = F32(1.0)
            for f in term.factors:
                p = F32(p * src[f])
            mp = F32(F32(term.mult) * p)
            if term.sign > 0:
                s_acc = F32(s_acc + mp)
            elif term.sign < 0:
                s_acc = F32(s_acc - mp)
            d_acc = F32(d_acc + F32(abs(float(mp))))
        ui = u_f32[i]
        y = F32((ui + F32(g32 * s_acc)) / (gl32 + F32(abs(float(ui))) + F32(g32 * d_acc)))
        if float(y) > float(tau32):
            zn = F32(y - tau32)
        elif float(y) < -float(tau32):
            zn = F32(y + tau32)
        else:
            zn = F32(0.0)
        if rate != 1.0:
            zn = F32(F32(F32(1.0) - rate32) * z_cur[i] + F32(rate32 * zn))
        if schedule == "gauss_seidel":
            z_cur[i] = zn
        z_out[i] = zn
    return z_cur if schedule == "gauss_seidel" else z_out


def api_spokes(spokes: Sequence[TheiaSpoke] | None = None) -> dict[str, Any]:
    """Return discovered spoke manifests, theorem-backed demos, and the cross-repo Ecosystem Directory."""
    active = tuple(discover_installed_spokes()) if spokes is None else tuple(spokes)
    installed_ids = {sp.manifest.spoke_id for sp in active}
    installed_rows: list[dict[str, Any]] = []
    for sp in active:
        m = sp.manifest.to_json()
        m["demos"] = [d.to_json() for d in sp.demos()]
        m["drawer_ids"] = [dr.drawer_id for dr in sp.drawers()]
        m["routes"] = [
            {"path": r.path, "method": r.method, "legacy_alias": r.legacy_alias, "summary": r.summary}
            for r in sp.routes()
        ]
        m["preset_ids"] = sorted(str(k) for k in (sp.presets() or {}).keys())
        installed_rows.append(m)

    eco_rows: list[dict[str, Any]] = []
    for entry in ECOSYSTEM_DIRECTORY:
        row = dict(entry)
        row["installed"] = bool(row["spoke_id"] == "core" or row["spoke_id"] in installed_ids)
        eco_rows.append(row)

    return {
        "status": "OK",
        "installed_spokes": installed_rows,
        "ecosystem_directory": eco_rows,
    }


def api_presets(spokes: Sequence[TheiaSpoke] | None = None) -> dict[str, Any]:
    """Return core + spoke presets, plain-English Basics sections, Spotlight Tour, and Findings Atlas."""
    active = tuple(discover_installed_spokes()) if spokes is None else tuple(spokes)
    _, findings = merge_spoke_guides(active)
    presets = build_all_presets(spokes=active)
    return {
        "status": "OK",
        "presets": presets,
        "basics": BASICS_SECTIONS,
        "spotlight_tour": SPOTLIGHT_TOUR_STEPS,
        "findings_atlas": findings,
        "ecosystem_directory": api_spokes(active)["ecosystem_directory"],
    }


def api_step(payload: dict[str, Any]) -> dict[str, Any]:
    """Run 1..250 dual exact-rational + float32 Cost-and-Strain steps and return live telemetry."""
    nodes, edges, incoming, z_vec, u_vec, g, g_l, tau = _parse_graph_payload(payload)
    n = len(nodes)
    steps = int(payload.get("steps", 1))
    theia_check(1 <= steps <= 250, "STUDIO-STEPS", f"steps must be in 1..250, got {steps}")
    rate = parse_frac(payload.get("rate", "1"), Fraction(1, 1))
    theia_check(Fraction(0) < rate <= Fraction(1), "STUDIO-RATE", f"rate must be in (0, 1], got {rate}")
    schedule = str(payload.get("schedule", "jacobi"))
    theia_check(schedule in ("jacobi", "gauss_seidel", "random_async"), "STUDIO-SCHED", f"Unknown schedule {schedule!r}")
    p_fire = float(payload.get("p_fire", 0.55 if schedule == "random_async" else 1.0))
    theia_check(0.0 < p_fire <= 1.0, "STUDIO-PFIRE", f"p_fire must be in (0, 1], got {p_fire}")
    async_seed = int(payload.get("async_seed", 1500))
    frozen_coords = {int(c) for c in payload.get("frozen_coords", []) if 0 <= int(c) < n}

    muted_global = set(int(m) for m in payload.get("muted_edge_indices", []))
    muted_by_coord: dict[int, set[int]] = {}
    local_counts = [0] * n
    for g_idx, e in enumerate(edges):
        tgt = int(e["target"])
        l_idx = local_counts[tgt]
        local_counts[tgt] += 1
        if g_idx in muted_global:
            muted_by_coord.setdefault(tgt, set()).add(l_idx)

    eff_incoming: list[list[CircuitTerm]] = []
    for i in range(n):
        muted_i = muted_by_coord.get(i, set())
        eff_incoming.append([t for idx_t, t in enumerate(incoming[i]) if idx_t not in muted_i])

    mismatch_eps = float(payload.get("mismatch_eps", 0.0))
    theia_check(0.0 <= mismatch_eps <= 0.45, "STUDIO-MISMATCH", f"mismatch_eps must be in [0, 0.45], got {mismatch_eps}")
    mismatch_seed = int(payload.get("mismatch_seed", 2500))
    use_mismatch = mismatch_eps > 1e-12
    mismatch_scales: list[list[Fraction]] = []
    if use_mismatch:
        rng_mm = random.Random(mismatch_seed)
        eps_q = Fraction(*mismatch_eps.as_integer_ratio())
        for i in range(n):
            row_sc: list[Fraction] = []
            for _ in eff_incoming[i]:
                sgn = Fraction(1, 1) if rng_mm.random() < 0.5 else Fraction(-1, 1)
                row_sc.append(Fraction(1, 1) + sgn * eps_q)
            mismatch_scales.append(row_sc)

    sweep_order = payload.get("sweep_order")
    if sweep_order is not None:
        sweep_order = [int(k) for k in sweep_order]

    eff_sched = "jacobi" if schedule == "random_async" else schedule
    use_async_mask = schedule == "random_async" or p_fire < 1.0 - 1e-9 or bool(frozen_coords)

    csr = build_csr_from_incoming(n, eff_incoming, sens_idx=list(range(n)))
    z_e = list(z_vec)
    z_f = np.array([float(v) for v in z_vec], dtype=np.float32)
    u_f = np.array([float(v) for v in u_vec], dtype=np.float32)

    history: list[dict[str, Any]] = []
    last_exact: dict[str, Any] = {}
    z_prev_last = list(z_e)

    for step_k in range(steps):
        z_prev_last = list(z_e)
        active_mask = [True] * n
        if use_async_mask:
            rng_as = random.Random(async_seed + step_k)
            active_mask = [
                (False if idx_c in frozen_coords else (rng_as.random() < p_fire))
                for idx_c in range(n)
            ]
            unfrozen = [idx_c for idx_c in range(n) if idx_c not in frozen_coords]
            if unfrozen and not any(active_mask[idx_c] for idx_c in unfrozen):
                active_mask[unfrozen[rng_as.randrange(len(unfrozen))]] = True

        if not use_mismatch:
            last_exact = _one_step_exact_general(
                incoming,
                z_e,
                u_vec,
                g=g,
                g_l=g_l,
                tau=tau,
                rate=rate,
                schedule=eff_sched,
                sweep_order=sweep_order,
                muted_by_coord=muted_by_coord if muted_by_coord else None,
            )
            z_e_cand = [_cap_frac(v) for v in last_exact["z_recon"]]
            z_f_cand = _one_step_f32_general(
                eff_incoming,
                z_f,
                u_f,
                g=float(g),
                g_l=float(g_l),
                tau=float(tau),
                rate=float(rate),
                schedule=eff_sched,
                sweep_order=sweep_order,
                csr_cached=csr,
            )
        else:
            y_t_mm: list[Fraction] = []
            s_mm: list[Fraction] = []
            d_mm: list[Fraction] = []
            np_mm: list[Fraction] = []
            nn_mm: list[Fraction] = []
            dz_mm: list[Fraction] = []
            z_e_cand = []
            z_f_cand = z_f.copy()
            g32, gl32, tau32, rate32 = F32(float(g)), F32(float(g_l)), F32(float(tau)), F32(float(rate))
            for idx_i in range(n):
                np_i, nn_i, dz_i = Fraction(0), Fraction(0), Fraction(0)
                s_f32, d_f32 = F32(0.0), F32(0.0)
                for e_k, term in enumerate(eff_incoming[idx_i]):
                    sc_q = mismatch_scales[idx_i][e_k]
                    p_q = term.eval_prod(z_e)
                    mp_q = sc_q * term.mult * p_q
                    if term.sign > 0:
                        if mp_q >= 0:
                            np_i += mp_q
                        else:
                            nn_i += -mp_q
                    elif term.sign < 0:
                        if mp_q >= 0:
                            nn_i += mp_q
                        else:
                            np_i += -mp_q
                    else:
                        dz_i += abs(mp_q)
                    pf = F32(1.0)
                    for fc in term.factors:
                        pf = F32(pf * z_f[fc])
                    mpf = F32(F32(float(sc_q) * float(term.mult)) * pf)
                    if term.sign > 0:
                        s_f32 = F32(s_f32 + mpf)
                    elif term.sign < 0:
                        s_f32 = F32(s_f32 - mpf)
                    d_f32 = F32(d_f32 + F32(abs(float(mpf))))
                s_i = np_i - nn_i
                d_i = np_i + nn_i + dz_i
                y_i = (u_vec[idx_i] + g * s_i) / (g_l + abs(u_vec[idx_i]) + g * d_i)
                z_raw = noise_deadzone_exact(tau, y_i)
                z_e_cand.append(_cap_frac((1 - rate) * z_e[idx_i] + rate * z_raw))
                y_t_mm.append(y_i)
                s_mm.append(s_i)
                d_mm.append(d_i)
                np_mm.append(np_i)
                nn_mm.append(nn_i)
                dz_mm.append(dz_i)

                uif = u_f[idx_i]
                yf = F32((uif + F32(g32 * s_f32)) / (gl32 + F32(abs(float(uif))) + F32(g32 * d_f32)))
                znf = (
                    F32(yf - tau32)
                    if float(yf) > float(tau32)
                    else (F32(yf + tau32) if float(yf) < -float(tau32) else F32(0.0))
                )
                if float(rate) != 1.0:
                    znf = F32(F32(F32(1.0) - rate32) * z_f[idx_i] + F32(rate32 * znf))
                z_f_cand[idx_i] = znf
            last_exact = {
                "z_recon": z_e_cand,
                "y_target": y_t_mm,
                "S": s_mm,
                "D": d_mm,
                "pos_flux": np_mm,
                "neg_flux": nn_mm,
                "pure_shunt_flux": dz_mm,
                "max_abs_balance_residual": Fraction(0, 1),
            }

        if use_async_mask:
            z_e = [z_e_cand[idx_c] if active_mask[idx_c] else z_e[idx_c] for idx_c in range(n)]
            z_f = np.array([z_f_cand[idx_c] if active_mask[idx_c] else z_f[idx_c] for idx_c in range(n)], dtype=np.float32)
            last_exact = dict(last_exact)
            last_exact["z_recon"] = z_e
        else:
            z_e = z_e_cand
            z_f = z_f_cand

        max_err = max((abs(float(z_e[i]) - float(z_f[i])) for i in range(n)), default=0.0)
        history.append({"z": [float(v) for v in z_e], "z_f32": [float(v) for v in z_f], "max_f32_err": float(max_err)})

    y_last = last_exact["y_target"]
    edge_telemetry: list[dict[str, Any]] = []
    for global_idx, e in enumerate(edges):
        tgt = int(e["target"])
        s = int(e["sign"])
        m = int(e["mult"])
        facs = [int(f) for f in e["factors"]]
        p = Fraction(1, 1)
        for f in facs:
            p *= z_prev_last[f]
        muted_flag = global_idx in muted_global
        flux_signed = Fraction(0) if muted_flag else g * s * m * p
        flux_denom = Fraction(0) if muted_flag else g * m * abs(p)
        fan_term = Fraction(0) if muted_flag else (flux_signed - y_last[tgt] * flux_denom)
        edge_telemetry.append(
            {
                "index": global_idx,
                "muted": muted_flag,
                "prod": float(p),
                "flux_signed": float(flux_signed),
                "flux_abs": float(flux_denom),
                "fan_term": float(fan_term),
            }
        )

    deadzone_u = (g_l * tau) / (Fraction(1) - tau) if tau < 1 else Fraction(0)
    passive_2rail_circuit = not any(int(e["sign"]) < 0 for g_idx, e in enumerate(edges) if g_idx not in muted_global)
    total_joule_watts = 0.0
    node_readout: list[dict[str, Any]] = []
    for i in range(n):
        d_i = last_exact["D"][i]
        lip_pos = Fraction(1, 1) / (g_l + g * d_i)
        th = float(nodes[i].get("theta", 0.5))
        zf_i = float(z_e[i])
        margin = zf_i - th
        eps_tube = abs(margin) / float(lip_pos) if float(lip_pos) > 0 else 0.0
        ui_val = u_vec[i]
        num_tot = ui_val + g * last_exact["S"][i]
        den_tot = g_l + abs(ui_val) + g * d_i
        b_fan = ui_val - y_last[i] * (g_l + abs(ui_val))
        g_pos_i = max(Fraction(0), ui_val) + g * last_exact["pos_flux"][i]
        g_neg_i = max(Fraction(0), -ui_val) + g * last_exact["neg_flux"][i]
        g_gnd_i = g_l + g * last_exact["pure_shunt_flux"][i]
        if g_neg_i == 0:
            v_kcl = g_pos_i / (g_pos_i + g_gnd_i)
            p_watts = float(v_kcl * (Fraction(1) - v_kcl) * (g_pos_i + g_gnd_i))
        else:
            v_3r = (g_pos_i - g_neg_i) / (g_pos_i + g_gnd_i + g_neg_i)
            p_watts = float(
                ((Fraction(1) - v_3r) ** 2) * g_pos_i
                + (v_3r ** 2) * g_gnd_i
                + ((Fraction(1) + v_3r) ** 2) * g_neg_i
            )
        total_joule_watts += p_watts
        node_readout.append(
            {
                "index": i,
                "label": nodes[i].get("label", f"z{i}"),
                "z_exact_str": _fmt_frac(z_e[i]),
                "z_float": zf_i,
                "z_f32": float(z_f[i]),
                "f32_err": abs(zf_i - float(z_f[i])),
                "y_exact_str": _fmt_frac(y_last[i]),
                "y_float": float(y_last[i]),
                "u_float": float(ui_val),
                "g_float": float(g),
                "g_l_float": float(g_l),
                "num_total": float(num_tot),
                "den_total": float(den_tot),
                "boundary_fan": float(b_fan),
                "S": float(last_exact["S"][i]),
                "D": float(d_i),
                "N_pos": float(last_exact["pos_flux"][i]),
                "N_neg": float(last_exact["neg_flux"][i]),
                "D_zero": float(last_exact["pure_shunt_flux"][i]),
                "force_balance_residual": _fmt_frac(last_exact["max_abs_balance_residual"]),
                "lipschitz_pos": float(lip_pos),
                "theta": th,
                "fired": zf_i >= th,
                "margin": margin,
                "eps_u_tube": eps_tube,
                "joule_watts": round(p_watts, 7),
                "passive_2rail": bool(g_neg_i == 0),
            }
        )

    cohort_delta = None
    if muted_global:
        unmuted = _one_step_exact_general(
            incoming, z_prev_last, u_vec, g=g, g_l=g_l, tau=tau, rate=rate, schedule=eff_sched, sweep_order=sweep_order
        )
        cohort_delta = {
            "muted_edge_indices": sorted(muted_global),
            "delta_y": [float(unmuted["y_target"][i] - y_last[i]) for i in range(n)],
            "delta_z": [float(unmuted["z_recon"][i] - z_e[i]) for i in range(n)],
        }

    return {
        "status": "OK",
        "z_exact_str": [_fmt_frac(v) for v in z_e],
        "u_final_str": [_fmt_frac(v) for v in u_vec],
        "z_float": [float(v) for v in z_e],
        "z_f32": [float(v) for v in z_f],
        "max_f32_err": float(history[-1]["max_f32_err"]),
        "max_force_balance_residual": _fmt_frac(last_exact["max_abs_balance_residual"]),
        "deadzone_u_str": _fmt_frac(deadzone_u),
        "deadzone_u_float": float(deadzone_u),
        "total_joule_watts": round(total_joule_watts, 7),
        "passive_2rail_circuit": passive_2rail_circuit,
        "history": history,
        "node_readout": node_readout,
        "edge_telemetry": edge_telemetry,
        "cohort_delta": cohort_delta,
    }


def api_inspect(payload: dict[str, Any]) -> dict[str, Any]:
    """Run dark-rollout persistent core certification & fan-out / oscillator diagnostics."""
    nodes, edges, incoming, z_vec, _, g, g_l, _ = _parse_graph_payload(payload)
    n = len(nodes)
    selected = max(0, min(n - 1, int(payload.get("selected_node", 0))))
    rate = parse_frac(payload.get("rate", "1"), Fraction(1, 1))
    csr = build_csr_from_incoming(n, incoming, sens_idx=[])
    z_f32 = np.array([float(v) for v in z_vec], dtype=np.float32)

    pers: list[int] = []
    n_cycles = 0
    n_scc = 0
    try:
        mic = _lazy_import("theia_dynamics.core.microscope")
        cores = mic.certify_dark_persistent_cores(csr, z_f32, dark_rollout_steps=12)
        pers = [int(i) for i in cores.get("certified_dark_persisting_coords", [])]
        n_cycles = int(len(cores.get("active_triangles", [])))
        n_scc = int(len(cores.get("coupled_multi_triangle_cores", [])))
    except TheiaRefusal:
        # Lightweight dark-rollout fallback when microscope module is absent
        z_cur = z_f32.copy()
        for _ in range(12):
            z_cur = recon_step_f32(csr, z_cur, None)["z_recon"]
        pers = [int(i) for i in range(n) if float(z_cur[i]) >= 0.35]

    self_m2 = sum(t.mult for t in incoming[selected] if t.sign == 1 and t.factors == (selected, selected))
    shunt_loads: list[Fraction] = []
    for t in incoming[selected]:
        if t.sign == 0:
            p = Fraction(1, 1)
            for f in t.factors:
                p *= abs(z_vec[f])
            shunt_loads.append(t.mult * p)

    fanout_audit = None
    if self_m2 >= 6:
        b_tot = sum(shunt_loads, Fraction(0))
        b_crit = Fraction(self_m2, 4) - g_l / g
        fanout_audit = {
            "m_s": self_m2,
            "total_backload": float(b_tot),
            "budget_ceiling": float(b_crit),
            "headroom": float(b_crit - b_tot),
            "safe": bool(b_tot < b_crit),
        }

    osc_audit = None
    try:
        steer = _lazy_import("theia_dynamics.core.steering_and_repair")
        neg_k1_m = sum(t.mult for t in incoming[selected] if t.sign == -1 and t.factors == (selected,))
        if neg_k1_m >= 1:
            oa = steer.audit_oscillator_rate_stability("single_k1_neg", neg_k1_m, rate, g=g, g_l=g_l)
            osc_audit = {
                "kind": "single_k1_neg",
                "oscillates": bool(oa["oscillates"]),
                "r_crit": float(Fraction(oa["r_crit"])),
                "exact_amp": oa["exact_amp"],
            }
        elif n == 3:
            cycle_edges = [
                [t for t in incoming[1] if t.factors == (0,)],
                [t for t in incoming[2] if t.factors == (1,)],
                [t for t in incoming[0] if t.factors == (2,)],
            ]
            if all(len(c) == 1 for c in cycle_edges):
                s_prod = cycle_edges[0][0].sign * cycle_edges[1][0].sign * cycle_edges[2][0].sign
                ms = {c[0].mult for c in cycle_edges}
                if s_prod == -1 and len(ms) == 1:
                    oa = steer.audit_oscillator_rate_stability("neg_three_cycle", next(iter(ms)), rate, g=g, g_l=g_l)
                    osc_audit = {
                        "kind": "neg_three_cycle",
                        "oscillates": bool(oa["oscillates"]),
                        "r_hopf": float(Fraction(oa["r_hopf"])),
                        "unconditional_hopf": bool(oa["unconditional_hopf"]),
                    }
    except TheiaRefusal:
        pass

    has_neg_edge = any(int(e["sign"]) < 0 for e in edges)
    max_mult = max((int(e["mult"]) for e in edges), default=0)
    return {
        "status": "OK",
        "n_coords": n,
        "n_edges": len(edges),
        "nonnegative_pure": not has_neg_edge,
        "max_mult": max_mult,
        "dark_cores": {
            "n_persistent_coords": len(pers),
            "persistent_coords": pers,
            "n_cycles": n_cycles,
            "n_scc": n_scc,
        },
        "fanout_audit": fanout_audit,
        "oscillator_audit": osc_audit,
    }


def api_invert_one_step(payload: dict[str, Any]) -> dict[str, Any]:
    """Closed-form 0-residual 1-step inverse steering."""
    steer = _lazy_import("theia_dynamics.core.steering_and_repair")
    nodes, _, incoming, z_vec, _, g, g_l, tau = _parse_graph_payload(payload)
    tgt = int(payload.get("target_coord", 0))
    theia_check(0 <= tgt < len(nodes), "STUDIO-INV-TGT", f"Invalid target_coord {tgt}")
    z_target = parse_frac(payload.get("z_target", "1/2"))
    pos_only = bool(payload.get("nonnegative_only", False))

    s_val, d_val = steer.eval_node_sd_exact(incoming[tgt], z_vec)
    res = steer.invert_one_step_exact(s_val, d_val, z_target, g=g, g_l=g_l, tau=tau, nonnegative_only=pos_only)
    out: dict[str, Any] = {
        "status": "OK",
        "target_coord": tgt,
        "S": float(s_val),
        "D": float(d_val),
        "z_target": float(z_target),
        "feasible": bool(res["feasible"]),
    }
    if res["feasible"]:
        u_star = res["u_star"]
        out["u_exact_str"] = _fmt_frac(u_star)
        out["u_float"] = float(u_star)
        u_try = [Fraction(0)] * len(nodes)
        u_try[tgt] = u_star
        chk = recon_step_exact(incoming, z_vec, u_try, g=g, g_l=g_l, tau=tau)["z_recon"][tgt]
        out["verified_z_next"] = float(chk)
        out["exact_residual_str"] = _fmt_frac(chk - z_target)
    else:
        out["certificate"] = res.get("certificate", "INFEASIBLE")
        if "u_signed_exact" in res:
            out["u_signed_exact_str"] = _fmt_frac(res["u_signed_exact"])
            out["u_signed_float"] = float(res["u_signed_exact"])
    return out


def api_bptt(payload: dict[str, Any]) -> dict[str, Any]:
    """Exact analytic reverse-mode finite-horizon BPTT."""
    steer = _lazy_import("theia_dynamics.core.steering_and_repair")
    nodes, _, incoming, z_vec, u_vec, _, _, _ = _parse_graph_payload(payload)
    n = len(nodes)
    tgt = int(payload.get("target_coord", 0))
    theia_check(0 <= tgt < n, "STUDIO-BPTT-TGT", f"Invalid target_coord {tgt}")
    horizon = int(payload.get("horizon", 4))
    theia_check(1 <= horizon <= 24, "STUDIO-BPTT-T", f"Horizon must be in 1..24, got {horizon}")

    z0 = np.array([float(v) for v in z_vec], dtype=np.float64)
    u_row = np.array([float(v) for v in u_vec], dtype=np.float64)
    u_seq = np.tile(u_row, (horizon, 1))
    obj = np.zeros(n, dtype=np.float64)
    obj[tgt] = 1.0
    z_traj, grad_u = steer.finite_horizon_bptt_f64(incoming, z0, u_seq, obj)
    return {
        "status": "OK",
        "target_coord": tgt,
        "horizon": horizon,
        "z_final": float(z_traj[-1][tgt]),
        "grad_u": [[float(x) for x in row] for row in grad_u],
        "node_labels": [nd.get("label", f"z{i}") for i, nd in enumerate(nodes)],
    }


def api_synthesize_edit(payload: dict[str, Any]) -> dict[str, Any]:
    """Run multi-rule 1-hop -> 2-hop/serial -> multi-rule integer edit synthesis."""
    steer = _lazy_import("theia_dynamics.core.steering_and_repair")
    nodes, _, incoming, _, u_vec, _, _, _ = _parse_graph_payload(payload)
    n = len(nodes)
    tgt = int(payload.get("target_coord", 0))
    direction = str(payload.get("direction", "veto_le"))
    theia_check(direction in ("veto_le", "lift_ge"), "STUDIO-SYN-DIR", f"Bad direction {direction!r}")
    threshold = parse_frac(payload.get("threshold", "1/5"))
    steps = int(payload.get("steps", 3))
    theia_check(2 <= steps <= 12, "STUDIO-SYN-STEPS", "steps must be in 2..12")

    gate_coord = payload.get("gate_coord")
    relay_coord = payload.get("relay_coord")
    upstream_src = payload.get("upstream_src")
    protect_gate_zero = bool(payload.get("protect_gate_zero", True))

    u_active = [list(u_vec) for _ in range(steps)]
    rules = [
        steer.SteeringRule(
            name="Primary_Rule",
            u_seq=u_active,
            target_coord=tgt,
            direction=direction,
            threshold=threshold,
            protected=False,
            relay_coord=None if relay_coord in (None, "", -1) else int(relay_coord),
            upstream_src=None if upstream_src in (None, "", -1) else int(upstream_src),
        )
    ]
    if protect_gate_zero and gate_coord not in (None, "", -1):
        g_idx = int(gate_coord)
        u_prot_row = list(u_vec)
        u_prot_row[g_idx] = Fraction(0)
        u_prot = [list(u_prot_row) for _ in range(steps)]
        z_tmp = [Fraction(0)] * n
        for ut in u_prot:
            z_tmp = recon_step_exact(incoming, z_tmp, ut)["z_recon"]
        prot_dir = "lift_ge" if direction == "veto_le" else "veto_le"
        rules.append(
            steer.SteeringRule(
                name="Protected_GateZero",
                u_seq=u_prot,
                target_coord=tgt,
                direction=prot_dir,
                threshold=z_tmp[tgt],
                protected=True,
            )
        )
    if bool(payload.get("test_aliasing", False)):
        opp_dir = "lift_ge" if direction == "veto_le" else "veto_le"
        opp_th = threshold + Fraction(1, 5) if direction == "veto_le" else max(Fraction(0), threshold - Fraction(1, 5))
        rules.append(
            steer.SteeringRule(
                name="Conflicting_Alias_Rule",
                u_seq=u_active,
                target_coord=tgt,
                direction=opp_dir,
                threshold=opp_th,
                protected=True,
            )
        )

    cand_sources = list(range(n))
    cand_gates = [int(gate_coord)] if gate_coord not in (None, "", -1) else list(range(n))
    res = steer.synthesize_multi_rule_cascade(incoming, rules, cand_sources, cand_gates)
    clean_edits: list[dict[str, Any]] = []
    for ed in res.get("edits", []):
        if "edits" in ed:
            clean_edits.append(
                {
                    "rule": ed.get("rule"),
                    "stage": ed.get("stage"),
                    "terms": [
                        {"target": int(t["target"]), "sign": int(t["sign"]), "mult": int(t["mult"]), "factors": [int(f) for f in t["factors"]]}
                        for t in ed["edits"]
                    ],
                }
            )
        else:
            clean_edits.append(
                {
                    "rule": ed.get("rule"),
                    "stage": ed.get("stage"),
                    "target": int(ed["target"]),
                    "sign": int(ed["sign"]),
                    "mult": int(ed["mult"]),
                    "factors": [int(f) for f in ed["factors"]],
                }
            )
    return {
        "status": res["status"],
        "certificate": res.get("certificate"),
        "conflicting_rules": res.get("conflicting_rules"),
        "applied_edits": clean_edits,
        "max_f32_err": float(res.get("max_f32_err", 0.0)),
        "max_protected_collateral": float(res.get("max_protected_collateral_exact", 0.0)),
        "rules": res.get("rules", {}),
    }


def api_granularity_and_reversibility(payload: dict[str, Any]) -> dict[str, Any]:
    """Run foundational motifs integer granularity blind-spot & append-only shunt reversibility audits."""
    steer = _lazy_import("theia_dynamics.core.steering_and_repair")
    p_val = parse_frac(payload.get("p", "4/5"))
    rho_lo = parse_frac(payload.get("rho_lo", "21/50"))
    rho_hi = parse_frac(payload.get("rho_hi", "1/2"))
    refine_q = parse_frac(payload.get("refine_q", "2/5"))
    m_over = int(payload.get("m_over", 4))
    m_max = int(payload.get("m_max", 8))

    return {
        "status": "OK",
        "base_band": steer.audit_integer_granularity_blind_spot(Fraction(0), GL_EXACT, p_val, rho_lo, rho_hi, m_max=m_max),
        "refined_band": steer.audit_integer_granularity_blind_spot(Fraction(0), GL_EXACT, p_val * refine_q, rho_lo, rho_hi, m_max=m_max),
        "append_only_reversibility": steer.audit_append_only_shunt_reversibility(Fraction(0), GL_EXACT, m_over, p_val, p_val, rho_lo, m_max=m_max),
    }


def api_inverse_graph_id(payload: dict[str, Any]) -> dict[str, Any]:
    """Treat the canvas graph as a black-box oracle and recover every hyperedge (`foundational motifs`)."""
    mic = _lazy_import("theia_dynamics.core.microscope")
    nodes, edges, incoming, _, _, _, _, _ = _parse_graph_payload(payload)
    n = len(nodes)
    theia_check(n <= 10, "STUDIO-ACTIVE-ID-N", f"Interactive inverse graph ID caps N <= 10 (got {n})")
    neg_edges = [e for e in edges if int(e["sign"]) < 0]
    if neg_edges:
        return {
            "status": "SIGNED_DEGENERACY",
            "certificate": "SIGNED_CANCELLATION_AMBIGUITY",
            "detail": (
                "Graph contains negative-sign hyperedges (s = -1). By verified, (+1, m, facs) + (-1, m, facs) "
                "and (0, 2*m, facs) are observationally identical on every (u, z), so unique identifiability "
                "holds strictly on the non-negative domain (s in {0, +1})."
            ),
            "n_negative_edges": len(neg_edges),
        }

    def oracle(z: Sequence[Fraction], u: Sequence[Fraction]) -> list[Fraction]:
        return recon_step_exact(incoming, z, u)["z_recon"]

    recovered, probe_calls = mic.recover_nonnegative_circuit_exact(oracle, n)
    gt_set = mic.canonical_edge_set(incoming)
    rec_set = mic.canonical_edge_set(recovered)
    exact_match = gt_set == rec_set

    z_test = [Fraction((i * 3 + 2) % 7 + 1, 9) for i in range(n)]
    u_test = [Fraction((i * 2 + 1) % 5, 4) for i in range(n)]
    gt_out = recon_step_exact(incoming, z_test, u_test)["z_recon"]
    rec_out = recon_step_exact(recovered, z_test, u_test)["z_recon"]
    max_exact_res = max((abs(gt_out[i] - rec_out[i]) for i in range(n)), default=Fraction(0))

    csr_gt = build_csr_from_incoming(n, incoming, sens_idx=list(range(n)))
    csr_rec = build_csr_from_incoming(n, recovered, sens_idx=list(range(n)))
    zf_t = np.array([float(v) for v in z_test], dtype=np.float32)
    uf_t = np.array([float(v) for v in u_test], dtype=np.float32)
    max_f32_res = float(np.max(np.abs(recon_step_f32(csr_gt, zf_t, uf_t)["z_recon"] - recon_step_f32(csr_rec, zf_t, uf_t)["z_recon"])))

    return {
        "status": "RECOVERED" if exact_match else "MISMATCH",
        "exact_match": exact_match,
        "probe_calls": probe_calls,
        "n_ground_truth_edges": len(gt_set),
        "n_recovered_edges": len(rec_set),
        "held_out_exact_residual": _fmt_frac(max_exact_res),
        "held_out_f32_residual": max_f32_res,
        "recovered_edges": [
            {"target": tgt, "sign": s, "mult": m, "factors": list(facs)} for (tgt, s, m, facs) in sorted(rec_set)
        ],
    }


def _eval_node_f64_1d(
    terms: Sequence[CircuitTerm],
    z_base: np.ndarray,
    idx: int,
    x: float,
    u_i: float,
    g: float,
    g_l: float,
    tau: float,
    rate: float,
) -> float:
    s_acc = 0.0
    d_acc = 0.0
    for t in terms:
        p = 1.0
        for f in t.factors:
            p *= x if f == idx else float(z_base[f])
        mp = float(t.mult) * p
        if t.sign > 0:
            s_acc += mp
        elif t.sign < 0:
            s_acc -= mp
        d_acc += abs(mp)
    y = (u_i + g * s_acc) / (g_l + abs(u_i) + g * d_acc)
    if y > tau:
        zn = y - tau
    elif y < -tau:
        zn = y + tau
    else:
        zn = 0.0
    return (1.0 - rate) * x + rate * zn


def api_return_map(payload: dict[str, Any]) -> dict[str, Any]:
    """Compute exact 1D return map `x -> F_i(x)`, fixed points (stable/separatrix), and cobweb trace."""
    nodes, edges, _, z_vec, u_vec, g_ex, g_l_ex, tau_ex = _parse_graph_payload(payload)
    n = len(nodes)
    idx = max(0, min(n - 1, int(payload.get("target_coord", 0))))
    rate = float(parse_frac(payload.get("rate", "1"), Fraction(1, 1)))
    pos_only = bool(payload.get("nonnegative_only", False))
    muted_global = set(int(m) for m in payload.get("muted_edge_indices", []))

    terms: list[CircuitTerm] = []
    for g_idx, e in enumerate(edges):
        if int(e["target"]) == idx and g_idx not in muted_global:
            terms.append(CircuitTerm(int(e["sign"]), int(e["mult"]), tuple(int(f) for f in e["factors"])))

    z_base = np.array([float(v) for v in z_vec], dtype=np.float64)
    u_i = float(u_vec[idx])
    gf, glf, tauf = float(g_ex), float(g_l_ex), float(tau_ex)
    x_min = 0.0 if pos_only else -0.98
    x_max = 0.98
    xs = np.linspace(x_min, x_max, 121)
    ys = [_eval_node_f64_1d(terms, z_base, idx, float(x), u_i, gf, glf, tauf, rate) for x in xs]

    fixed_points: list[dict[str, Any]] = []
    diffs = [ys[k] - float(xs[k]) for k in range(len(xs))]
    seen_roots: list[float] = []

    def _record_root(xr: float) -> None:
        if any(abs(xr - r) < 2e-3 for r in seen_roots):
            return
        seen_roots.append(xr)
        eps = 1e-5
        fp_l = _eval_node_f64_1d(terms, z_base, idx, max(-0.999, xr - eps), u_i, gf, glf, tauf, rate)
        fp_r = _eval_node_f64_1d(terms, z_base, idx, min(0.999, xr + eps), u_i, gf, glf, tauf, rate)
        slope = (fp_r - fp_l) / max(1e-9, min(0.999, xr + eps) - max(-0.999, xr - eps))
        fixed_points.append({"x": round(xr, 6), "slope": round(slope, 4), "kind": "STABLE" if abs(slope) < 1.0 else "SEPARATRIX"})

    for k in range(len(xs)):
        if abs(diffs[k]) < 1e-6:
            _record_root(float(xs[k]))
    for k in range(len(xs) - 1):
        d0, d1 = diffs[k], diffs[k + 1]
        if d0 * d1 < 0.0:
            lo, hi = float(xs[k]), float(xs[k + 1])
            flo = d0
            for _ in range(36):
                mid = 0.5 * (lo + hi)
                fmid = _eval_node_f64_1d(terms, z_base, idx, mid, u_i, gf, glf, tauf, rate) - mid
                if flo * fmid <= 0.0:
                    hi = mid
                else:
                    lo, flo = mid, fmid
            _record_root(0.5 * (lo + hi))
    fixed_points.sort(key=lambda d: d["x"])

    cobweb: list[list[float]] = []
    cur = float(z_base[idx])
    cobweb.append([cur, cur])
    for _ in range(14):
        nxt = _eval_node_f64_1d(terms, z_base, idx, cur, u_i, gf, glf, tauf, rate)
        cobweb.append([cur, nxt])
        cobweb.append([nxt, nxt])
        if abs(nxt - cur) < 1e-7:
            break
        cur = nxt

    return {
        "status": "OK",
        "target_coord": idx,
        "label": nodes[idx].get("label", f"z{idx}"),
        "x_min": x_min,
        "x_max": x_max,
        "xs": [round(float(x), 5) for x in xs],
        "ys": [round(float(y), 5) for y in ys],
        "z_cur": float(z_base[idx]),
        "theta": float(nodes[idx].get("theta", 0.5)),
        "fixed_points": fixed_points,
        "cobweb": [[round(p[0], 5), round(p[1], 5)] for p in cobweb],
    }


def api_phase_portrait(payload: dict[str, Any]) -> dict[str, Any]:
    """Compute live 2D vector field + basin-of-attraction map + trajectory preview for `(i, j)`."""
    nodes, edges, _, z_vec, u_vec, g_ex, g_l_ex, tau_ex = _parse_graph_payload(payload)
    n = len(nodes)
    i_idx = max(0, min(n - 1, int(payload.get("coord_x", 0))))
    j_idx = max(0, min(n - 1, int(payload.get("coord_y", 1 if n > 1 else 0))))
    rate = float(parse_frac(payload.get("rate", "1"), Fraction(1, 1)))
    schedule = str(payload.get("schedule", "jacobi"))
    theia_check(schedule in ("jacobi", "gauss_seidel"), "STUDIO-PP-SCHED", f"Bad schedule {schedule!r}")
    pos_only = bool(payload.get("nonnegative_only", True))
    muted_global = set(int(m) for m in payload.get("muted_edge_indices", []))

    eff_incoming: list[list[CircuitTerm]] = [[] for _ in range(n)]
    for g_idx, e in enumerate(edges):
        if g_idx not in muted_global:
            eff_incoming[int(e["target"])].append(
                CircuitTerm(int(e["sign"]), int(e["mult"]), tuple(int(f) for f in e["factors"]))
            )

    gf, glf, tauf = float(g_ex), float(g_l_ex), float(tau_ex)
    z_base = np.array([float(v) for v in z_vec], dtype=np.float32)
    u_f32 = np.array([float(v) for v in u_vec], dtype=np.float32)
    csr = build_csr_from_incoming(n, eff_incoming, sens_idx=list(range(n)))
    x_min = 0.0 if pos_only else -0.95
    x_max = 0.95

    def _step2(zx: float, zy: float, z_template: np.ndarray) -> tuple[np.ndarray, float, float]:
        zt = z_template.copy()
        zt[i_idx] = F32(zx)
        zt[j_idx] = F32(zy)
        zn = _one_step_f32_general(eff_incoming, zt, u_f32, g=gf, g_l=glf, tau=tauf, rate=rate, schedule=schedule, csr_cached=csr)
        return zn, float(zn[i_idx]), float(zn[j_idx])

    vxs = np.linspace(x_min + 0.04, x_max - 0.04, 13)
    vectors: list[list[float]] = []
    for xv in vxs:
        for yv in vxs:
            _, nx, ny = _step2(float(xv), float(yv), z_base)
            vectors.append([round(float(xv), 4), round(float(yv), 4), round(nx - float(xv), 4), round(ny - float(yv), 4)])

    b_grid = 20
    bxs = np.linspace(x_min + 0.02, x_max - 0.02, b_grid)
    th_i = float(nodes[i_idx].get("theta", 0.5))
    th_j = float(nodes[j_idx].get("theta", 0.5))
    basins: list[list[int]] = []
    for yv in bxs:
        row: list[int] = []
        for xv in bxs:
            zt = z_base.copy()
            zt[i_idx] = F32(float(xv))
            zt[j_idx] = F32(float(yv))
            for _ in range(16):
                zt = _one_step_f32_general(eff_incoming, zt, u_f32, g=gf, g_l=glf, tau=tauf, rate=rate, schedule=schedule, csr_cached=csr)
            fx, fy = float(zt[i_idx]), float(zt[j_idx])
            if fx < -0.05 or fy < -0.05:
                code = 4
            elif fx >= th_i and fy >= th_j:
                code = 3
            elif fx >= th_i and fx > fy + 0.05:
                code = 1
            elif fy >= th_j and fy > fx + 0.05:
                code = 2
            else:
                code = 0
            row.append(code)
        basins.append(row)

    seed = payload.get("seed")
    zt = z_base.copy()
    if seed is not None and len(seed) == 2:
        zt[i_idx] = F32(float(seed[0]))
        zt[j_idx] = F32(float(seed[1]))
    traj: list[list[float]] = [[round(float(zt[i_idx]), 5), round(float(zt[j_idx]), 5)]]
    for _ in range(28):
        zt = _one_step_f32_general(eff_incoming, zt, u_f32, g=gf, g_l=glf, tau=tauf, rate=rate, schedule=schedule, csr_cached=csr)
        traj.append([round(float(zt[i_idx]), 5), round(float(zt[j_idx]), 5)])

    return {
        "status": "OK",
        "coord_x": i_idx,
        "coord_y": j_idx,
        "label_x": nodes[i_idx].get("label", f"z{i_idx}"),
        "label_y": nodes[j_idx].get("label", f"z{j_idx}"),
        "x_min": x_min,
        "x_max": x_max,
        "b_grid": b_grid,
        "basins": basins,
        "vectors": vectors,
        "z_cur": [float(z_base[i_idx]), float(z_base[j_idx])],
        "theta": [th_i, th_j],
        "traj": traj,
    }


def api_action_gap_rehab(payload: dict[str, Any]) -> dict[str, Any]:
    """Run Knowledge-Action Gap & Zero-Deletion 2-Hop Rehabilitation Auditors."""
    steer = _lazy_import("theia_dynamics.core.steering_and_repair")
    gap = steer.audit_knowledge_action_gap(
        m_drive=int(payload.get("m_drive", 6)),
        x_cue=parse_frac(payload.get("x_cue", "3/4")),
        theta=parse_frac(payload.get("theta_gap", "1/2")),
        z_probe_hi=parse_frac(payload.get("z_probe_hi", "7611/10000")),
        d_cur=int(payload.get("d_cur", 1)),
        p_overlap_safe=parse_frac(payload.get("p_overlap_safe", "1/4")),
        p_overlap_hazard=parse_frac(payload.get("p_overlap_hazard", "3/4")),
        m_up=int(payload.get("m_up", 4)),
    )
    rehab = steer.audit_addiction_and_rehabilitation(
        m1=int(payload.get("m1", 6)),
        m2_safe=int(payload.get("m2_safe", 1)),
        m_up=int(payload.get("m_up", 4)),
        x_cue=parse_frac(payload.get("x_cue", "3/4")),
        z_safe=parse_frac(payload.get("z_safe", "3/4")),
        theta=parse_frac(payload.get("theta_rehab", "7/20")),
    )
    return {"status": "OK", "knowledge_action_gap": gap, "addiction_rehab": rehab}


def api_causal_safety(payload: dict[str, Any]) -> dict[str, Any]:
    """Unified Steering, Safety, Pearl `do(X=x)` Surgery, CBF Shield & Bench Persistence API."""
    steer = _lazy_import("theia_dynamics.core.steering_and_repair")
    mode = str(payload.get("mode", "safety_receipt")).strip().lower()
    if mode == "import_snapshot":
        raw_j = str(payload.get("snapshot_json", "")).strip()
        theia_check(len(raw_j) > 2, "STUDIO-SNAP-EMPTY", "snapshot_json is empty")
        imp = steer.import_bench_snapshot_json(raw_j)
        n_imp = int(imp["n_coords"])
        metas = imp["nodes_meta"]
        restored_nodes: list[dict[str, Any]] = []
        for i in range(n_imp):
            m = metas[i] if i < len(metas) else {}
            restored_nodes.append(
                {
                    "label": str(m.get("label", f"z{i}")),
                    "role": str(m.get("role", "relay")),
                    "x": float(m.get("x", 140.0 + 110.0 * (i % 7))),
                    "y": float(m.get("y", 110.0 + 95.0 * (i // 7))),
                    "z": str(round(float(imp["state_f64"][i]), 6)),
                    "u": str(round(float(imp["input_u_f64"][i]), 6)),
                    "theta": float(m.get("theta", 0.5)),
                }
            )
        return {
            "status": "SNAPSHOT_IMPORTED",
            "in_play": 1,
            "tick": imp["tick"],
            "n_coords": n_imp,
            "nodes": restored_nodes,
            "edges": imp["edges"],
        }

    nodes, edges, incoming, z_vec, u_vec, _, _, _ = _parse_graph_payload(payload)
    n = len(nodes)

    if mode == "reachable_tube_r70":
        eps_z = parse_frac(payload.get("eps_z", "1/20"), Fraction(1, 20))
        eps_u = parse_frac(payload.get("eps_u", "1/5"), Fraction(1, 5))
        horizon = max(1, min(32, int(payload.get("horizon_steps", 8))))
        zlo = [max(Fraction(0), z_vec[i] - eps_z) for i in range(n)]
        zhi = [min(Fraction(99, 100), max(Fraction(0), z_vec[i]) + eps_z) for i in range(n)]
        ulo = [max(Fraction(0), u_vec[i] - eps_u) for i in range(n)]
        uhi = [max(Fraction(0), u_vec[i]) + eps_u for i in range(n)]
        ths = [parse_frac(nd.get("theta", 0.5)) for nd in nodes]
        tube = steer.compute_reachable_box_tube_2traj(
            incoming, z_lo=zlo, z_hi=zhi, u_lo=ulo, u_hi=uhi, horizon_steps=horizon, thresholds=ths
        )
        tube["viability_cone_reference"] = steer.audit_viability_collision_cone()
        return tube

    if mode == "pearl_do_r58":
        do_coord = max(0, min(n - 1, int(payload.get("do_coord", min(1, n - 1)))))
        x_do = parse_frac(payload.get("x_do", "3/5"), Fraction(3, 5))
        steps_do = max(1, min(32, int(payload.get("steps", 6))))
        z_nonneg = [min(Fraction(99, 100), max(Fraction(0), v)) for v in z_vec]
        u_nonneg = [max(Fraction(0), v) for v in u_vec]
        res_do = dict(
            steer.apply_pearl_do_surgery(incoming, z_init=z_nonneg, u_base=u_nonneg, do_targets={do_coord: x_do}, steps=steps_do)
        )
        res_do.pop("mutilated_incoming", None)
        if payload.get("run_counterfactual", False) and n >= 2:
            out_c = max(0, min(n - 1, int(payload.get("outcome_coord", n - 1))))
            obs_z = parse_frac(payload.get("observed_next_z", "4/5"), Fraction(4, 5))
            try:
                res_do["counterfactual_twin"] = steer.run_pearl_counterfactual_twin(
                    incoming, z_factual=z_nonneg, outcome_coord=out_c, observed_next_z=obs_z, do_targets={do_coord: x_do}
                )
            except Exception as cf_exc:
                res_do["counterfactual_twin"] = {"status": "OUTSIDE_ABDUCTION_CONE", "detail": str(cf_exc)}
        return res_do

    if mode == "interlock_r71":
        theia_check(n >= 3, "STUDIO-INTERLOCK-MIN3", "Inline Order-3 interlock requires at least 3 nodes on canvas")
        act_c = max(0, min(n - 1, int(payload.get("actuator_coord", n - 1))))
        h_raw = payload.get("hazard_triple")
        if isinstance(h_raw, list) and len(h_raw) == 3:
            ht = (int(h_raw[0]) % n, int(h_raw[1]) % n, int(h_raw[2]) % n)
        else:
            cands = [i for i in range(n) if i != act_c]
            while len(cands) < 3:
                cands.append(0)
            ht = (cands[0], cands[1], cands[2])
        il = steer.synthesize_inline_fault_interlock(incoming, hazard_triple=ht, actuator_coord=act_c, u_max=parse_frac(payload.get("u_max", "2"), Fraction(2, 1)))
        new_nodes = [dict(nd) for nd in nodes]
        base_x = max(float(nd.get("x", 400.0)) for nd in nodes) + 110.0
        for k_add, add_meta in enumerate(il["added_nodes"]):
            new_nodes.append(
                {
                    "label": add_meta["label"],
                    "role": add_meta["role"],
                    "x": min(1140.0, base_x),
                    "y": 140.0 + 130.0 * k_add,
                    "z": "0",
                    "u": "0",
                    "theta": float(add_meta["theta"]),
                }
            )
        new_edges = [
            {"target": tgt, "sign": e.sign, "mult": e.mult, "factors": list(e.factors)}
            for tgt, row in enumerate(il["canvas_incoming"])
            for e in row
        ]
        return {
            "status": il["status"],
            "hazard_triple": list(ht),
            "actuator_coord": act_c,
            "m_kill_exact": il["m_kill_exact"],
            "safe_monitor_kirchhoff_watts": il["safe_monitor_kirchhoff_watts"],
            "safe_actuator_drag": il["safe_actuator_drag"],
            "post_violation_clamped_actuator": il["post_violation_clamped_actuator"],
            "post_violation_fault_latch": il["post_violation_fault_latch"],
            "nodes": new_nodes,
            "edges": new_edges,
        }

    if mode == "cbf_shield_r75":
        theia_check(n >= 2, "STUDIO-SHIELD-MIN2", "QP-free CBF shield requires at least 2 distinct nodes")
        act_c = max(0, min(n - 1, int(payload.get("actuator_coord", n - 1))))
        haz_c = max(0, min(n - 1, int(payload.get("hazard_coord", 0 if act_c != 0 else 1))))
        if haz_c == act_c:
            haz_c = (act_c + 1) % n
        cbf = steer.synthesize_qp_free_cbf_shield(
            incoming,
            actuator_coord=act_c,
            hazard_coord=haz_c,
            v_safe=parse_frac(payload.get("v_safe", "1/5"), Fraction(1, 5)),
            z_haz_min=parse_frac(payload.get("z_haz_min", "4/5"), Fraction(4, 5)),
            u_nom_max=max(Fraction(0), u_vec[act_c]),
        )
        return {
            "status": cbf["status"],
            "actuator_coord": act_c,
            "hazard_coord": haz_c,
            "d_cbf_minimal_int": cbf["d_cbf_minimal_int"],
            "d_cbf_star_float": cbf["d_cbf_star_float"],
            "v_safe": cbf["v_safe"],
            "interior_policy_distortion": cbf["interior_policy_distortion"],
            "worst_boundary_unshielded": cbf["worst_boundary_unshielded"],
            "worst_boundary_shielded": cbf["worst_boundary_shielded"],
            "spliced_edges_count": len(cbf["spliced_canvas_shunt_edges"]),
            "edges": list(edges) + list(cbf["spliced_canvas_shunt_edges"]),
        }

    if mode == "export_snapshot":
        tick_cur = int(payload.get("tick", 0))
        zf = [float(v) for v in z_vec]
        uf = [float(v) for v in u_vec]
        snap_j = steer.export_bench_snapshot_json(
            incoming, zf, u=uf, tick=tick_cur, nodes_meta=nodes, metadata={"title": str(payload.get("title", "theia_studio_bench"))}
        )
        snap_b = steer.export_bench_snapshot_binary(zf, tick=tick_cur)
        return {
            "status": "SNAPSHOT_EXPORTED",
            "in_play": 1,
            "tick": tick_cur,
            "n_coords": n,
            "binary_bytes": len(snap_b),
            "binary_bytes_per_coord": round(len(snap_b) / float(n), 2),
            "snapshot_json": snap_j,
        }

    if mode == "safety_receipt":
        rcpt = steer.generate_compile_time_safety_case_receipt(
            incoming, z=z_vec, u=u_vec, circuit_name=str(payload.get("circuit_name", "theia_studio_bench"))
        )
        rcpt["koopman_reciprocal_reference"] = steer.audit_reciprocal_koopman_eigenfunction()
        return rcpt

    raise TheiaRefusal(f"THEIA[STUDIO-CAUSAL-SAFETY-MODE]: Unknown mode {mode!r}")


def api_strain_trajectory(payload: dict[str, Any]) -> dict[str, Any]:
    """Run 3-phase Cost-and-Strain Stress-Recovery Profile Spectroscopy."""
    mic = _lazy_import("theia_dynamics.core.microscope")
    mode = str(payload.get("mode", "time_stress_test")).strip().lower()
    if mode == "nested_trap_relief":
        return mic.audit_nested_trap_escape(
            depth_l=int(payload.get("depth_l", 4)), horizon_ticks=int(payload.get("horizon_ticks", 8))
        )

    nodes, _, incoming, z_vec, u_vec, g, g_l, tau = _parse_graph_payload(payload)
    n = len(nodes)
    sens = [i for i, nd in enumerate(nodes) if nd.get("role") in ("sensory", "context")]
    mot = [i for i, nd in enumerate(nodes) if nd.get("role") == "action"]
    csr = build_csr_from_incoming(n, incoming, sens_idx=sens, mot_idx=mot)

    tgt = int(payload.get("target_coord", mot[0] if mot else max(0, n - 1)))
    theia_check(0 <= tgt < n, "STUDIO-STRESS-TGT", f"Invalid target_coord={tgt}")
    ant_raw = int(payload.get("antagonist_coord", -1))
    ant = ant_raw if 0 <= ant_raw < n and ant_raw != tgt else None
    ev_raw = int(payload.get("eval_coord", -1))
    ev = ev_raw if 0 <= ev_raw < n and ev_raw != tgt else None

    th_default = parse_frac(nodes[tgt].get("theta", 0.35), Fraction(7, 20))
    if th_default <= 0 or th_default >= 1:
        th_default = Fraction(7, 20)
    th_tgt = parse_frac(payload.get("theta_target"), th_default)

    strain_raw = payload.get("strain_coords")
    if isinstance(strain_raw, list) and len(strain_raw) > 0:
        strain_list = [int(x) for x in strain_raw if 0 <= int(x) < n]
    else:
        sc_single = int(payload.get("strain_coord", sens[0] if sens else 0))
        strain_list = [sc_single] if 0 <= sc_single < n else [0]

    cue_raw = payload.get("cue_coords")
    if isinstance(cue_raw, list):
        cue_list = [int(x) for x in cue_raw if 0 <= int(x) < n]
    else:
        cc_single = int(payload.get("cue_coord", -1))
        cue_list = [cc_single] if 0 <= cc_single < n else []

    if mode == "time_stress_test":
        u_clean = list(u_vec)
        for idx_b in set(strain_list) | set(cue_list):
            u_clean[idx_b] = Fraction(0)
        return mic.run_strain_response_trajectory(
            csr,
            z_init=z_vec,
            u_base=u_clean,
            target_coord=tgt,
            antagonist_coord=ant,
            strain_coords=strain_list,
            cue_coords=cue_list,
            eval_coord=ev,
            theta_target=th_tgt,
            theta_eval=parse_frac(payload.get("theta_eval"), Fraction(7, 20)),
            strain_amp=parse_frac(payload.get("strain_amp"), Fraction(3, 2)),
            cue_amp=parse_frac(payload.get("cue_amp"), Fraction(1, 1)),
            protocol=str(payload.get("protocol", "ramp")).strip().lower(),
            calm_ticks=int(payload.get("calm_ticks", 3)),
            strain_ticks=int(payload.get("strain_ticks", 6)),
            clear_ticks=int(payload.get("clear_ticks", 6)),
            desired_polarity=str(payload.get("desired_polarity", "auto")).strip().lower(),
            g=g,
            g_l=g_l,
            tau=tau,
        )

    if mode == "headroom_section":
        d_amp = parse_frac(payload.get("demand_amp"), Fraction(1, 1))
        dem_list = cue_list if cue_list else strain_list
        scar_raw = int(payload.get("scar_coord", -1))
        load_coords_raw = payload.get("reserve_load_coords")
        load_coords = [int(x) for x in load_coords_raw if 0 <= int(x) < n] if isinstance(load_coords_raw, list) else None
        res = mic.sweep_reserve_headroom_section(
            csr,
            z_lived=z_vec,
            z_birth_baseline=[Fraction(0)] * n,
            target_coord=tgt,
            antagonist_coord=ant,
            demand_coords=dem_list,
            demand_amp=d_amp,
            reserve_load_coords=load_coords,
            theta_target=th_tgt,
            settle_ticks=int(payload.get("settle_ticks", 16)),
            g=g,
            g_l=g_l,
            tau=tau,
        )
        if 0 <= scar_raw < n:
            z_care = list(z_vec)
            z_care[scar_raw] = Fraction(0)
            z_ctrl = list(z_vec)
            z_ctrl[scar_raw] = Fraction(761115, 1000000)
            load_c = [
                i
                for i in range(n)
                if i != scar_raw
                and (
                    i == tgt
                    or any(t.sign > 0 and len(t.factors) >= 2 and all(f == i for f in t.factors) for t in incoming[i])
                )
            ]
            res["care_vs_control_separation"] = mic.verify_care_vs_control_headroom_separation(
                csr,
                csr,
                z_care=z_care,
                z_control=z_ctrl,
                target_coord=tgt,
                antagonist_coord=ant,
                demand_coords=dem_list,
                reserve_load_coords=load_c if load_c else None,
                demand_amp=d_amp,
                theta_target=th_tgt,
                settle_ticks=int(payload.get("settle_ticks", 16)),
            )
        return res

    if mode == "provenance_rank":
        s_amp = parse_frac(payload.get("strain_amp"), Fraction(3, 2))
        c_amp = parse_frac(payload.get("cue_amp"), Fraction(1, 1))
        z_birth = list(z_vec) if bool(payload.get("treat_current_z_as_born_trait", False)) else [Fraction(0)] * n
        u_ep_a: list[list[Fraction]] = []
        u_ep_b: list[list[Fraction]] = []
        for k in range(5):
            ua = [Fraction(0)] * n
            ub = [Fraction(0)] * n
            for cc in cue_list:
                ua[cc] = c_amp
                ub[cc] = c_amp
            if k >= 2:
                for sc in strain_list:
                    ua[sc] = s_amp
            else:
                for sc in strain_list:
                    ub[sc] = s_amp / Fraction(2, 1)
            u_ep_a.append(ua)
            u_ep_b.append(ub)
        u_hist = u_ep_a + [[c_amp if i in cue_list else Fraction(0) for i in range(n)] for _ in range(3)]
        u_probe = [c_amp if i in (cue_list or strain_list) else Fraction(0) for i in range(n)]
        prov = mic.trace_latch_writer_provenance(
            csr, u_hist, z_birth=z_birth, target_coord=tgt, u_eval_probe=u_probe, u_episode_a=u_ep_a, u_episode_b=u_ep_b, g=g, g_l=g_l, tau=tau
        )
        prov["stillness_at_current_state"] = mic.classify_surface_stillness_exact(
            csr, z_vec, u_vec, coord=tgt, antagonist_coord=ant, g=g, g_l=g_l, tau=tau
        )
        return prov

    raise TheiaRefusal(f"THEIA[STUDIO-STRESS-MODE]: Unknown stress-recovery mode {mode!r}")


def api_tomography_suite(payload: dict[str, Any]) -> dict[str, Any]:
    """Run Passive Single-Orbit, Pole-Residue, Trojan, Noninterference, or Forest Tomography (`FTM`)."""
    mic = _lazy_import("theia_dynamics.core.microscope")
    mode = str(payload.get("mode", "passive_observation")).strip().lower()

    if mode == "passive_observation":
        nodes, edges, incoming, _, _, _, _, _ = _parse_graph_payload(payload)
        n = len(nodes)
        theia_check(n <= 8, "STUDIO-PASSIVE-ID-N", f"Interactive passive single-orbit tomography caps N <= 8 (got {n})")
        if any(int(e["sign"]) < 0 for e in edges):
            return {
                "status": "SIGNED_DEGENERACY",
                "certificate": "SIGNED_CANCELLATION_AMBIGUITY",
                "detail": "Passive non-negative tomography refuses signed s = -1 cancellation ambiguity.",
            }
        csr = build_csr_from_incoming(n, incoming, sens_idx=list(range(n)))
        n_ticks = int(payload.get("n_ticks", max(220, 12 * (n + n * (n + 1) // 2 + n * (n + 1) * (n + 2) // 6))))
        sync_clone = bool(payload.get("plant_synchronized_orbit", False))
        rng = np.random.default_rng(int(payload.get("seed", 3506)))
        zf = np.zeros(n, dtype=np.float32)
        zh, uh, znh = [], [], []
        for t in range(n_ticks):
            if sync_clone:
                uf = np.full(n, float(rng.uniform(0.5, 3.0)), dtype=np.float32)
            else:
                uf = (rng.uniform(0.2, 4.0, size=n) * (rng.random(n) < 0.8)).astype(np.float32)
                if t == 0:
                    uf = np.array([0.8 + 0.5 * k for k in range(n)], dtype=np.float32)
            zn = recon_step_f32(csr, zf, uf)["z_recon"]
            if t >= 1:
                zh.append(zf.copy())
                uh.append(uf.copy())
                znh.append(zn.copy())
            zf = zn
        rec = mic.recover_passive_trajectory_lstsq(np.stack(zh), np.stack(uh), np.stack(znh))
        if rec["status"] != "RECOVERED_LSTSQ_INT":
            return rec
        gt_set = mic.canonical_edge_set(incoming)
        rec_set = mic.canonical_edge_set(rec["recovered"])
        return {
            "status": "RECOVERED_PASSIVE",
            "exact_match": gt_set == rec_set,
            "trajectory_ticks": n_ticks,
            "zero_clamps": True,
            "zero_resets": True,
            "required_rank_per_node": rec["required_rank_per_node"],
            "node_ranks": rec["node_ranks"],
            "max_rounding_error": rec["max_rounding_error"],
            "n_ground_truth_edges": len(gt_set),
            "n_recovered_edges": len(rec_set),
            "recovered_edges": [
                {"target": tgt, "sign": s, "mult": m, "factors": list(facs)} for (tgt, s, m, facs) in sorted(rec_set)
            ],
        }

    if mode == "hidden_relay_probe":
        ch_raw = payload.get("channels", [[2, 5], [5, 3], [8, 7]])
        channels = [(int(c[0]), int(c[1])) for c in ch_raw]
        h_cnt = len(channels)
        a_ex = GL_EXACT / G_EXACT
        xs = [Fraction(k, 8) for k in range(1, 2 * h_cnt + 1)]
        ys = []
        for x in xs:
            s_tot = sum((Fraction(m2) * (Fraction(m1) * x / (a_ex + Fraction(m1) * x)) for (m1, m2) in channels), Fraction(0))
            ys.append(s_tot / (a_ex + s_tot))
        return {
            "status": "OK",
            "true_channels": [list(c) for c in channels],
            "poles": mic.recover_hidden_pole_residue_exact(xs, ys, n_hidden=h_cnt),
            "conditioning": mic.audit_tomography_noise_conditioning(
                u1=float(payload.get("u1", 0.0)), u2=float(payload.get("u2", 2.0)), noise_eps=float(payload.get("noise_eps", 1e-3))
            ),
        }

    if mode == "trojan_r42":
        nodes, _, incoming, _, _, _, _, _ = _parse_graph_payload(payload)
        tgt = int(payload.get("target_node", 0))
        theia_check(0 <= tgt < len(nodes), "STUDIO-TROJAN-TGT", f"Invalid target_node={tgt}")
        scan = dict(
            mic.scan_and_neutralize_nonnegative_trojans(
                incoming,
                target_node=tgt,
                probe_amp=parse_frac(payload.get("probe_amp", "3/4")),
                theta_safe=parse_frac(payload.get("theta_safe", "1/5")),
            )
        )
        scan.pop("patched_incoming", None)
        scan["status"] = "OK"
        return scan

    if mode == "noninterference_r50":
        nodes, _, incoming, _, _, _, _, _ = _parse_graph_payload(payload)
        n = len(nodes)
        low_raw = payload.get("low_nodes")
        high_raw = payload.get("high_nodes")
        key_raw = payload.get("capability_keys")
        if isinstance(low_raw, list) and isinstance(high_raw, list):
            low_n = [int(x) for x in low_raw]
            high_n = [int(x) for x in high_raw]
            key_n = [int(x) for x in (key_raw or [])]
        else:
            low_n, high_n, key_n = [], [], []
            for idx, nd in enumerate(nodes):
                lb = str(nd.get("label", "")).upper()
                if "CAP" in lb or "KEY" in lb:
                    key_n.append(idx)
                elif lb.startswith("H_") or "HIGH" in lb or "SEC" in lb or "BYZ" in lb:
                    high_n.append(idx)
                elif lb.startswith("L_") or "LOW" in lb:
                    low_n.append(idx)
            if not low_n or not high_n:
                mid = max(1, n // 2)
                low_n, key_n, high_n = list(range(mid)), [], list(range(mid, n))
        return mic.audit_noninterference_and_capability_diodes(
            incoming, low_nodes=low_n, high_nodes=high_n, capability_keys=key_n, async_steps=int(payload.get("async_steps", 12))
        )

    if mode == "forest_tomography":
        widths = [parse_frac(x, Fraction(4)) for x in payload.get("widths", ["4", "5", "4"])]
        edges_raw = payload.get("couplings", [[0, 1, "1"], [1, 2, "3/2"]])
        edges_dict = {(int(a), int(b)): parse_frac(w, Fraction(1)) for a, b, w in edges_raw}
        mat = mic.build_symmetric_coupling_matrix(widths, edges_dict)
        L_val, L1_vals, L2_vals = mic.query_scalar_volume_minors(mat)
        rep = mic.bipartition_free_forest_tomography(L_val, L1_vals, L2_vals)
        return {
            "status": "OK",
            "forest_tomography": {
                "is_certified_forest": bool(rep.is_certified_forest),
                "n_nodes": int(rep.n_nodes),
                "cycle_rank_beta1": int(rep.cycle_rank_beta1),
                "recovered_widths": [str(w) for w in rep.recovered_widths],
                "recovered_amplitudes": {f"{a}-{b}": str(v) for (a, b), v in sorted(rep.recovered_amplitudes.items())},
                "recovered_energies": {f"{a}-{b}": str(v) for (a, b), v in sorted(rep.recovered_energies.items())},
            },
        }

    raise TheiaRefusal(f"THEIA[STUDIO-TOMO-MODE]: Unknown tomography mode {mode!r}")


def _get_morph_cache() -> dict[str, Any]:
    global _MORPH_CACHE
    if _MORPH_CACHE is None:
        zoo = _lazy_import("theia_dynamics.zoo")
        _MORPH_CACHE = dict(zoo.zoo_release_receipt(ticks=8))
    return _MORPH_CACHE


def api_structural_morphologies(payload: dict[str, Any]) -> dict[str, Any]:
    """24-System Cross-Domain Representation Zoo, `K* = 7` Morphologies & Twin Overlay."""
    zoo = _lazy_import("theia_dynamics.zoo")
    zoo_morph = _lazy_import("theia_dynamics.zoo.morphologies")
    mic = _lazy_import("theia_dynamics.core.microscope")
    mode = str(payload.get("mode", "overview")).strip()
    bundle = _get_morph_cache()
    em = bundle["emergence"]
    eval_by_id = {r["sys_id"]: r for r in bundle["zoo_evaluations"]}
    assign_by_id = em["system_assignments"]
    morph_title_by_code = {cl["morphology_code"]: cl["emergent_title"] for cl in em["emergent_morphologies"]}

    if mode == "overview":
        catalog: list[dict[str, Any]] = []
        for sp in zoo.SYSTEM_ZOO_REGISTRY:
            ev = eval_by_id[sp.sys_id]
            asg = assign_by_id[sp.sys_id]
            catalog.append(
                {
                    "sys_id": sp.sys_id,
                    "title": sp.title,
                    "human_discipline": sp.human_discipline,
                    "representation_tier": sp.representation_tier,
                    "lifting_primitives": list(sp.lifting_primitives),
                    "lean_backing": sp.lean_backing,
                    "summary": sp.summary,
                    "morphology_code": asg["morphology_code"],
                    "morphology_title": morph_title_by_code.get(asg["morphology_code"], ""),
                    "vital_node": ev["vital_node"],
                    "vital_calm_end": ev["vital_calm_end"],
                    "vital_stress_end": ev["vital_stress_end"],
                    "vital_matched_repair_end": ev["vital_matched_repair_end"],
                    "vital_wrong_medicine_end": ev["vital_wrong_medicine_end"],
                    "matched_repair_label": sp.matched_repair_label,
                    "wrong_medicine_label": sp.wrong_medicine_label,
                    "wrong_medicine_source_domain": sp.wrong_medicine_source_domain,
                    "iatrogenic_delta_vs_matched": ev["iatrogenic_delta_vs_matched"],
                    "iatrogenic_delta_vs_untreated": ev["iatrogenic_delta_vs_untreated"],
                }
            )
        return {
            "status": "OK",
            "schema": bundle["schema"],
            "release_receipt": bundle["release_receipt"],
            "invariant_axes": list(zoo_morph.INVARIANT_AXIS_NAMES),
            "representation_tier_census": bundle["representation_tier_census"],
            "core_lifting_primitives_census": bundle["core_lifting_primitives_census"],
            "emergence": em,
            "zoo_catalog": catalog,
            "exact_bisimulation_twins": bundle["exact_bisimulation_twins"],
            "obstructions": bundle["obstructions"],
        }

    if mode == "system_detail":
        sys_id = str(payload.get("sys_id", "bio_cytokine_immune_storm")).strip()
        theia_check(sys_id in zoo.SYSTEM_ZOO_BY_ID, "STUDIO-MORPH-SYS", f"Unknown sys_id={sys_id}")
        variant = str(payload.get("variant", "stressed")).strip()
        if variant not in ("calm", "stressed", "matched_repair", "wrong_medicine"):
            variant = "stressed"
        sp = zoo.SYSTEM_ZOO_BY_ID[sys_id]
        ev = dict(eval_by_id[sys_id])
        csr_base = zoo.compile_zoo_csr(sp.sys_id, len(sp.nodes), sp.edges, vital_idx=sp.vital_idx)
        plan = Physics(csr_base, rates=[nd.rate for nd in sp.nodes], complement_pairs=sp.complement_pairs)
        u_calm_f32 = np.asarray([float(sp.u_calm.get(i, Fraction(0, 1))) for i in range(len(sp.nodes))], dtype=np.float32)
        z_calm_f32 = np.asarray([float(nd.z_calm) for nd in sp.nodes], dtype=np.float32)
        tr_calm = plan.rollout_f32(z_calm_f32, u_calm_f32, ticks=8)
        ev["calm_series_vital"] = [round(float(st[sp.vital_idx]), 5) for st in tr_calm]
        fp = mic.extract_domain_blind_fingerprint(
            csr_base,
            [nd.rate for nd in sp.nodes],
            open_exit_mask=[nd.open_exit for nd in sp.nodes],
            unobserved_mask=[nd.unobserved_ledger for nd in sp.nodes],
        )
        asg = assign_by_id[sys_id]
        v_this = np.asarray(fp["vector"], dtype=np.float64)
        cross_twins: list[dict[str, Any]] = []
        intra_splits: list[dict[str, Any]] = []
        for other in zoo.SYSTEM_ZOO_REGISTRY:
            if other.sys_id == sys_id:
                continue
            v_oth = np.asarray(assign_by_id[other.sys_id]["vector"], dtype=np.float64)
            na, nb = float(np.linalg.norm(v_this)), float(np.linalg.norm(v_oth))
            cos = float(np.dot(v_this, v_oth) / (na * nb)) if (na > 1e-12 and nb > 1e-12) else 0.0
            dist = float(np.linalg.norm(v_this - v_oth))
            oth_m = assign_by_id[other.sys_id]["morphology_code"]
            if other.human_discipline != sp.human_discipline:
                cross_twins.append(
                    {
                        "sys_id": other.sys_id,
                        "title": other.title,
                        "human_discipline": other.human_discipline,
                        "morphology_code": oth_m,
                        "same_morphology": oth_m == asg["morphology_code"],
                        "cosine_similarity": round(cos, 4),
                        "euclidean_distance": round(dist, 4),
                    }
                )
            elif oth_m != asg["morphology_code"]:
                intra_splits.append(
                    {
                        "sys_id": other.sys_id,
                        "title": other.title,
                        "morphology_code": oth_m,
                        "matched_repair_label": other.matched_repair_label,
                        "euclidean_distance": round(dist, 4),
                    }
                )
        cross_twins.sort(key=lambda r: (-r["cosine_similarity"], r["euclidean_distance"]))
        intra_splits.sort(key=lambda r: -r["euclidean_distance"])

        base = dict(zoo.zoo_system_to_studio_preset(sys_id, variant=variant))
        base["vital_idx"] = sp.vital_idx
        return {
            "status": "OK",
            "sys_id": sys_id,
            "variant": variant,
            "title": sp.title,
            "human_discipline": sp.human_discipline,
            "summary": sp.summary,
            "representation_tier": sp.representation_tier,
            "lifting_primitives": list(sp.lifting_primitives),
            "lean_backing": sp.lean_backing,
            "matched_repair_label": sp.matched_repair_label,
            "wrong_medicine_label": sp.wrong_medicine_label,
            "wrong_medicine_source_domain": sp.wrong_medicine_source_domain,
            "vital_idx": sp.vital_idx,
            "morphology_code": asg["morphology_code"],
            "morphology_title": morph_title_by_code.get(asg["morphology_code"], ""),
            "fingerprint": fp,
            "evaluation": ev,
            "closest_cross_domain_twins": cross_twins[:4],
            "intra_domain_divergent_siblings": intra_splits[:4],
            "bench_preset": attach_guide(base),
        }

    if mode == "twin_overlay":
        sys_a = str(payload.get("sys_a", "bio_cytokine_immune_storm")).strip()
        sys_b = str(payload.get("sys_b", "fin_margin_firesale_spiral")).strip()
        theia_check(sys_a in zoo.SYSTEM_ZOO_BY_ID and sys_b in zoo.SYSTEM_ZOO_BY_ID, "STUDIO-MORPH-TWIN", "Unknown twin id")
        variant = str(payload.get("variant", "stressed")).strip()
        if variant not in ("calm", "stressed", "matched_repair", "wrong_medicine"):
            variant = "stressed"
        sa, sb = zoo.SYSTEM_ZOO_BY_ID[sys_a], zoo.SYSTEM_ZOO_BY_ID[sys_b]
        va = np.asarray(assign_by_id[sys_a]["vector"], dtype=np.float64)
        vb = np.asarray(assign_by_id[sys_b]["vector"], dtype=np.float64)
        na, nb = float(np.linalg.norm(va)), float(np.linalg.norm(vb))
        cos = float(np.dot(va, vb) / (na * nb)) if (na > 1e-12 and nb > 1e-12) else 0.0
        dist = float(np.linalg.norm(va - vb))
        exact_bisim = next(
            (b for b in bundle["exact_bisimulation_twins"] if {b["system_a"], b["system_b"]} == {sys_a, sys_b}), None
        )
        pr_a = dict(zoo.zoo_system_to_studio_preset(sys_a, variant=variant))
        pr_b = dict(zoo.zoo_system_to_studio_preset(sys_b, variant=variant))
        na_cnt = len(pr_a.get("nodes", []))
        dual_nodes: list[dict[str, Any]] = []
        for idx_a, nd_a in enumerate(pr_a.get("nodes", [])):
            col_x = 130 + idx_a * max(115, min(180, 680 // max(1, na_cnt - 1)))
            dual_nodes.append(
                {
                    **nd_a,
                    "label": f"A.{nd_a['label']}",
                    "zone": f"Twin A ({sa.human_discipline})",
                    "x": col_x,
                    "y": 140 + (idx_a % 2) * 26,
                }
            )
        nb_cnt = len(pr_b.get("nodes", []))
        for idx_b, nd_b in enumerate(pr_b.get("nodes", [])):
            col_x = 130 + idx_b * max(115, min(180, 680 // max(1, nb_cnt - 1)))
            dual_nodes.append(
                {
                    **nd_b,
                    "label": f"B.{nd_b['label']}",
                    "zone": f"Twin B ({sb.human_discipline})",
                    "x": col_x,
                    "y": 335 + (idx_b % 2) * 26,
                }
            )
        dual_edges: list[dict[str, Any]] = [dict(e) for e in pr_a.get("edges", [])]
        for eb in pr_b.get("edges", []):
            dual_edges.append(
                {
                    "target": int(eb["target"]) + na_cnt,
                    "sign": int(eb["sign"]),
                    "mult": int(eb["mult"]),
                    "factors": [int(f) + na_cnt for f in eb["factors"]],
                }
            )
        dual_preset = {
            "id": f"twin_{sys_a}_vs_{sys_b}_{variant}",
            "category": f"Cross-Domain Twins ({assign_by_id[sys_a]['morphology_code']})",
            "title": f"{sa.title} <-> {sb.title}",
            "law_summary": (
                f"Side-by-side structural twins ({sa.human_discipline} vs. {sb.human_discipline}, "
                f"variant={variant}): step both circuits together to watch identical Cost-and-Strain physics."
            ),
            "nodes": dual_nodes,
            "edges": dual_edges,
            "probes": [
                {"label": "Step Both Twins x1", "steps": 1},
                {"label": "Step Both Twins x8", "steps": 8},
            ],
        }
        return {
            "status": "OK",
            "sys_a": sys_a,
            "sys_b": sys_b,
            "variant": variant,
            "title_a": sa.title,
            "discipline_a": sa.human_discipline,
            "morphology_a": assign_by_id[sys_a]["morphology_code"],
            "matched_repair_a": sa.matched_repair_label,
            "eval_a": eval_by_id[sys_a],
            "title_b": sb.title,
            "discipline_b": sb.human_discipline,
            "morphology_b": assign_by_id[sys_b]["morphology_code"],
            "matched_repair_b": sb.matched_repair_label,
            "eval_b": eval_by_id[sys_b],
            "same_morphology": assign_by_id[sys_a]["morphology_code"] == assign_by_id[sys_b]["morphology_code"],
            "cosine_similarity": round(cos, 6),
            "euclidean_distance": round(dist, 6),
            "exact_bisimulation_certificate": exact_bisim,
            "dual_bench_preset": dual_preset,
        }

    raise TheiaRefusal(f"THEIA[STUDIO-MORPH-MODE]: Unsupported mode={mode}")
