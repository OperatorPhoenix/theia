"""theia_dynamics.core._microscope_pathway -- Generic Domain-Blind Pathway Microscope (`PM1..12`).

Provides exact, non-mutating, `-B -O`-safe pathway audits on ANY `TheiaCircuit`:
  - `audit_dark_rest_silence` (`DARK_SELF_SATURATION`),
  - `audit_layer_context_aliasing` (`CONTEXT_ALIASING_RANK1`),
  - `audit_hop_denominator_budget` (`HOP_DENOM_EXTINCTION`, `LOW_SNR_LATCH_DOMINANCE`, `NOGO_SHUNT_STARVATION`),
  - `count_distinct_roots_open_unit_exact`, `audit_decision_hidden_self_latch`, `scan_csr_self_latch_rows`
    (`HIDDEN_SELF_LATCH`, `TONIC_DECISION_IGNITION`),
  - `audit_newborn_action_symmetry` (`NEWBORN_SYMMETRY_BREAK`),
  - `audit_switching_vs_static_control` (`SWITCHING_STIMULUS_BLIND`),
  - `audit_cross_context_collateral` (`CROSS_CONTEXT_L6_COLLATERAL`),
  - `audit_latch_erasability` (`ORPHANED_ERASURE_GATE`),
  - `audit_micro_feature_acuity` (`FOVEAL_MICRO_CONTRAST_BLINDNESS`),
  - `PathwayDefect`, `PathwayDiagnosisSpec`, `PathwayDiagnosisReport`, `diagnose_csr_pathway`.
"""
from __future__ import annotations

from dataclasses import dataclass, field, fields
from fractions import Fraction
import json
import math
import time
from typing import Any, Mapping, Sequence

import numpy as np

from .physics import FastReconStepperF32
from .readout import bitwise_ulp_stats, recon_step_f32, noise_deadzone_exact
from .schema import (
    F32,
    GL_EXACT,
    GL_F32,
    G_EXACT,
    G_F32,
    NonMutationGuard,
    TheiaCircuit,
    TAU_EXACT,
    TAU_F32,
    build_csr_from_incoming,
    coerce_circuit,
    decode_edge_meta,
    theia_check,
)

PATHWAY_MICROSCOPE_SCHEMA_VERSION: str = "theia_pathway_microscope_v1"

DEFECT_DARK_SELF_SATURATION: str = "DARK_SELF_SATURATION"
DEFECT_CONTEXT_ALIASING_RANK1: str = "CONTEXT_ALIASING_RANK1"
DEFECT_HOP_DENOM_EXTINCTION: str = "HOP_DENOM_EXTINCTION"
DEFECT_HIDDEN_SELF_LATCH: str = "HIDDEN_SELF_LATCH"
DEFECT_TONIC_DECISION_IGNITION: str = "TONIC_DECISION_IGNITION"
DEFECT_LOW_SNR_LATCH_DOMINANCE: str = "LOW_SNR_LATCH_DOMINANCE"
DEFECT_NOGO_SHUNT_STARVATION: str = "NOGO_SHUNT_STARVATION"
DEFECT_NEWBORN_SYMMETRY_BREAK: str = "NEWBORN_SYMMETRY_BREAK"
DEFECT_SWITCHING_STIMULUS_BLIND: str = "SWITCHING_STIMULUS_BLIND"
DEFECT_CROSS_CONTEXT_L6_COLLATERAL: str = "CROSS_CONTEXT_L6_COLLATERAL"
DEFECT_ORPHANED_ERASURE_GATE: str = "ORPHANED_ERASURE_GATE"
DEFECT_FOVEAL_MICRO_CONTRAST_BLINDNESS: str = "FOVEAL_MICRO_CONTRAST_BLINDNESS"

PATHWAY_DEFECT_SEVERITY: dict[str, str] = {
    DEFECT_DARK_SELF_SATURATION: "critical",
    DEFECT_CONTEXT_ALIASING_RANK1: "critical",
    DEFECT_HIDDEN_SELF_LATCH: "critical",
    DEFECT_NEWBORN_SYMMETRY_BREAK: "critical",
    DEFECT_ORPHANED_ERASURE_GATE: "critical",
    DEFECT_FOVEAL_MICRO_CONTRAST_BLINDNESS: "major",
    DEFECT_HOP_DENOM_EXTINCTION: "major",
    DEFECT_LOW_SNR_LATCH_DOMINANCE: "major",
    DEFECT_NOGO_SHUNT_STARVATION: "major",
    DEFECT_SWITCHING_STIMULUS_BLIND: "major",
    DEFECT_CROSS_CONTEXT_L6_COLLATERAL: "major",
    DEFECT_TONIC_DECISION_IGNITION: "minor",
}
PATHWAY_DEFECT_CODES: tuple[str, ...] = tuple(PATHWAY_DEFECT_SEVERITY)
_SEVERITY_RANK: dict[str, int] = {"critical": 0, "major": 1, "minor": 2}

CRITICAL_SELF_LATCH_GAIN_EXACT: Fraction = 4 * GL_EXACT / G_EXACT
UNLOADED_UNIT_GAIN_EXACT: Fraction = G_EXACT / GL_EXACT
DEFAULT_ACTUATION_FLOOR: float = 1.0 / 32.0
_KICK_CEILING_F32: np.float32 = F32(1.0 - 2.0 ** -24)


def _need(cond: bool, code: str, msg: str) -> None:
    theia_check(bool(cond), f"PATHWAY-{code}", msg)


def _frac(x: Any) -> Fraction:
    """Exact rational value of `x` (binary floats convert exactly, strings parse as rationals)."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, (bool, np.bool_)):
        return Fraction(int(x))
    if isinstance(x, (int, np.integer)):
        return Fraction(int(x))
    if isinstance(x, str):
        return Fraction(x)
    return Fraction(float(x))


def _fstr(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def _fin(x: float | None, nd: int = 9) -> float | None:
    if x is None:
        return None
    xf = float(x)
    if not math.isfinite(xf):
        return None
    return round(xf, nd)


def _jsonable(obj: Any) -> Any:
    """Recursively convert numpy / Fraction / dataclass payloads to strict-JSON-safe Python values."""
    if obj is None or isinstance(obj, (bool, str)):
        return obj
    if isinstance(obj, np.bool_):
        return bool(obj)
    if isinstance(obj, (int, np.integer)):
        return int(obj)
    if isinstance(obj, (float, np.floating)):
        return _fin(float(obj), 12)
    if isinstance(obj, Fraction):
        return _fstr(obj)
    if isinstance(obj, np.ndarray):
        return [_jsonable(v) for v in obj.tolist()]
    if isinstance(obj, Mapping):
        return {str(k): _jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple, set, frozenset)):
        return [_jsonable(v) for v in obj]
    if hasattr(obj, "to_dict") and callable(obj.to_dict):
        return _jsonable(obj.to_dict())
    return str(obj)


def _as_coord_array(coords: Any, n: int, label: str) -> np.ndarray:
    if isinstance(coords, slice):
        arr = np.arange(n, dtype=np.int64)[coords]
    elif isinstance(coords, (int, np.integer)):
        arr = np.asarray([int(coords)], dtype=np.int64)
    else:
        arr = np.asarray(list(coords) if not isinstance(coords, np.ndarray) else coords, dtype=np.int64).ravel()
    _need(arr.size >= 1, "EMPTY-COORDS", f"Coordinate list '{label}' is empty")
    _need(int(arr.min()) >= 0 and int(arr.max()) < n, "COORD-RANGE", f"Coordinate list '{label}' outside [0, {n})")
    return arr.astype(np.intp)


def _is_coord_group(x: Any) -> bool:
    return isinstance(x, (slice, np.ndarray, list, tuple, range))


def _normalize_layers(layers: Any, n: int, default_name: str) -> dict[str, np.ndarray]:
    """Accept `{name: coords}`, a single coordinate sequence/slice, or a sequence of coordinate sequences."""
    if isinstance(layers, Mapping):
        out = {str(k): _as_coord_array(v, n, str(k)) for k, v in layers.items()}
    elif isinstance(layers, (list, tuple)) and len(layers) > 0 and all(_is_coord_group(v) for v in layers):
        out = {f"{default_name}_{k}": _as_coord_array(v, n, f"{default_name}_{k}") for k, v in enumerate(layers)}
    else:
        out = {default_name: _as_coord_array(layers, n, default_name)}
    _need(len(out) >= 1, "NO-LAYERS", "No coordinate layers supplied")
    return out


def _row_terms(csr: TheiaCircuit, i: int) -> list[tuple[int, int, tuple[int, ...]]]:
    """Decode coordinate `i`'s incoming hyperedges as `(sign, mult, factors)` in CSR slot order."""
    lo, hi = int(csr.row_off[i]), int(csr.row_off[i + 1])
    eds = csr.edges
    out: list[tuple[int, int, tuple[int, ...]]] = []
    for e in range(lo, hi):
        sg, m = decode_edge_meta(int(eds["meta"][e]))
        facs = [int(eds["j0"][e])]
        j1 = int(eds["j1"][e])
        j2 = int(eds["j2"][e])
        if j1 >= 0:
            facs.append(j1)
        if j2 >= 0:
            facs.append(j2)
        out.append((int(sg), int(m), tuple(facs)))
    return out


def _make_defect(
    code: str,
    audit: str,
    *,
    stage: str | None = None,
    coords: Sequence[int] = (),
    metric: float | None = None,
    threshold: float | None = None,
    detail: str = "",
) -> dict[str, Any]:
    _need(code in PATHWAY_DEFECT_SEVERITY, "UNKNOWN-DEFECT", f"Unknown defect code {code}")
    return {
        "code": code,
        "severity": PATHWAY_DEFECT_SEVERITY[code],
        "audit": audit,
        "stage": stage,
        "coords": [int(c) for c in list(coords)[:16]],
        "n_coords_flagged": int(len(coords)),
        "metric": _fin(metric),
        "threshold": _fin(threshold),
        "detail": detail,
    }


def _resolve_stepper(csr_like: Any, stepper: FastReconStepperF32 | None) -> FastReconStepperF32:
    if stepper is not None:
        _need(isinstance(stepper, FastReconStepperF32), "STEPPER-TYPE", "stepper must be a FastReconStepperF32")
        csr = coerce_circuit(csr_like)
        _need(
            int(csr.n_coords) == stepper.n and int(csr.edges.shape[0]) == stepper.n_edges,
            "STEPPER-MISMATCH",
            "Supplied stepper was built for a different CSR",
        )
        return stepper
    return FastReconStepperF32(csr_like)


def _guard_arrays(*objs: Any) -> list[np.ndarray]:
    out: list[np.ndarray] = []
    for o in objs:
        if isinstance(o, np.ndarray):
            out.append(o)
        elif isinstance(o, (list, tuple)):
            out.extend(v for v in o if isinstance(v, np.ndarray))
    return out


def audit_dark_rest_silence(
    csr_like: Any,
    layer_slices: Any,
    steps: int = 8,
    tol: float = 1e-5,
    *,
    u_dark: Any = None,
    z_start: np.ndarray | None = None,
    kick_level: float | None = 0.75,
    kick_steps: int = 32,
    kick_persist_thresh: float = 0.25,
    max_kick_persist_frac: float = 0.5,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Detect endogenous dark self-saturation on declared layers.

    Phase `cold`: from `z_start` (zeros by default) under the dark frame `u_dark` (zeros by default, or e.g. only
    tonic body/interoceptive pins lit) for `steps` steps; any layer coordinate above `tol` is cold dark ignition.
    With `u_dark == 0` and `z_start == 0` the cold phase is algebraically trivial (`z = 0, u = 0` is a fixed point of
    the non-negative law) and is reported as `cold_check_vacuous`.

    Phase `kicked` (when `kick_level` is set): every declared layer coordinate is set to `kick_level` and the dark
    frame is replayed for `kick_steps`; a layer whose fraction of coordinates still above `kick_persist_thresh`
    exceeds `max_kick_persist_frac` self-sustains in the dark (saturation, as opposed to a sparse memory latch).
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    layers = _normalize_layers(layer_slices, st.n, "layer")
    _need(int(steps) >= 1 and int(kick_steps) >= 1, "DARK-STEPS", "steps and kick_steps must be >= 1")
    defects: list[dict[str, Any]] = []
    with NonMutationGuard(*_guard_arrays(z_start, u_dark)):
        uf = st.u_full(u_dark)
        z = np.zeros(st.n, dtype=np.float32) if z_start is None else np.array(z_start, dtype=np.float32, copy=True)
        _need(z.shape == (st.n,), "DARK-Z-SHAPE", f"z_start shape {z.shape} != ({st.n},)")
        vacuous = (not np.any(uf)) and (not np.any(z))
        max_trace: dict[str, list[float]] = {nm: [] for nm in layers}
        for _ in range(int(steps)):
            z = st.step(z, uf)
            for nm, idx in layers.items():
                max_trace[nm].append(float(np.max(z[idx])))
        cold: dict[str, Any] = {}
        for nm, idx in layers.items():
            vals = z[idx].astype(np.float64)
            above = np.flatnonzero(vals > float(tol))
            cold[nm] = {
                "n_coords": int(idx.size),
                "max": _fin(float(np.max(vals))),
                "mean": _fin(float(np.mean(vals))),
                "n_above_tol": int(above.size),
                "max_trace": [_fin(v) for v in max_trace[nm]],
            }
            if above.size > 0:
                defects.append(
                    _make_defect(
                        DEFECT_DARK_SELF_SATURATION,
                        "dark_rest_silence",
                        stage=nm,
                        coords=[int(idx[k]) for k in above],
                        metric=float(np.max(vals)),
                        threshold=float(tol),
                        detail=(
                            f"cold dark ignition: {above.size}/{idx.size} '{nm}' coords exceed tol after {steps} "
                            f"dark steps (mean {float(np.mean(vals)):.6f})"
                        ),
                    )
                )

        kicked: dict[str, Any] | None = None
        if kick_level is not None:
            kv = F32(min(max(float(kick_level), 0.0), float(_KICK_CEILING_F32)))
            zk = z.copy()
            for idx in layers.values():
                zk[idx] = kv
            for _ in range(int(kick_steps)):
                zk = st.step(zk, uf)
            kicked = {}
            for nm, idx in layers.items():
                vals = zk[idx].astype(np.float64)
                persist = np.flatnonzero(vals > float(kick_persist_thresh))
                frac = float(persist.size) / float(idx.size)
                kicked[nm] = {
                    "kick_level": _fin(float(kv)),
                    "persisting_coords": int(persist.size),
                    "persist_fraction": _fin(frac),
                    "max_after": _fin(float(np.max(vals))),
                    "mean_after": _fin(float(np.mean(vals))),
                }
                if frac > float(max_kick_persist_frac):
                    defects.append(
                        _make_defect(
                            DEFECT_DARK_SELF_SATURATION,
                            "dark_rest_silence",
                            stage=nm,
                            coords=[int(idx[k]) for k in persist],
                            metric=frac,
                            threshold=float(max_kick_persist_frac),
                            detail=(
                                f"kicked dark saturation: {persist.size}/{idx.size} '{nm}' coords still > "
                                f"{kick_persist_thresh} after {kick_steps} dark steps from kick {float(kv):.4f}"
                            ),
                        )
                    )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "dark_rest_silence",
        "holds": len(defects) == 0,
        "steps": int(steps),
        "tol": float(tol),
        "cold_check_vacuous": bool(vacuous),
        "cold": cold,
        "kicked": kicked,
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def _cos_matrix(x: np.ndarray) -> np.ndarray:
    k = x.shape[0]
    norms = np.linalg.norm(x, axis=1)
    c = np.zeros((k, k), dtype=np.float64)
    for a in range(k):
        for b in range(k):
            na, nb = norms[a], norms[b]
            if na == 0.0 and nb == 0.0:
                c[a, b] = 1.0
            elif na == 0.0 or nb == 0.0:
                c[a, b] = 0.0
            else:
                c[a, b] = float(np.dot(x[a], x[b]) / (na * nb))
    return c


def _eff_rank(x: np.ndarray) -> tuple[float, float]:
    """Return `(exp(entropy of normalized squared singular values), rank-1 energy fraction)`."""
    if x.size == 0 or not np.any(x):
        return 0.0, 0.0
    sv = np.linalg.svd(x, compute_uv=False)
    e = sv.astype(np.float64) ** 2
    tot = float(np.sum(e))
    if tot <= 0.0:
        return 0.0, 0.0
    p = e / tot
    pz = p[p > 0.0]
    return float(math.exp(-float(np.sum(pz * np.log(pz))))), float(p[0])


def _mean_offdiag(c: np.ndarray) -> float:
    k = c.shape[0]
    if k < 2:
        return 1.0
    iu = np.triu_indices(k, 1)
    return float(np.mean(c[iu]))


def _stack_metrics(x: np.ndarray, active_thresh: float) -> dict[str, Any]:
    cmat = _cos_matrix(x)
    eff, r1 = _eff_rank(x)
    xc = x - np.mean(x, axis=0, keepdims=True)
    fro = float(np.linalg.norm(x))
    ctr = float(np.linalg.norm(xc)) / fro if fro > 0.0 else 0.0
    eff_c, _ = _eff_rank(xc)
    active = (x >= float(active_thresh)).sum(axis=1)
    rms_dev = np.sqrt(np.mean(xc ** 2, axis=1)) if x.shape[1] > 0 else np.zeros(x.shape[0])
    winners = [int(np.argmax(row)) if float(np.max(row)) > 0.0 else -1 for row in x]
    return {
        "cos_matrix": [[_fin(v, 6) for v in row] for row in cmat.tolist()],
        "mean_cos": _fin(_mean_offdiag(cmat)),
        "max_offdiag_cos": _fin(float(np.max(cmat[np.triu_indices(x.shape[0], 1)])) if x.shape[0] >= 2 else 1.0),
        "eff_rank": _fin(eff),
        "rank1_energy": _fin(r1),
        "centered_contrast": _fin(ctr),
        "centered_eff_rank": _fin(eff_c),
        "active_counts": [int(a) for a in active.tolist()],
        "active_fraction": [_fin(float(a) / float(x.shape[1])) for a in active.tolist()],
        "per_stimulus_rms_dev_from_mean": [_fin(float(v)) for v in rms_dev.tolist()],
        "winner_index": winners,
        "n_distinct_winners": len({w for w in winners if w >= 0}),
        "all_zero": bool(not np.any(x)),
        "_raw": {"mean_cos": _mean_offdiag(cmat), "eff_rank": eff, "ctr": ctr},
    }


def audit_layer_context_aliasing(
    csr_like: Any,
    z0: np.ndarray | None,
    stimulus_frames_u: Sequence[Any],
    layer_coords: Any,
    steps: int = 8,
    active_thresh: float = 0.25,
    *,
    stimulus_labels: Sequence[str] | None = None,
    max_mean_cos: float = 0.985,
    min_eff_rank: float = 1.5,
    min_centered_contrast: float = 0.01,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Exact multi-stimulus verified aliasing audit per layer (ordered upstream -> downstream).

    Each stimulus frame is replayed from a fresh copy of `z0` for `steps` steps; the settled layer vectors form
    `X in [0, 1)^{K x |layer|}`. Reports the Gram cosine matrix, mean off-diagonal cosine, effective rank
    (uncentered and centered), centered contrast `||X - Xbar||_F / ||X||_F`, active-unit counts / sparsity,
    per-stimulus deviation from the stimulus mean, winners, and exact bit-identical alias witness pairs (distinct
    inputs, identical layer state => no downstream readout can respond differently: verified). A layer is flagged
    `CONTEXT_ALIASING_RANK1` when the inputs are distinct yet `mean_cos >= max_mean_cos`, `eff_rank < min_eff_rank`
    or `centered_contrast < min_centered_contrast`. `first_aliased_layer` localizes the kill point.
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    frames = list(stimulus_frames_u)
    _need(len(frames) >= 2, "ALIAS-FRAMES", "Need >= 2 stimulus frames for an aliasing audit")
    layers = _normalize_layers(layer_coords, st.n, "layer")
    labels = [str(s) for s in stimulus_labels] if stimulus_labels is not None else [f"stim_{k}" for k in range(len(frames))]
    _need(len(labels) == len(frames), "ALIAS-LABELS", "stimulus_labels length must match frames")
    defects: list[dict[str, Any]] = []
    with NonMutationGuard(*_guard_arrays(z0, frames)):
        u_stack = np.stack([st.u_full(f).astype(np.float64) for f in frames])
        states = [st.rollout(z0, f, int(steps)) for f in frames]
    k_fr = len(frames)
    identical_inputs = [
        (a, b) for a in range(k_fr) for b in range(a + 1, k_fr) if np.array_equal(u_stack[a], u_stack[b])
    ]
    inputs_distinct = len(identical_inputs) == 0
    in_m = _stack_metrics(u_stack, active_thresh)
    in_raw = in_m.pop("_raw")
    per_layer: dict[str, Any] = {}
    first_aliased: str | None = None
    for nm, idx in layers.items():
        x = np.stack([s[idx].astype(np.float64) for s in states])
        m = _stack_metrics(x, active_thresh)
        raw = m.pop("_raw")
        witnesses = [
            [labels[a], labels[b]]
            for a in range(k_fr)
            for b in range(a + 1, k_fr)
            if not np.array_equal(u_stack[a], u_stack[b]) and np.array_equal(states[a][idx], states[b][idx])
        ]
        m["exact_identical_state_alias_pairs"] = witnesses
        m["contrast_retention_vs_input"] = _fin(raw["ctr"] / in_raw["ctr"]) if in_raw["ctr"] > 0.0 else None
        reasons: list[str] = []
        if raw["mean_cos"] >= float(max_mean_cos):
            reasons.append(f"mean_cos {raw['mean_cos']:.6f} >= {max_mean_cos}")
        if raw["eff_rank"] < float(min_eff_rank):
            reasons.append(f"eff_rank {raw['eff_rank']:.4f} < {min_eff_rank}")
        if raw["ctr"] < float(min_centered_contrast):
            reasons.append(f"centered_contrast {raw['ctr']:.6f} < {min_centered_contrast}")
        aliased = bool(inputs_distinct and reasons)
        m["aliased"] = aliased
        per_layer[nm] = m
        if aliased:
            if first_aliased is None:
                first_aliased = nm
            defects.append(
                _make_defect(
                    DEFECT_CONTEXT_ALIASING_RANK1,
                    "layer_context_aliasing",
                    stage=nm,
                    coords=[int(c) for c in idx[:16]],
                    metric=raw["mean_cos"],
                    threshold=float(max_mean_cos),
                    detail=(
                        f"'{nm}' collapses {k_fr} distinct stimuli: " + "; ".join(reasons)
                        + (" (layer identically zero)" if m["all_zero"] else "")
                        + (f"; {len(witnesses)} exact identical-state pairs" if witnesses else "")
                    ),
                )
            )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "layer_context_aliasing",
        "holds": len(defects) == 0,
        "n_stimuli": k_fr,
        "stimulus_labels": labels,
        "steps": int(steps),
        "active_thresh": float(active_thresh),
        "inputs_distinct": inputs_distinct,
        "identical_input_pairs": [[labels[a], labels[b]] for a, b in identical_inputs],
        "input_metrics": {k: in_m[k] for k in ("mean_cos", "eff_rank", "centered_contrast")},
        "layers": per_layer,
        "layer_order": list(layers.keys()),
        "first_aliased_layer": first_aliased,
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def _term_category(i: int, sg: int, facs: tuple[int, ...], tonic: set[int], nogo: set[int]) -> str:
    if sg > 0:
        if i in facs:
            return "self_latch"
        if all(f in tonic for f in facs):
            return "tonic"
        return "signal"
    if sg < 0:
        return "subtractive"
    if any(f in nogo for f in facs):
        return "nogo_shunt"
    if i in facs:
        return "self_shunt"
    return "shunt"


def audit_hop_denominator_budget(
    csr_like: Any,
    z_state: np.ndarray,
    u_vec: Any,
    target_coords: Sequence[int],
    *,
    tonic_coords: Sequence[int] = (),
    nogo_coords: Sequence[int] = (),
    min_unit_gain: float = 0.05,
    min_snr_signal_over_latch: float = 1.5,
    min_nogo_share: float = 0.10,
    nogo_active_thresh: float = 0.25,
    top_k: int = 8,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Residual-zero exact decomposition of `y_i = (u_i + g S_i) / (g_L + |u_i| + g D_i)` per incoming term.

    The state is read exactly (`Fraction(float32)`), every hyperedge is classified as `self_latch`, `tonic`
    (all factors in `tonic_coords`), `signal`, `subtractive`, `shunt`, `self_shunt` or `nogo_shunt` (any factor
    in `nogo_coords`), and the category sums reproduce numerator and denominator with an exact `0` rational
    residual. Reports verified denominator loading `g D / den`, inhibitory share `D_inh / D` (`s <= 0` terms),
    NO-GO share of the denominator, unit excitatory transfer gain `g (1 - y) / den` (vs `g / g_L` unloaded),
    and `SNR = signal / self_latch` positive flux; plus the `float32` step error vs the exact rational target.
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    csr = st.csr
    tgt = _as_coord_array(target_coords, st.n, "target_coords")
    tonic = {int(c) for c in tonic_coords}
    nogo = {int(c) for c in nogo_coords}
    sens = {int(c) for c in csr.sens_idx.tolist()}
    defects: list[dict[str, Any]] = []
    reports: list[dict[str, Any]] = []
    with NonMutationGuard(*_guard_arrays(z_state, u_vec)):
        zf = np.asarray(z_state, dtype=np.float32)
        _need(zf.shape == (st.n,), "BUDGET-Z-SHAPE", f"z_state shape {zf.shape} != ({st.n},)")
        uf = st.u_full(u_vec)
        z_next_f32, _s32, _d32, y_f32, _den32 = st.step_full(zf, uf)
        cache: dict[int, Fraction] = {}

        def zval(j: int) -> Fraction:
            v = cache.get(j)
            if v is None:
                v = Fraction(float(zf[j]))
                cache[j] = v
            return v

        for i in (int(x) for x in tgt):
            terms = _row_terms(csr, i)
            u_i = Fraction(float(uf[i]))
            s_cat = {c: Fraction(0) for c in _BUDGET_CATS}
            d_cat = {c: Fraction(0) for c in _BUDGET_CATS}
            recs: list[dict[str, Any]] = []
            nogo_wired = 0
            nogo_act = 0.0
            for sg, m, facs in terms:
                p = Fraction(1)
                for f in facs:
                    p *= zval(f)
                cat = _term_category(i, sg, facs, tonic, nogo)
                signed = Fraction(sg * m) * p
                absmp = Fraction(m) * abs(p)
                s_cat[cat] += signed
                d_cat[cat] += absmp
                if cat == "nogo_shunt":
                    nogo_wired += 1
                    nogo_act = max(nogo_act, max(float(zf[f]) for f in facs if f in nogo))
                recs.append({"sign": sg, "mult": m, "factors": list(facs), "category": cat, "signed": signed, "abs": absmp})
            s_tot = sum(s_cat.values(), Fraction(0))
            d_tot = sum(d_cat.values(), Fraction(0))
            num = u_i + g * s_tot
            den = g_l + abs(u_i) + g * d_tot
            # Exact identity check (category split vs direct per-term accumulation).
            s_direct = sum((r["signed"] for r in recs), Fraction(0))
            d_direct = sum((r["abs"] for r in recs), Fraction(0))
            resid = abs(s_direct - s_tot) + abs(d_direct - d_tot)
            _need(resid == 0, "BUDGET-RESIDUAL", f"Nonzero exact decomposition residual {resid} at coord {i}")
            active = (u_i != 0) or (d_tot != 0)
            y = (num / den) if active else Fraction(0)
            z_ex = (y - tau) if y > tau else ((y + tau) if y < -tau else Fraction(0))
            pos_tot = (u_i if u_i > 0 else Fraction(0)) + g * (s_cat["self_latch"] + s_cat["tonic"] + s_cat["signal"])
            latch_pos = g * s_cat["self_latch"]
            sig_pos = g * s_cat["signal"]
            d_inh = d_cat["subtractive"] + d_cat["shunt"] + d_cat["self_shunt"] + d_cat["nogo_shunt"]
            unit_gain = g * (1 - y) / den if den > 0 else Fraction(0)
            snr = float(sig_pos / latch_pos) if latch_pos > 0 else None
            nogo_share = float(g * d_cat["nogo_shunt"] / den) if den > 0 else 0.0
            has_signal_terms = any(r["category"] == "signal" for r in recs)
            recs_sorted = sorted(recs, key=lambda r: float(r["abs"]), reverse=True)[: max(1, int(top_k))]
            rep = {
                "coord": i,
                "is_sensory": i in sens,
                "deg_in": len(terms),
                "u": _fin(float(u_i)),
                "numerator_exact": _fstr(num),
                "denominator_exact": _fstr(den),
                "decomposition_residual_exact": "0",
                "y_exact": _fin(float(y)),
                "z_next_exact": _fin(float(z_ex)),
                "z_next_f32": _fin(float(z_next_f32[i])),
                "f32_vs_exact_abs_err": _fin(abs(float(z_next_f32[i]) - float(z_ex)), 12),
                "numerator_positive_shares": {
                    "input_u": _fin(float((u_i if u_i > 0 else 0) / pos_tot)) if pos_tot > 0 else 0.0,
                    "self_latch": _fin(float(latch_pos / pos_tot)) if pos_tot > 0 else 0.0,
                    "tonic": _fin(float(g * s_cat["tonic"] / pos_tot)) if pos_tot > 0 else 0.0,
                    "signal": _fin(float(sig_pos / pos_tot)) if pos_tot > 0 else 0.0,
                },
                "denominator_shares": {
                    "leak_gL": _fin(float(g_l / den)),
                    "input_abs_u": _fin(float(abs(u_i) / den)),
                    **{c: _fin(float(g * d_cat[c] / den)) for c in _BUDGET_CATS},
                },
                "denominator_loading": _fin(float(g * d_tot / den)),
                "inh_share_of_D": _fin(float(d_inh / d_tot)) if d_tot > 0 else 0.0,
                "inh_share_of_den": _fin(float(g * d_inh / den)),
                "nogo_share_of_den": _fin(nogo_share),
                "nogo_terms_wired": nogo_wired,
                "nogo_max_factor_activity": _fin(nogo_act),
                "unit_excitatory_gain": _fin(float(unit_gain)),
                "unloaded_unit_gain": _fin(float(g / g_l)),
                "attenuation_vs_unloaded": _fin(float((g / g_l) / unit_gain)) if unit_gain > 0 else None,
                "snr_signal_over_latch": _fin(snr),
                "top_terms": [
                    {
                        "sign": r["sign"],
                        "mult": r["mult"],
                        "factors": r["factors"],
                        "factor_values": [_fin(float(zf[f])) for f in r["factors"]],
                        "category": r["category"],
                        "numerator_flux": _fin(float(g * r["signed"])),
                        "den_share": _fin(float(g * r["abs"] / den)),
                    }
                    for r in recs_sorted
                ],
            }
            reports.append(rep)
            if has_signal_terms and float(unit_gain) < float(min_unit_gain):
                defects.append(
                    _make_defect(
                        DEFECT_HOP_DENOM_EXTINCTION,
                        "hop_denominator_budget",
                        coords=[i],
                        metric=float(unit_gain),
                        threshold=float(min_unit_gain),
                        detail=(
                            f"coord {i}: unit excitatory gain {float(unit_gain):.5f} "
                            f"({float((g / g_l) / unit_gain) if unit_gain > 0 else float('inf'):.1f}x below unloaded "
                            f"{float(g / g_l):.4f}); denominator loading {float(g * d_tot / den):.4f}"
                        ),
                    )
                )
            if snr is not None and snr < float(min_snr_signal_over_latch):
                defects.append(
                    _make_defect(
                        DEFECT_LOW_SNR_LATCH_DOMINANCE,
                        "hop_denominator_budget",
                        coords=[i],
                        metric=snr,
                        threshold=float(min_snr_signal_over_latch),
                        detail=f"coord {i}: signal/self-latch positive flux {snr:.4f} (self-latch dominates the numerator)",
                    )
                )
            if nogo_wired > 0 and nogo_act >= float(nogo_active_thresh) and nogo_share < float(min_nogo_share):
                defects.append(
                    _make_defect(
                        DEFECT_NOGO_SHUNT_STARVATION,
                        "hop_denominator_budget",
                        coords=[i],
                        metric=nogo_share,
                        threshold=float(min_nogo_share),
                        detail=(
                            f"coord {i}: active NO-GO factor ({nogo_act:.4f}) contributes only "
                            f"{nogo_share:.4f} of the denominator"
                        ),
                    )
                )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "hop_denominator_budget",
        "holds": len(defects) == 0,
        "constants": {"g": _fstr(g), "g_L": _fstr(g_l), "tau": _fstr(tau)},
        "targets": reports,
        "max_f32_vs_exact_abs_err": _fin(max((r["f32_vs_exact_abs_err"] or 0.0) for r in reports), 12),
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def _poly_trim(p: Sequence[Fraction]) -> list[Fraction]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q if q else [Fraction(0)]


def _poly_is_zero(p: Sequence[Fraction]) -> bool:
    return all(c == 0 for c in p)


def _poly_eval(p: Sequence[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _poly_deriv(p: Sequence[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return _poly_trim([Fraction(k) * p[k] for k in range(1, len(p))])


def _poly_rem(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    bb = _poly_trim(b)
    _need(not _poly_is_zero(bb), "POLY-DIV0", "Polynomial division by zero")
    r = _poly_trim(a)
    db = len(bb) - 1
    lead = bb[-1]
    while (not _poly_is_zero(r)) and (len(r) - 1) >= db:
        coef = r[-1] / lead
        shift = len(r) - 1 - db
        for k in range(len(bb)):
            r[shift + k] -= coef * bb[k]
        r = _poly_trim(r[:-1]) if len(r) > 1 else [Fraction(0)]
    return r


def _sturm_chain(p: Sequence[Fraction]) -> list[list[Fraction]]:
    p0 = _poly_trim(p)
    chain = [p0]
    p1 = _poly_deriv(p0)
    if _poly_is_zero(p1):
        return chain
    chain.append(p1)
    while True:
        r = _poly_rem(chain[-2], chain[-1])
        if _poly_is_zero(r):
            break
        chain.append([-c for c in r])
    return chain


def _sign_changes(chain: Sequence[Sequence[Fraction]], x: Fraction) -> int:
    prev = 0
    n_ch = 0
    for q in chain:
        v = _poly_eval(q, x)
        if v == 0:
            continue
        s = 1 if v > 0 else -1
        if prev != 0 and s != prev:
            n_ch += 1
        prev = s
    return n_ch


def count_distinct_roots_open_unit_exact(p: Sequence[Fraction]) -> int:
    """Exact Sturm count of distinct real roots of a rational polynomial (low -> high coefficients) in `(0, 1)`."""
    chain = _sturm_chain(p)
    eps = Fraction(1, 1 << 40)
    lo, hi = Fraction(0), Fraction(1)
    if _poly_eval(chain[0], lo) == 0:
        lo = eps
    if _poly_eval(chain[0], hi) == 0:
        hi = 1 - eps
    return int(_sign_changes(chain, lo) - _sign_changes(chain, hi))


def _roots_open_unit_f64(p: Sequence[Fraction], grid: int = 2048) -> list[float]:
    coeffs_hi = [float(c) for c in reversed(p)]
    xs = np.linspace(0.0, 1.0, int(grid) + 1)[1:-1]
    vals = np.polyval(coeffs_hi, xs)
    roots: list[float] = []
    for k in range(len(xs) - 1):
        a, b = vals[k], vals[k + 1]
        if a == 0.0:
            roots.append(float(xs[k]))
        elif a * b < 0.0:
            lo, hi = float(xs[k]), float(xs[k + 1])
            flo = a
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                fm = float(np.polyval(coeffs_hi, mid))
                if (fm < 0.0) == (flo < 0.0):
                    lo, flo = mid, fm
                else:
                    hi = mid
            roots.append(0.5 * (lo + hi))
    return roots


def _analyze_zero_upstream_row(
    terms: Sequence[tuple[int, int, tuple[int, ...]]],
    i: int,
    wake_vals: Mapping[int, Fraction],
    *,
    g: Fraction,
    g_l: Fraction,
    tau: Fraction,
    numeric_roots: bool = True,
) -> dict[str, Any]:
    """Reduce row `i` to the 1-D map `z' = noise_deadzone(g A(z) / (g_L + g B(z)))` with every factor other than `i`
    and the declared wake coordinates held at `0` (zero evidence, zero inhibition), and certify its fixed points.
    """
    a = [Fraction(0)] * 4
    b = [Fraction(0)] * 4
    kept: list[dict[str, Any]] = []
    for sg, m, facs in terms:
        k = sum(1 for f in facs if f == i)
        w = Fraction(1)
        alive = True
        for f in facs:
            if f == i:
                continue
            wv = wake_vals.get(f)
            if wv is None:
                alive = False
                break
            w *= wv
        if not alive or w == 0:
            continue
        a[k] += Fraction(sg * m) * w
        b[k] += Fraction(m) * abs(w)
        kept.append({"sign": sg, "mult": m, "factors": list(facs), "self_order": k, "weight": _fstr(w)})
    base = [g_l + g * b[0], g * b[1], g * b[2], g * b[3]]
    rhs = [tau * base[0]] + [tau * base[k] + base[k - 1] for k in range(1, 4)] + [base[3]]
    poly = _poly_trim([(g * a[k] if k < 4 else Fraction(0)) - rhs[k] for k in range(5)])
    n_roots = count_distinct_roots_open_unit_exact(poly)
    f0 = (g * a[0]) / base[0]
    ignites = f0 > tau
    quad_only = a[0] == 0 and a[1] == 0 and a[3] == 0 and all(a[k] == b[k] for k in range(4))
    roots = _roots_open_unit_f64(poly) if (numeric_roots and n_roots > 0) else []
    hidden = (not ignites) and n_roots >= 1
    return {
        "coord": int(i),
        "reduced_numerator_coeffs": [_fstr(c) for c in a],
        "reduced_denominator_coeffs": [_fstr(c) for c in b],
        "quadratic_c_eff": _fstr(a[2]),
        "quadratic_c_eff_float": _fin(float(a[2])),
        "critical_c_eff": _fstr(4 * g_l / g),
        "closed_form_quadratic_only": bool(quad_only),
        "closed_form_latch": bool(quad_only and a[2] >= 4 * g_l / g),
        "fixed_point_polynomial": [_fstr(c) for c in poly],
        "n_nonzero_fixed_points_exact": int(n_roots),
        "tonic_c0": _fstr(a[0]),
        "ignites_from_zero": bool(ignites),
        "hidden_self_latch": bool(hidden),
        "separatrix_z": _fin(min(roots)) if (roots and not ignites) else None,
        "latched_fixed_point_z": _fin(max(roots)) if roots else None,
        "kept_terms": kept,
    }


def _wake_map(wake_coord: Any, wake_val: Any) -> dict[int, Fraction]:
    if wake_coord is None:
        return {}
    if isinstance(wake_coord, Mapping):
        return {int(k): _frac(v) for k, v in wake_coord.items()}
    if isinstance(wake_coord, (int, np.integer)):
        return {int(wake_coord): _frac(wake_val)}
    return {int(c): _frac(wake_val) for c in wake_coord}


def audit_decision_hidden_self_latch(
    csr_like: Any,
    decision_coords: Sequence[int],
    wake_coord: Any,
    wake_val: Any = Fraction(17, 20),
    *,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Static, rollout-free certificate that a decision coordinate cannot hold itself without upstream support.

    For each decision coordinate the row is reduced with every non-self, non-wake factor at `0` and wake
    coordinates at `wake_val` (a `{coord: value}` mapping is also accepted). The reduced fixed-point polynomial
    `P(z) = g A(z) - (z + tau)(g_L + g B(z))` (degree `<= 4`) has its distinct roots in `(0, 1)` counted EXACTLY by a
    Sturm sequence. `HIDDEN_SELF_LATCH`: `z = 0` is a fixed point yet a nonzero fixed point exists (once kicked, the
    decision holds with zero evidence: an unconditional lock-in). For a pure Order-2 row this reduces to the
    closed form `c_eff >= 4 g_L / g = 64/11`. `TONIC_DECISION_IGNITION`: the decision ignites from `z = 0` with zero
    evidence (wake-only tonic drive).
    """
    t0 = time.perf_counter()
    csr = coerce_circuit(csr_like)
    n = int(csr.n_coords)
    dec = _as_coord_array(decision_coords, n, "decision_coords")
    wv = _wake_map(wake_coord, wake_val)
    for c in wv:
        _need(0 <= c < n, "WAKE-RANGE", f"wake coord {c} outside [0, {n})")
    sens = {int(c) for c in csr.sens_idx.tolist()}
    rows = []
    for i in (int(x) for x in dec):
        rep = _analyze_zero_upstream_row(_row_terms(csr, i), i, wv, g=g, g_l=g_l, tau=tau)
        rep["is_sensory"] = i in sens
        rows.append(rep)
    hidden = [r["coord"] for r in rows if r["hidden_self_latch"]]
    tonic = [r["coord"] for r in rows if r["ignites_from_zero"]]
    defects: list[dict[str, Any]] = []
    if hidden:
        worst = max((r for r in rows if r["hidden_self_latch"]), key=lambda r: float(r["quadratic_c_eff_float"] or 0.0))
        defects.append(
            _make_defect(
                DEFECT_HIDDEN_SELF_LATCH,
                "decision_hidden_self_latch",
                coords=hidden,
                metric=float(worst["quadratic_c_eff_float"] or 0.0),
                threshold=float(4 * g_l / g),
                detail=(
                    f"{len(hidden)}/{len(rows)} decision coords hold a nonzero fixed point with zero upstream support "
                    f"(worst coord {worst['coord']}: Order-2 c_eff = {worst['quadratic_c_eff']} vs critical "
                    f"{_fstr(4 * g_l / g)}, latched z ~ {worst['latched_fixed_point_z']})"
                ),
            )
        )
    if tonic:
        defects.append(
            _make_defect(
                DEFECT_TONIC_DECISION_IGNITION,
                "decision_hidden_self_latch",
                coords=tonic,
                detail=f"{len(tonic)}/{len(rows)} decision coords ignite from z = 0 on wake-only tonic drive",
            )
        )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "decision_hidden_self_latch",
        "holds": len(defects) == 0,
        "wake_values": {str(k): _fstr(v) for k, v in wv.items()},
        "critical_c_eff": _fstr(4 * g_l / g),
        "rows": rows,
        "hidden_self_latch_coords": hidden,
        "tonic_ignition_coords": tonic,
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def scan_csr_self_latch_rows(
    csr_like: Any,
    *,
    wake_coord: Any = None,
    wake_val: Any = Fraction(17, 20),
    coords: Sequence[int] | None = None,
    max_rows: int | None = None,
    top_k: int = 16,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
) -> dict[str, Any]:
    """Static census of every row carrying a positive self-referencing hyperedge, classified exactly as bistable
    (zero-upstream nonzero fixed point), tonic-igniting, or self-clearing. Vectorized prefilter + exact Sturm per row.
    """
    t0 = time.perf_counter()
    csr = coerce_circuit(csr_like)
    n = int(csr.n_coords)
    roff = np.asarray(csr.row_off, dtype=np.int64)
    eds = csr.edges
    deg = roff[1:] - roff[:-1]
    e_tgt = np.repeat(np.arange(n, dtype=np.int64), deg)
    sign = (np.asarray(eds["meta"], dtype=np.uint32) & np.uint32(0xF)).astype(np.int32) - 1
    selfref = (
        (np.asarray(eds["j0"], dtype=np.int64) == e_tgt)
        | (np.asarray(eds["j1"], dtype=np.int64) == e_tgt)
        | (np.asarray(eds["j2"], dtype=np.int64) == e_tgt)
    ) & (sign > 0)
    cand = np.unique(e_tgt[selfref])
    if coords is not None:
        cand = np.intersect1d(cand, _as_coord_array(coords, n, "coords").astype(np.int64))
    truncated = False
    if max_rows is not None and cand.size > int(max_rows):
        cand = cand[: int(max_rows)]
        truncated = True
    wv = _wake_map(wake_coord, wake_val)
    n_bist = 0
    n_tonic = 0
    bist_c: list[tuple[float, int, str]] = []
    for i in (int(x) for x in cand):
        rep = _analyze_zero_upstream_row(_row_terms(csr, i), i, wv, g=g, g_l=g_l, tau=tau, numeric_roots=False)
        if rep["hidden_self_latch"]:
            n_bist += 1
            bist_c.append((float(rep["quadratic_c_eff_float"] or 0.0), i, rep["quadratic_c_eff"]))
        if rep["ignites_from_zero"]:
            n_tonic += 1
    bist_c.sort(reverse=True)
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "scan_self_latch_rows",
        "n_coords": n,
        "n_candidate_rows": int(cand.size),
        "truncated": truncated,
        "n_bistable_rows": n_bist,
        "n_tonic_igniting_rows": n_tonic,
        "n_self_clearing_rows": int(cand.size) - n_bist - n_tonic,
        "top_bistable_by_quadratic_c_eff": [{"coord": c, "quadratic_c_eff": s} for _, c, s in bist_c[: int(top_k)]],
        "wake_values": {str(k): _fstr(v) for k, v in wv.items()},
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def audit_newborn_action_symmetry(
    csr_like: Any,
    action_drive_coords: Any,
    cue_frames_u: Sequence[Any],
    steps: int = 8,
    tol: float = 1e-6,
    *,
    cue_labels: Sequence[str] | None = None,
    include_dark: bool = True,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """`P5` newborn neutrality: from `z0 = 0`, every cue frame must leave each declared action stage (one coordinate
    per action channel; a `{stage: coords}` mapping audits several stages) exactly channel-symmetric
    (`max - min <= tol`). A cue-locked winner pattern (different cues -> different winning channels) at birth is a
    hardwired reflex that steals the discovery work `Experienced >> Newborn` reserves for learning.
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    stages = _normalize_layers(action_drive_coords, st.n, "action_drive")
    frames = list(cue_frames_u)
    _need(len(frames) >= 1, "NEWBORN-CUES", "Need >= 1 cue frame")
    labels = [str(s) for s in cue_labels] if cue_labels is not None else [f"cue_{k}" for k in range(len(frames))]
    _need(len(labels) == len(frames), "NEWBORN-LABELS", "cue_labels length must match cue frames")
    if include_dark:
        frames = [None] + frames
        labels = ["dark"] + labels
    defects: list[dict[str, Any]] = []
    with NonMutationGuard(*_guard_arrays(list(cue_frames_u))):
        states = [st.rollout(None, f, int(steps)) for f in frames]
    per_stage: dict[str, Any] = {}
    for nm, idx in stages.items():
        spans: list[float] = []
        winners: list[int] = []
        values: list[list[float | None]] = []
        for s in states:
            v = s[idx].astype(np.float64)
            sp = float(np.max(v) - np.min(v))
            spans.append(sp)
            winners.append(int(np.argmax(v)) if sp > float(tol) else -1)
            values.append([_fin(x) for x in v.tolist()])
        k_worst = int(np.argmax(spans))
        cue_winners = {w for w in winners if w >= 0}
        per_stage[nm] = {
            "n_channels": int(idx.size),
            "max_span": _fin(spans[k_worst], 12),
            "worst_cue": labels[k_worst],
            "spans": [_fin(x, 12) for x in spans],
            "winners": winners,
            "cue_locked_reflex": bool(len(cue_winners) >= 2),
            "values": values,
        }
        if spans[k_worst] > float(tol):
            defects.append(
                _make_defect(
                    DEFECT_NEWBORN_SYMMETRY_BREAK,
                    "newborn_action_symmetry",
                    stage=nm,
                    coords=[int(c) for c in idx],
                    metric=spans[k_worst],
                    threshold=float(tol),
                    detail=(
                        f"newborn '{nm}' channel span {spans[k_worst]:.6g} under cue '{labels[k_worst]}'"
                        + (f"; cue-locked winners {sorted(cue_winners)}" if len(cue_winners) >= 2 else "")
                    ),
                )
            )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "newborn_action_symmetry",
        "holds": len(defects) == 0,
        "steps": int(steps),
        "tol": float(tol),
        "cue_labels": labels,
        "stages": per_stage,
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def _run_segments(
    st: FastReconStepperF32,
    z0: np.ndarray | None,
    seq: Sequence[Any],
    seg_steps: int,
    r_idx: np.ndarray,
    a_idx: np.ndarray | None,
    floor: float,
) -> tuple[list[int], list[int], list[list[float | None]]]:
    z = np.zeros(st.n, dtype=np.float32) if z0 is None else np.array(z0, dtype=np.float32, copy=True)
    winners: list[int] = []
    masks: list[int] = []
    vals_out: list[list[float | None]] = []
    for u in seq:
        uf = st.u_full(u)
        for _ in range(int(seg_steps)):
            z = st.step(z, uf)
        v = z[r_idx].astype(np.float64)
        if a_idx is not None:
            v = (z[r_idx] - z[a_idx]).astype(np.float64)
        mx = float(np.max(v))
        winners.append(int(np.argmax(v)) if mx >= float(floor) else -1)
        mask = 0
        for k, x in enumerate(v.tolist()):
            if x >= float(floor):
                mask |= (1 << k)
        masks.append(mask)
        vals_out.append([_fin(x) for x in v.tolist()])
    return winners, masks, vals_out


def audit_switching_vs_static_control(
    csr_like: Any,
    z0: np.ndarray | None,
    switch_seq_u: Sequence[Any],
    static_seq_u: Sequence[Any],
    readout_coords: Sequence[int],
    segment_steps: int = 16,
    *,
    antagonist_coords: Sequence[int] | None = None,
    min_activation: float = DEFAULT_ACTUATION_FLOOR,
    max_blind_fraction: float = 0.8,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Compare a switching stimulus sequence against a static control of equal length from the same `z0`.

    Each frame is held for `segment_steps`; at each segment end the readout (`z[readout] - z[antagonist]` when
    antagonists are given) yields a winner (`argmax`, or `-1` below `min_activation`) and an active bitmask. On every
    segment whose switching frame differs from the static frame, identical winner AND mask means the decision was
    produced by internal rotation (effort fatigue, rejection cycling) rather than by the stimulus. A blind fraction
    `>= max_blind_fraction` flags `SWITCHING_STIMULUS_BLIND`.
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    sw = list(switch_seq_u)
    sc = list(static_seq_u)
    _need(len(sw) >= 2 and len(sw) == len(sc), "SWITCH-LEN", "switch/static sequences must have equal length >= 2")
    r_idx = _as_coord_array(readout_coords, st.n, "readout_coords")
    _need(r_idx.size <= 62, "SWITCH-READOUT", "readout_coords supports <= 62 channels (bitmask encoding)")
    a_idx = None
    if antagonist_coords is not None:
        a_idx = _as_coord_array(antagonist_coords, st.n, "antagonist_coords")
        _need(a_idx.size == r_idx.size, "SWITCH-ANTAG", "antagonist_coords must match readout_coords length")
    with NonMutationGuard(*_guard_arrays(z0, sw, sc)):
        w_sw, m_sw, v_sw = _run_segments(st, z0, sw, segment_steps, r_idx, a_idx, min_activation)
        w_sc, m_sc, v_sc = _run_segments(st, z0, sc, segment_steps, r_idx, a_idx, min_activation)
        differ = [
            k for k in range(len(sw))
            if not np.array_equal(st.u_full(sw[k]), st.u_full(sc[k]))
        ]
    blind = [k for k in differ if w_sw[k] == w_sc[k] and m_sw[k] == m_sc[k]]
    blind_frac = (len(blind) / len(differ)) if differ else None
    sw_changes = [k for k in range(1, len(sw)) if w_sw[k] != w_sw[k - 1]]
    sc_changes = [k for k in range(1, len(sc)) if w_sc[k] != w_sc[k - 1]]
    stim_driven = [k for k in sw_changes if not (k in sc_changes and w_sc[k] == w_sw[k])]
    defects: list[dict[str, Any]] = []
    if blind_frac is not None and blind_frac >= float(max_blind_fraction):
        defects.append(
            _make_defect(
                DEFECT_SWITCHING_STIMULUS_BLIND,
                "switching_vs_static_control",
                coords=[int(c) for c in r_idx],
                metric=blind_frac,
                threshold=float(max_blind_fraction),
                detail=(
                    f"{len(blind)}/{len(differ)} stimulus-differing segments reproduce the static-control winner and "
                    f"mask exactly (switch-arm winner changes {len(sw_changes)}, static-arm {len(sc_changes)})"
                ),
            )
        )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "switching_vs_static_control",
        "holds": len(defects) == 0,
        "segment_steps": int(segment_steps),
        "n_segments": len(sw),
        "differing_segments": differ,
        "winners_switch": w_sw,
        "winners_static": w_sc,
        "masks_switch": m_sw,
        "masks_static": m_sc,
        "readout_switch": v_sw,
        "readout_static": v_sc,
        "stimulus_blind_segments": blind,
        "stimulus_blind_fraction": _fin(blind_frac),
        "winner_changes_switch": sw_changes,
        "winner_changes_static": sc_changes,
        "stimulus_driven_changes": stim_driven,
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def audit_cross_context_collateral(
    csr_like: Any,
    z0_trained: np.ndarray,
    stress_seq_u: Sequence[Any],
    ctx_a_coords: Sequence[int],
    ctx_b_coords: Sequence[int],
    *,
    steps_per_frame: int = 1,
    collateral_tol: float = 0.05,
    density_coords: Sequence[int] | None = None,
    density_thresh: float = 0.25,
    max_density: float = 0.30,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Replay a chronic stress sequence (e.g. `loss > 0, pay = 0` while context A is on screen) from a trained state
    and measure the off-context drop on context B (`ctx_b_coords`, which must be preserved) next to the intended
    change on context A. Flags `CROSS_CONTEXT_L6_COLLATERAL` when B's end-state drop exceeds `collateral_tol`, or
    when the optional `density_coords` (e.g. the full NO-GO sheet) end above `density_thresh` on more than
    `max_density` of coordinates (a global NO-GO flood). A final exact-`Fraction` one-step spot check on the A/B
    coordinates certifies the `float32` replay at residual zero up to rounding.
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    a_idx = _as_coord_array(ctx_a_coords, st.n, "ctx_a_coords")
    b_idx = _as_coord_array(ctx_b_coords, st.n, "ctx_b_coords")
    d_idx = _as_coord_array(density_coords, st.n, "density_coords") if density_coords is not None else None
    seq = list(stress_seq_u)
    _need(len(seq) >= 1 and int(steps_per_frame) >= 1, "STRESS-SEQ", "Need >= 1 stress frame and steps_per_frame >= 1")
    with NonMutationGuard(*_guard_arrays(z0_trained, seq)):
        z = np.array(z0_trained, dtype=np.float32, copy=True)
        _need(z.shape == (st.n,), "STRESS-Z-SHAPE", f"z0_trained shape {z.shape} != ({st.n},)")
        a0 = z[a_idx].astype(np.float64)
        b0 = z[b_idx].astype(np.float64)
        b_min = b0.copy()
        uf = st.u_full(seq[0])
        for u in seq:
            uf = st.u_full(u)
            for _ in range(int(steps_per_frame)):
                z = st.step(z, uf)
                b_min = np.minimum(b_min, z[b_idx].astype(np.float64))
        a1 = z[a_idx].astype(np.float64)
        b1 = z[b_idx].astype(np.float64)
        u_sens_last = uf[st.sens_idx] if st.n_sens > 0 else None
        spot = audit_hop_denominator_budget(
            st.csr, z, u_sens_last, np.concatenate([a_idx, b_idx]), g=g, g_l=g_l, tau=tau, stepper=st
        )
    drop_b_end = float(np.max(np.maximum(b0 - b1, 0.0)))
    drop_b_traj = float(np.max(np.maximum(b0 - b_min, 0.0)))
    drop_a_end = float(np.max(np.maximum(a0 - a1, 0.0)))
    density = float(np.mean(z[d_idx] >= F32(density_thresh))) if d_idx is not None else None
    defects: list[dict[str, Any]] = []
    if drop_b_end > float(collateral_tol):
        bad = [int(b_idx[k]) for k in np.flatnonzero((b0 - b1) > float(collateral_tol))]
        defects.append(
            _make_defect(
                DEFECT_CROSS_CONTEXT_L6_COLLATERAL,
                "cross_context_collateral",
                stage="ctx_b",
                coords=bad,
                metric=drop_b_end,
                threshold=float(collateral_tol),
                detail=f"context B lost up to {drop_b_end:.6f} under context-A stress ({len(bad)}/{b_idx.size} coords)",
            )
        )
    if density is not None and density > float(max_density):
        defects.append(
            _make_defect(
                DEFECT_CROSS_CONTEXT_L6_COLLATERAL,
                "cross_context_collateral",
                stage="density",
                coords=[int(c) for c in d_idx[:16]],
                metric=density,
                threshold=float(max_density),
                detail=f"global density flood: {density:.4f} of density_coords >= {density_thresh} after stress",
            )
        )
    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "cross_context_collateral",
        "holds": len(defects) == 0,
        "n_stress_frames": len(seq),
        "steps_per_frame": int(steps_per_frame),
        "ctx_a_before_mean": _fin(float(np.mean(a0))),
        "ctx_a_after_mean": _fin(float(np.mean(a1))),
        "ctx_a_max_drop": _fin(drop_a_end),
        "ctx_b_before_mean": _fin(float(np.mean(b0))),
        "ctx_b_after_mean": _fin(float(np.mean(b1))),
        "ctx_b_max_drop_end": _fin(drop_b_end),
        "ctx_b_max_drop_trajectory": _fin(drop_b_traj),
        "density_fraction": _fin(density),
        "exact_spot_check_max_abs_err": spot["max_f32_vs_exact_abs_err"],
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def _ceil_dyadic_pm(q: Fraction, bits: int = 40) -> Fraction:
    if q <= 0:
        return Fraction(0)
    return Fraction(((q.numerator << bits) + q.denominator - 1) // q.denominator, 1 << bits)


def _latch_step_exact(m_self: int, d_shunt: Fraction, z: Fraction, g: Fraction, g_l: Fraction, tau: Fraction) -> Fraction:
    """One exact-`Fraction` step of `z -> noise_deadzone(g*m z^2 / (g_L + g*(m z^2 + D)))` rounded UP to `2^-40`."""
    s = Fraction(m_self) * z * z
    y = (g * s) / (g_l + g * (s + d_shunt))
    return _ceil_dyadic_pm(noise_deadzone_exact(tau, y))


def audit_latch_erasability(
    csr_like: Any,
    latch_coords: Sequence[int],
    *,
    silenced_coords: Sequence[int] | None = None,
    max_drive: float | Mapping[int, float] = 1.0,
    z_hold: float | None = None,
    erase_steps: int = 4,
    erase_tol: float = 0.05,
    require_pulse_erasure: bool = True,
    erase_u: Any = None,
    z0: np.ndarray | None = None,
    g: Fraction = G_EXACT,
    g_l: Fraction = GL_EXACT,
    tau: Fraction = TAU_EXACT,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Audit verified latch erasability (`ORPHANED_ERASURE_GATE`).

    For every `latch_coords` row with a bistable quadratic self-hold `(+1, m_self, (i, i))` (`m_self >= 64/11`, so a
    separatrix `z_sep` exists), the erasure budget is the sum of its pure-shunt terms `(0, m, facs)`:
      - terms with any factor in `silenced_coords` are **orphaned** (factor value `0`: a gate that a k-WTA / eviction
        keeps at exact `0` can never erase anything);
      - every other factor takes its `max_drive` (a float for all coords, or a `{coord: value}` map with `1.0` default),
        so `D_max = sum m * prod(max_drive[f])` is the largest denominator load the live erasure can ever apply.
    Exact `Fraction` verdicts (external positive drive onto the latch is taken as `0` during erasure, and shunt terms
    that contain the latch itself are ignored):
      - **Sustained erasure:** the map under constant `D_max` has a positive fixed point iff
        `m_self^2 - 4 m_self (g_L/g + D_max) >= 0`; otherwise it collapses to `0`. Starting from `z_hold` (default: the
        upper fixed point of the unshunted latch) the latch must satisfy `z <= erase_tol` after `erase_steps` steps.
      - **Single-substep pulse erasure (`require_pulse_erasure`):** after ONE step under `D_max` the latch must already be
        below the unstable separatrix (`z < 1/2` and `f_0(z) < z` under the unshunted map), so it keeps falling to `0`
        after the drive disappears instead of snapping back up to the hold fixed point.
      - **Orphan attribution:** a latch that is erasable when the silenced gates are counted at `max_drive` but not
        when they are discounted is reported with `orphaned = True` (the erasure exists on paper only).
    Optional dynamic cross-check (`erase_u` sensory vector, `z0` state with the latch held): rolls `erase_steps` `f32`
    steps and reports `|z_f32 - z_exact|` on each latch.
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    csr = st.csr
    l_idx = _as_coord_array(latch_coords, st.n, "latch_coords")
    sil = {int(c) for c in (silenced_coords or ())}
    _need(int(erase_steps) >= 1, "ERASURE-STEPS", "erase_steps must be >= 1")
    a_ratio = g_l / g

    def _drive_all(c: int) -> Fraction:
        if isinstance(max_drive, Mapping):
            return Fraction(float(max_drive.get(int(c), 1.0)))
        return Fraction(float(max_drive))

    def _drive(c: int) -> Fraction:
        return Fraction(0) if c in sil else _drive_all(c)

    per_latch: list[dict[str, Any]] = []
    flagged: list[int] = []
    for ci in (int(x) for x in l_idx):
        m_self = 0
        shunts: list[tuple[int, tuple[int, ...]]] = []
        for sg, mu, facs in _row_terms(csr, ci):
            if sg == 1 and len(facs) == 2 and facs[0] == ci and facs[1] == ci:
                m_self += int(mu)
            elif sg == 0 and ci not in facs:
                shunts.append((int(mu), tuple(int(f) for f in facs)))
        disc0 = Fraction(m_self * m_self) - 4 * Fraction(m_self) * a_ratio
        if m_self <= 0 or disc0 < 0:
            per_latch.append({"coord": ci, "m_self": m_self, "bistable": False, "flagged": False})
            continue
        d_max = Fraction(0)
        d_all = Fraction(0)
        n_orphan = 0
        for mu, facs in shunts:
            p_eff = Fraction(1)
            p_all = Fraction(1)
            for f in facs:
                p_eff *= _drive(f)
                p_all *= _drive_all(f)
            d_max += mu * p_eff
            d_all += mu * p_all
            if any(f in sil for f in facs):
                n_orphan += 1
        sqrt_disc0 = math.sqrt(float(disc0))
        z_sep0 = (m_self - sqrt_disc0) / (2.0 * m_self)
        z_hold0 = (m_self + sqrt_disc0) / (2.0 * m_self)
        z_h = Fraction(float(z_hold if z_hold is not None else z_hold0))
        disc_d = Fraction(m_self * m_self) - 4 * Fraction(m_self) * (a_ratio + d_max)
        disc_all = Fraction(m_self * m_self) - 4 * Fraction(m_self) * (a_ratio + d_all)
        zt = _ceil_dyadic_pm(z_h)
        z_traj: list[Fraction] = []
        for _ in range(int(erase_steps)):
            zt = _latch_step_exact(m_self, d_max, zt, g, g_l, tau)
            z_traj.append(zt)
        z1 = z_traj[0]
        z_end = z_traj[-1]
        f0_z1 = _latch_step_exact(m_self, Fraction(0), z1, g, g_l, tau)
        pulse_erased = bool(z1 < Fraction(1, 2) and f0_z1 < z1)
        sustained_erased = bool(float(z_end) <= float(erase_tol))
        min_fp = 0.0 if disc_d < 0 else (m_self + math.sqrt(float(disc_d))) / (2.0 * m_self)
        orphaned = bool(n_orphan > 0 and disc_all < 0 and disc_d >= 0)
        bad = bool((not sustained_erased) or (require_pulse_erasure and not pulse_erased))
        if bad:
            flagged.append(ci)
        per_latch.append({
            "coord": ci,
            "m_self": m_self,
            "bistable": True,
            "z_sep_unshunted": _fin(z_sep0),
            "z_hold_unshunted": _fin(z_hold0),
            "n_shunt_terms": len(shunts),
            "n_orphaned_terms": n_orphan,
            "D_max": _fin(float(d_max)),
            "D_all_if_ungated": _fin(float(d_all)),
            "asymptotic_fixed_point_exists": bool(disc_d >= 0),
            "min_fixed_point_under_max_erasure": _fin(min_fp),
            "z_after_1_step": _fin(float(z1)),
            "z_after_erase_steps": _fin(float(z_end)),
            "pulse_erased": pulse_erased,
            "sustained_erased": sustained_erased,
            "orphaned": orphaned,
            "snaps_back_to_hold": bool(min_fp >= z_sep0),
            "flagged": bad,
            "z_traj": [_fin(float(x)) for x in z_traj],
        })

    dyn_err: float | None = None
    z_dyn_end: list[float] | None = None
    if erase_u is not None and z0 is not None:
        with NonMutationGuard(*_guard_arrays(erase_u, z0)):
            zz = np.array(z0, dtype=np.float32, copy=True)
            _need(zz.shape == (st.n,), "ERASURE-Z-SHAPE", f"z0 shape {zz.shape} != ({st.n},)")
            uf = st.u_full(erase_u)
            for _ in range(int(erase_steps)):
                zz = st.step(zz, uf)
        z_dyn_end = [float(zz[int(c)]) for c in l_idx]
        errs = [abs(zd - float(e["z_after_erase_steps"])) for zd, e in zip(z_dyn_end, per_latch) if e.get("bistable")]
        dyn_err = max(errs) if errs else 0.0

    defects: list[dict[str, Any]] = []
    if flagged:
        worst = max((e for e in per_latch if e.get("flagged")), key=lambda e: float(e["z_after_erase_steps"]))
        detail = (
            f"verified {len(flagged)} latch(es) not erasable under maximal reachable erasure drive; worst coord "
            f"{worst['coord']}: D_max={worst['D_max']} (D_all_if_ungated={worst['D_all_if_ungated']}, "
            f"orphaned_terms={worst['n_orphaned_terms']}), z after 1 step={worst['z_after_1_step']}, after "
            f"{erase_steps} steps={worst['z_after_erase_steps']} (z_sep={worst['z_sep_unshunted']}), "
            f"pulse_erased={worst['pulse_erased']}, orphaned={worst['orphaned']}"
        )
        defects.append(
            _make_defect(
                DEFECT_ORPHANED_ERASURE_GATE,
                "latch_erasability",
                stage="erasure",
                coords=flagged[:16],
                metric=float(worst["z_after_erase_steps"]),
                threshold=float(erase_tol),
                detail=detail,
            )
        )

    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "latch_erasability",
        "holds": len(defects) == 0,
        "n_latches": int(l_idx.size),
        "n_bistable": int(sum(1 for e in per_latch if e.get("bistable"))),
        "flagged_coords": flagged,
        "erase_steps": int(erase_steps),
        "per_latch": per_latch,
        "dynamic_f32_end": None if z_dyn_end is None else [_fin(v) for v in z_dyn_end],
        "dynamic_vs_exact_max_abs_err": _fin(dyn_err),
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def audit_micro_feature_acuity(
    csr_like: Any,
    z0: np.ndarray | None,
    reference_u: Any,
    variant_us: Sequence[Any],
    layer_coords: Any,
    steps: int = 8,
    min_l2_sep: float = 0.05,
    *,
    variant_labels: Sequence[str] | None = None,
    min_early_l2_sep: float | None = None,
    min_retention_ratio: float = 0.05,
    stepper: FastReconStepperF32 | None = None,
) -> dict[str, Any]:
    """Detect whether fine localized stimulus differences (`variant_us` relative to `reference_u` and to each
    other — e.g. 6x7 cursors, doorways, small prompts) survive at early sensory layers yet collapse downstream.

    Each frame (`[reference_u, *variant_us]`) is replayed from a fresh copy of `z0` for `steps` steps. For every
    ordered layer `nm` in `layer_coords` (upstream -> downstream), computes exact `L2` and `Linf` separation from
    `reference_u` for each variant plus minimum pairwise `L2` separation across all variants (and across
    `[reference_u, *variant_us]`).

    Flags `FOVEAL_MICRO_CONTRAST_BLINDNESS` on any layer whose `min_l2_sep` falls below `min_l2_sep` while the
    input frames are distinct (and, when multiple ordered layers are given and an upstream layer carries strong
    separation `>= early_floor`, identifies `first_blind_layer` and the exact collapse ratio `early_l2 / layer_l2`).
    """
    t0 = time.perf_counter()
    st = _resolve_stepper(csr_like, stepper)
    variants = list(variant_us)
    _need(len(variants) >= 1, "ACUITY-VARIANTS", "Need >= 1 variant frame")
    _need(int(steps) >= 1, "ACUITY-STEPS", "steps must be >= 1")
    layers = _normalize_layers(layer_coords, st.n, "layer")
    labels = [str(s) for s in variant_labels] if variant_labels is not None else [f"var_{k}" for k in range(len(variants))]
    _need(len(labels) == len(variants), "ACUITY-LABELS", "variant_labels length must match variant_us")

    all_frames = [reference_u] + variants
    with NonMutationGuard(*_guard_arrays(z0, all_frames)):
        u_ref = st.u_full(reference_u).astype(np.float64)
        u_vars = [st.u_full(v).astype(np.float64) for v in variants]
        states = [st.rollout(z0, f, int(steps)) for f in all_frames]

    in_ref_l2 = [float(np.linalg.norm(uv - u_ref)) for uv in u_vars]
    in_all = [u_ref] + u_vars
    in_pair_l2 = [
        float(np.linalg.norm(in_all[a] - in_all[b]))
        for a in range(len(in_all))
        for b in range(a + 1, len(in_all))
    ]
    in_min_l2 = float(min(in_pair_l2)) if in_pair_l2 else 0.0
    inputs_distinct = in_min_l2 > 0.0

    early_floor = float(min_l2_sep) if min_early_l2_sep is None else float(min_early_l2_sep)
    best_upstream_l2: float = 0.0
    best_upstream_layer: str | None = None
    first_blind_layer: str | None = None
    per_layer: dict[str, Any] = {}
    defects: list[dict[str, Any]] = []

    for nm, idx in layers.items():
        z_ref = states[0][idx].astype(np.float64)
        z_vars = [s[idx].astype(np.float64) for s in states[1:]]
        z_all = [z_ref] + z_vars
        ref_l2 = [float(np.linalg.norm(zv - z_ref)) for zv in z_vars]
        ref_linf = [float(np.max(np.abs(zv - z_ref))) for zv in z_vars]
        pair_l2: list[float] = []
        worst_pair: tuple[str, str] | None = None
        worst_pair_val = float("inf")
        all_lbls = ["reference"] + labels
        for a in range(len(z_all)):
            for b in range(a + 1, len(z_all)):
                d_ab = float(np.linalg.norm(z_all[a] - z_all[b]))
                pair_l2.append(d_ab)
                if d_ab < worst_pair_val:
                    worst_pair_val = d_ab
                    worst_pair = (all_lbls[a], all_lbls[b])
        min_pair_val = float(min(pair_l2)) if pair_l2 else 0.0
        min_ref_val = float(min(ref_l2)) if ref_l2 else 0.0
        max_linf_val = float(max(ref_linf)) if ref_linf else 0.0
        retention = (min_pair_val / best_upstream_l2) if best_upstream_l2 > 0.0 else None
        collapse_factor = (
            best_upstream_l2 / min_pair_val
            if (best_upstream_l2 > 0.0 and min_pair_val > 0.0)
            else (None if best_upstream_l2 == 0.0 else float("inf"))
        )
        upstream_had_signal = best_upstream_layer is not None and best_upstream_l2 >= early_floor
        blind_by_floor = inputs_distinct and (min_pair_val < float(min_l2_sep))
        blind_by_collapse = (
            inputs_distinct
            and upstream_had_signal
            and retention is not None
            and retention < float(min_retention_ratio)
        )
        is_blind = bool(blind_by_floor or blind_by_collapse)
        per_layer[nm] = {
            "n_coords": int(idx.size),
            "l2_from_reference": {lbl: _fin(val) for lbl, val in zip(labels, ref_l2)},
            "linf_from_reference": {lbl: _fin(val) for lbl, val in zip(labels, ref_linf)},
            "min_l2_from_reference": _fin(min_ref_val),
            "min_pairwise_l2": _fin(min_pair_val),
            "max_linf_from_reference": _fin(max_linf_val),
            "worst_pair": list(worst_pair) if worst_pair is not None else None,
            "retention_vs_best_upstream": _fin(retention),
            "collapse_vs_best_upstream": _fin(collapse_factor) if (collapse_factor is not None and math.isfinite(collapse_factor)) else None,
            "blind": is_blind,
        }
        if is_blind:
            if first_blind_layer is None:
                first_blind_layer = nm
            detail_parts = [f"min_pairwise_l2 {min_pair_val:.6f} < {min_l2_sep}"]
            if worst_pair is not None:
                detail_parts.append(f"closest pair ({worst_pair[0]}, {worst_pair[1]})")
            if upstream_had_signal and best_upstream_layer is not None:
                detail_parts.append(
                    f"upstream '{best_upstream_layer}' had min_l2 {best_upstream_l2:.4f} (retention {retention:.4f})"
                )
            defects.append(
                _make_defect(
                    DEFECT_FOVEAL_MICRO_CONTRAST_BLINDNESS,
                    "micro_feature_acuity",
                    stage=nm,
                    coords=[int(c) for c in idx[:16]],
                    metric=min_pair_val,
                    threshold=float(min_l2_sep),
                    detail=f"'{nm}' loses micro-feature acuity: " + "; ".join(detail_parts),
                )
            )
        if min_pair_val > best_upstream_l2:
            best_upstream_l2 = min_pair_val
            best_upstream_layer = nm

    return {
        "schema": PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        "audit": "micro_feature_acuity",
        "holds": len(defects) == 0,
        "steps": int(steps),
        "min_l2_sep_threshold": float(min_l2_sep),
        "n_variants": len(variants),
        "variant_labels": labels,
        "inputs_distinct": inputs_distinct,
        "input_l2_from_reference": {lbl: _fin(val) for lbl, val in zip(labels, in_ref_l2)},
        "input_min_pairwise_l2": _fin(in_min_l2),
        "layer_order": list(layers.keys()),
        "layers": per_layer,
        "first_blind_layer": first_blind_layer,
        "best_upstream_layer": best_upstream_layer,
        "best_upstream_min_l2": _fin(best_upstream_l2),
        "defects": defects,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


@dataclass(frozen=True)
class PathwayDefect:
    code: str
    severity: str
    audit: str
    stage: str | None
    coords: tuple[int, ...]
    n_coords_flagged: int
    metric: float | None
    threshold: float | None
    detail: str

    @classmethod
    def from_dict(cls, d: Mapping[str, Any]) -> "PathwayDefect":
        return cls(
            code=str(d["code"]),
            severity=str(d["severity"]),
            audit=str(d["audit"]),
            stage=None if d.get("stage") is None else str(d["stage"]),
            coords=tuple(int(c) for c in d.get("coords", ())),
            n_coords_flagged=int(d.get("n_coords_flagged", len(d.get("coords", ())))),
            metric=d.get("metric"),
            threshold=d.get("threshold"),
            detail=str(d.get("detail", "")),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "code": self.code,
            "severity": self.severity,
            "audit": self.audit,
            "stage": self.stage,
            "coords": list(self.coords),
            "n_coords_flagged": self.n_coords_flagged,
            "metric": self.metric,
            "threshold": self.threshold,
            "detail": self.detail,
        }


@dataclass
class PathwayDiagnosisSpec:
    """Declarative inputs for `diagnose_csr_pathway`; every generic audit runs only when its inputs are supplied."""

    layer_coords: Any = None
    dark_u: Any = None
    dark_z_start: Any = None
    dark_steps: int = 8
    dark_tol: float = 1e-5
    dark_kick_level: float | None = 0.75
    dark_kick_steps: int = 32
    z0: Any = None
    stimulus_frames_u: Sequence[Any] | None = None
    stimulus_labels: Sequence[str] | None = None
    aliasing_steps: int = 8
    active_thresh: float = 0.25
    max_mean_cos: float = 0.985
    min_eff_rank: float = 1.5
    budget_z: Any = None
    budget_u: Any = None
    budget_target_coords: Sequence[int] | None = None
    tonic_coords: Sequence[int] = ()
    nogo_coords: Sequence[int] = ()
    decision_coords: Sequence[int] | None = None
    wake_coord: Any = None
    wake_val: Any = Fraction(17, 20)
    action_drive_coords: Any = None
    cue_frames_u: Sequence[Any] | None = None
    cue_labels: Sequence[str] | None = None
    newborn_steps: int = 8
    newborn_tol: float = 1e-6
    switch_seq_u: Sequence[Any] | None = None
    static_seq_u: Sequence[Any] | None = None
    readout_coords: Sequence[int] | None = None
    antagonist_coords: Sequence[int] | None = None
    segment_steps: int = 16
    z0_trained: Any = None
    stress_seq_u: Sequence[Any] | None = None
    ctx_a_coords: Sequence[int] | None = None
    ctx_b_coords: Sequence[int] | None = None
    stress_steps_per_frame: int = 1
    collateral_tol: float = 0.05
    density_coords: Sequence[int] | None = None
    micro_reference_u: Any = None
    micro_variant_us: Sequence[Any] | None = None
    micro_variant_labels: Sequence[str] | None = None
    micro_steps: int = 8
    micro_min_l2_sep: float = 0.05
    r105_latch_coords: Sequence[int] | None = None
    r105_silenced_coords: Sequence[int] | None = None
    r105_max_drive: Any = 1.0
    r105_erase_steps: int = 4
    extra: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "PathwayDiagnosisSpec":
        names = {f.name for f in fields(cls)}
        unknown = sorted(str(k) for k in m if k not in names)
        _need(not unknown, "SPEC-KEYS", f"Unknown PathwayDiagnosisSpec keys: {unknown}")
        return cls(**dict(m))


@dataclass(frozen=True)
class PathwayDiagnosisReport:
    """Unified Bottleneck & Failure Ledger emitted by `diagnose_csr_pathway`."""

    schema: str
    graph_name: str
    n_coords: int
    n_edges: int
    n_sens: int
    n_mot: int
    passed: bool
    defect_codes: tuple[str, ...]
    defects: tuple[PathwayDefect, ...]
    audits: dict[str, Any]
    audits_run: tuple[str, ...]
    audits_skipped: dict[str, str]
    elapsed_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "graph_name": self.graph_name,
            "n_coords": self.n_coords,
            "n_edges": self.n_edges,
            "n_sens": self.n_sens,
            "n_mot": self.n_mot,
            "passed": self.passed,
            "defect_codes": list(self.defect_codes),
            "defects": [d.to_dict() for d in self.defects],
            "audits": _jsonable(self.audits),
            "audits_run": list(self.audits_run),
            "audits_skipped": dict(self.audits_skipped),
            "elapsed_ms": self.elapsed_ms,
        }

    def to_json(self, indent: int | None = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, allow_nan=False, sort_keys=False)


def diagnose_csr_pathway(csr_like: Any, spec: PathwayDiagnosisSpec | Mapping[str, Any]) -> PathwayDiagnosisReport:
    """Run every generic pathway audit whose inputs `spec` supplies on one shared `FastReconStepperF32`."""
    t0 = time.perf_counter()
    sp = spec if isinstance(spec, PathwayDiagnosisSpec) else PathwayDiagnosisSpec.from_mapping(spec)
    csr = coerce_circuit(csr_like)
    st = FastReconStepperF32(csr)
    audits: dict[str, Any] = {}
    skipped: dict[str, str] = {}

    if sp.layer_coords is not None:
        audits["dark_rest_silence"] = audit_dark_rest_silence(
            csr, sp.layer_coords, sp.dark_steps, sp.dark_tol,
            u_dark=sp.dark_u, z_start=sp.dark_z_start, kick_level=sp.dark_kick_level,
            kick_steps=sp.dark_kick_steps, stepper=st,
        )
    else:
        skipped["dark_rest_silence"] = "layer_coords not supplied"

    if sp.layer_coords is not None and sp.stimulus_frames_u is not None and len(sp.stimulus_frames_u) >= 2:
        audits["layer_context_aliasing"] = audit_layer_context_aliasing(
            csr, sp.z0, sp.stimulus_frames_u, sp.layer_coords, sp.aliasing_steps, sp.active_thresh,
            stimulus_labels=sp.stimulus_labels, max_mean_cos=sp.max_mean_cos, min_eff_rank=sp.min_eff_rank, stepper=st,
        )
    else:
        skipped["layer_context_aliasing"] = "layer_coords and >= 2 stimulus_frames_u required"

    if sp.budget_target_coords is not None and sp.budget_z is not None:
        audits["hop_denominator_budget"] = audit_hop_denominator_budget(
            csr, sp.budget_z, sp.budget_u, sp.budget_target_coords,
            tonic_coords=sp.tonic_coords, nogo_coords=sp.nogo_coords, stepper=st,
        )
    else:
        skipped["hop_denominator_budget"] = "budget_z and budget_target_coords required"

    if sp.decision_coords is not None:
        audits["decision_hidden_self_latch"] = audit_decision_hidden_self_latch(
            csr, sp.decision_coords, sp.wake_coord, sp.wake_val
        )
    else:
        skipped["decision_hidden_self_latch"] = "decision_coords not supplied"

    if sp.action_drive_coords is not None and sp.cue_frames_u is not None and len(sp.cue_frames_u) >= 1:
        audits["newborn_action_symmetry"] = audit_newborn_action_symmetry(
            csr, sp.action_drive_coords, sp.cue_frames_u, sp.newborn_steps, sp.newborn_tol,
            cue_labels=sp.cue_labels, stepper=st,
        )
    else:
        skipped["newborn_action_symmetry"] = "action_drive_coords and cue_frames_u required"

    if sp.switch_seq_u is not None and sp.static_seq_u is not None and sp.readout_coords is not None:
        audits["switching_vs_static_control"] = audit_switching_vs_static_control(
            csr, sp.z0, sp.switch_seq_u, sp.static_seq_u, sp.readout_coords, sp.segment_steps,
            antagonist_coords=sp.antagonist_coords, stepper=st,
        )
    else:
        skipped["switching_vs_static_control"] = "switch_seq_u, static_seq_u and readout_coords required"

    if (
        sp.z0_trained is not None and sp.stress_seq_u is not None
        and sp.ctx_a_coords is not None and sp.ctx_b_coords is not None
    ):
        audits["cross_context_collateral"] = audit_cross_context_collateral(
            csr, sp.z0_trained, sp.stress_seq_u, sp.ctx_a_coords, sp.ctx_b_coords,
            steps_per_frame=sp.stress_steps_per_frame, collateral_tol=sp.collateral_tol,
            density_coords=sp.density_coords, stepper=st,
        )
    else:
        skipped["cross_context_collateral"] = "z0_trained, stress_seq_u, ctx_a_coords and ctx_b_coords required"

    if sp.layer_coords is not None and sp.micro_reference_u is not None and sp.micro_variant_us is not None:
        audits["micro_feature_acuity"] = audit_micro_feature_acuity(
            csr, sp.z0, sp.micro_reference_u, sp.micro_variant_us, sp.layer_coords, sp.micro_steps,
            sp.micro_min_l2_sep, variant_labels=sp.micro_variant_labels, stepper=st,
        )
    else:
        skipped["micro_feature_acuity"] = "layer_coords, micro_reference_u and micro_variant_us required"

    if sp.r105_latch_coords is not None:
        audits["latch_erasability"] = audit_latch_erasability(
            csr,
            sp.r105_latch_coords,
            silenced_coords=sp.r105_silenced_coords,
            max_drive=sp.r105_max_drive,
            erase_steps=sp.r105_erase_steps,
            stepper=st,
        )
    else:
        skipped["latch_erasability"] = "r105_latch_coords required"

    all_defects = [PathwayDefect.from_dict(d) for rep in audits.values() for d in rep.get("defects", [])]
    all_defects.sort(key=lambda d: (_SEVERITY_RANK.get(d.severity, 9), d.code, d.stage or ""))
    codes: list[str] = []
    for d in all_defects:
        if d.code not in codes:
            codes.append(d.code)
    return PathwayDiagnosisReport(
        schema=PATHWAY_MICROSCOPE_SCHEMA_VERSION,
        graph_name=str(csr.name),
        n_coords=int(csr.n_coords),
        n_edges=int(csr.edges.shape[0]),
        n_sens=int(csr.sens_idx.size),
        n_mot=int(csr.mot_idx.size),
        passed=len(all_defects) == 0,
        defect_codes=tuple(codes),
        defects=tuple(all_defects),
        audits=audits,
        audits_run=tuple(audits.keys()),
        audits_skipped=skipped,
        elapsed_ms=round((time.perf_counter() - t0) * 1000.0, 3),
    )
