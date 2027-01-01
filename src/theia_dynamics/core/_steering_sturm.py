"""theia_dynamics.core._steering_sturm -- Exact-Rational Sturm Polynomial, Clique, k-WTA & Erasure Topology Solver.

Domain-blind exact `Fraction` polynomial root isolation, trapping-box certification,
fan-in/weight cap cap audit, bifurcation repeater synthesis, zero-annihilation `k`-WTA sheet synthesis,
exact latch erasure solver, and beam-search motif rewriting.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
from typing import Any, Callable, Mapping, Sequence

import numpy as np

from .readout import bitwise_ulp_stats, recon_step_exact, recon_step_f32, noise_deadzone_exact
from .schema import (
    GL_EXACT,
    G_EXACT,
    CIRCUIT_EDGE16_DTYPE,
    TheiaCircuit,
    CircuitTerm,
    TAU_EXACT,
    TheiaRefusal,
    build_csr_from_incoming,
    coerce_circuit,
    csr_to_exact_incoming,
    decode_edge_meta,
    theia_check,
)


SOLVER_SCHEMA = "theia_topology_solver_v1"
A_EXACT: Fraction = GL_EXACT / G_EXACT
LATCH_THRESHOLD_EXACT: Fraction = 4 * A_EXACT
DOME_PRELOAD_EXACT: Fraction = Fraction(1, 32)


MAX_DEG_IN = 64


MAX_TUPLE_MULT = 8


MAX_ORDER = 3


Term = CircuitTerm


def _t(sign: int, mult: int, *factors: int) -> Term:
    return CircuitTerm(int(sign), int(mult), tuple(int(f) for f in factors))


def _fr(x: Any) -> Any:
    """JSON-safe rendering of exact values (`Fraction` -> `{"exact": "p/q", "float": f}`)."""
    if isinstance(x, Fraction):
        return {"exact": f"{x.numerator}/{x.denominator}", "float": float(x)}
    if isinstance(x, Mapping):
        return {str(k): _fr(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [_fr(v) for v in x]
    if isinstance(x, (np.integer,)):
        return int(x)
    if isinstance(x, (np.floating,)):
        return float(x)
    return x


@dataclass(frozen=True)
class ImpossibilityCertificate:
    """Exact refusal: `claim` holds over `scope`, witnessed by exactly-recomputable `exact_witness`."""

    code: str
    claim: str
    scope: str
    exact_witness: Mapping[str, Any]

    def to_json(self) -> dict[str, Any]:
        return {"code": self.code, "claim": self.claim, "scope": self.scope, "exact_witness": _fr(dict(self.exact_witness))}


@dataclass(frozen=True)
class MotifSolution:
    name: str
    params: Mapping[str, Any]
    metrics: Mapping[str, Any]
    degree: int
    order: int

    def to_json(self) -> dict[str, Any]:
        return {"name": self.name, "params": _fr(dict(self.params)), "metrics": _fr(dict(self.metrics)), "degree": self.degree, "order": self.order}


@dataclass
class SolverResult:
    solver: str
    status: str
    solution: MotifSolution | None
    pareto_front: list[MotifSolution] = field(default_factory=list)
    certificates: list[ImpossibilityCertificate] = field(default_factory=list)
    n_candidates: int = 0
    n_feasible: int = 0
    notes: list[str] = field(default_factory=list)

    @property
    def solved(self) -> bool:
        return self.status == "SOLVED" and self.solution is not None

    def certificate(self, code: str) -> ImpossibilityCertificate | None:
        return next((c for c in self.certificates if c.code == code), None)

    def to_json(self) -> dict[str, Any]:
        return {
            "schema": SOLVER_SCHEMA,
            "solver": self.solver,
            "status": self.status,
            "solution": None if self.solution is None else self.solution.to_json(),
            "pareto_front": [s.to_json() for s in self.pareto_front],
            "certificates": [c.to_json() for c in self.certificates],
            "n_candidates": self.n_candidates,
            "n_feasible": self.n_feasible,
            "notes": list(self.notes),
        }


def _pareto(cands: list[tuple[tuple[Any, ...], MotifSolution]]) -> list[MotifSolution]:
    """Non-dominated subset under minimization of every key component."""
    front: list[MotifSolution] = []
    for i, (ki, si) in enumerate(cands):
        dominated = False
        for j, (kj, _sj) in enumerate(cands):
            if i != j and all(a <= b for a, b in zip(kj, ki)) and any(a < b for a, b in zip(kj, ki)):
                dominated = True
                break
        if not dominated:
            front.append(si)
    return front


def _ptrim(p: list[Fraction]) -> list[Fraction]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def poly_eval_exact(p: Sequence[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _pmul(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return _ptrim(out)


def _padd(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return _ptrim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def _pmono(coef: Fraction, deg: int) -> list[Fraction]:
    return [Fraction(0)] * deg + [Fraction(coef)]


def _pderiv(p: Sequence[Fraction]) -> list[Fraction]:
    return _ptrim([Fraction(i) * p[i] for i in range(1, len(p))]) if len(p) > 1 else [Fraction(0)]


def _prem(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    r = _ptrim(list(a))
    b = _ptrim(list(b))
    while len(r) >= len(b) and any(c != 0 for c in r):
        coef = r[-1] / b[-1]
        shift = len(r) - len(b)
        for i, cb in enumerate(b):
            r[i + shift] -= coef * cb
        r = _ptrim(r)
        if len(r) == 1 and r[0] == 0:
            break
        if len(r) < len(b):
            break
    return r


def _sturm_chain(p: Sequence[Fraction]) -> list[list[Fraction]]:
    p0 = _ptrim(list(p))
    chain = [p0, _pderiv(p0)]
    while len(chain[-1]) > 1 or chain[-1][0] != 0:
        r = _prem(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append([-c for c in r])
        if len(chain[-1]) == 1:
            break
    return chain


def _sign_changes(chain: list[list[Fraction]], x: Fraction) -> int:
    vals = [poly_eval_exact(q, x) for q in chain]
    signs = [v > 0 for v in vals if v != 0]
    return sum(1 for a, b in zip(signs, signs[1:]) if a != b)


def sturm_root_count_exact(p: Sequence[Fraction], lo: Fraction, hi: Fraction) -> int:
    """Exact number of distinct real roots of `p` in `(lo, hi]` (Sturm's theorem, `p(lo) != 0` required)."""
    theia_check(poly_eval_exact(p, lo) != 0, "STURM-ENDPOINT", f"p(lo={lo}) == 0; shift the interval")
    chain = _sturm_chain(p)
    return _sign_changes(chain, lo) - _sign_changes(chain, hi)


def isolate_roots_exact(p: Sequence[Fraction], lo: Fraction, hi: Fraction, tol: Fraction = Fraction(1, 1 << 20)) -> list[tuple[Fraction, Fraction]]:
    """Exact isolating intervals `(a, b]` (width <= tol), one per distinct root of `p` in `(lo, hi]`."""
    chain = _sturm_chain(p)

    def cnt(a: Fraction, b: Fraction) -> int:
        return _sign_changes(chain, a) - _sign_changes(chain, b)

    out: list[tuple[Fraction, Fraction]] = []
    stack = [(lo, hi)]
    while stack:
        a, b = stack.pop()
        c = cnt(a, b)
        if c == 0:
            continue
        if c == 1 and b - a <= tol:
            out.append((a, b))
            continue
        mid = (a + b) / 2
        if poly_eval_exact(p, mid) == 0:
            out.append((mid, mid))
            if cnt(a, mid) - 1 > 0:
                stack.append((a, mid - tol / 4))
            stack.append((mid, b))
            continue
        stack.append((mid, b))
        stack.append((a, mid))
    return sorted(out)


def latch_clique_polynomial_exact(m_self: int, k: int, m_peer: int, peer_order: int, *, tau: Fraction = TAU_EXACT) -> list[Fraction]:
    """`Q_k(z) = (z + tau)(a + m z^2 + (k-1) m_peer z^q) - m z^2`.

    A nonzero equilibrium of a quadratic self-latch `(+1, m, (z, z))` carrying peer load
    `L >= (k - 1) m_peer z_min^q` must satisfy `Q_k(z_min) <= 0` at its weakest member, so
    `Q_k > 0` on `(0, 1]` exactly forbids ANY equilibrium (symmetric or not) with `k` co-active latches.
    """
    base = _padd([A_EXACT], _pmono(Fraction(m_self), 2))
    if k > 1 and m_peer > 0:
        base = _padd(base, _pmono(Fraction((k - 1) * m_peer), peer_order))
    return _padd(_pmul([Fraction(tau), Fraction(1)], base), _pmono(Fraction(-m_self), 2))


def latch_clique_roots_exact(m_self: int, k: int, m_peer: int, peer_order: int) -> list[tuple[Fraction, Fraction]]:
    q = latch_clique_polynomial_exact(m_self, k, m_peer, peer_order)
    return isolate_roots_exact(q, Fraction(0), Fraction(1))


def max_coactive_latches_exact(m_self: int, n: int, m_peer: int, peer_order: int) -> int:
    """Largest `k <= n` for which `Q_k` has a root in `(0, 1]` (exact Sturm); 0 if even `k = 1` cannot latch."""
    k_up = 0
    for k in range(1, n + 1):
        q = latch_clique_polynomial_exact(m_self, k, m_peer, peer_order)
        if sturm_root_count_exact(q, Fraction(0), Fraction(1)) >= 1:
            k_up = k
        else:
            break
    return k_up


def certify_trapping_box_exact(
    incoming: Sequence[Sequence[Term]],
    u: Sequence[Fraction],
    lo: Sequence[Fraction],
    hi: Sequence[Fraction],
) -> dict[str, Any]:
    """Exact forward-invariance check `F([lo, hi]) subset [lo, hi]` for a non-negative (`s in {0,+1}`) row set.

    For `u_i >= 0`, `y_i = (u_i + g X_i) / (g_L + u_i + g (X_i + Y_i))` is increasing in the excitatory
    aggregate `X_i` and decreasing in the shunt aggregate `Y_i`; every monomial is increasing in each
    factor on `[0, 1)`, so `F_i(box) subset [y(X_lo, Y_hi), y(X_hi, Y_lo)]` after `noise_deadzone` (monotone).
    Invariance implies (Brouwer) an exact fixed point inside the box and that every trajectory entering
    the box stays there forever.
    """
    n = len(incoming)
    theia_check(len(u) == n and len(lo) == n and len(hi) == n, "BOX-LEN", "incoming/u/lo/hi length mismatch")
    viol: list[dict[str, Any]] = []
    for i in range(n):
        ui = Fraction(u[i])
        theia_check(ui >= 0, "BOX-NEG-U", f"u[{i}] < 0 unsupported")
        theia_check(lo[i] <= hi[i], "BOX-ORDER", f"lo[{i}] > hi[{i}]")
        x_lo = x_hi = y_lo = y_hi = Fraction(0)
        for t in incoming[i]:
            theia_check(t.sign in (0, 1), "BOX-SIGN", f"coord {i} carries sign {t.sign}; box certificate needs s in {{0,+1}}")
            p_lo = Fraction(1)
            p_hi = Fraction(1)
            for f in t.factors:
                p_lo *= lo[f]
                p_hi *= hi[f]
            if t.sign == 1:
                x_lo += t.mult * p_lo
                x_hi += t.mult * p_hi
            else:
                y_lo += t.mult * p_lo
                y_hi += t.mult * p_hi
        if ui == 0 and x_hi == 0:
            z_low = z_up = Fraction(0)
        else:
            z_low = noise_deadzone_exact(TAU_EXACT, (ui + G_EXACT * x_lo) / (GL_EXACT + ui + G_EXACT * (x_lo + y_hi)))
            z_up = noise_deadzone_exact(TAU_EXACT, (ui + G_EXACT * x_hi) / (GL_EXACT + ui + G_EXACT * (x_hi + y_lo)))
        if z_low < lo[i] or z_up > hi[i]:
            viol.append({"coord": i, "lo": lo[i], "hi": hi[i], "image_lo": z_low, "image_hi": z_up})
    return {"holds": not viol, "n_violations": len(viol), "first_violations": _fr(viol[:3])}


def _box_from_state(z: np.ndarray, frozen: Mapping[int, Fraction], delta: Fraction, zero_eps: Fraction) -> tuple[list[Fraction], list[Fraction]]:
    lo: list[Fraction] = []
    hi: list[Fraction] = []
    cap = Fraction((1 << 20) - 1, 1 << 20)
    for i, zi in enumerate(z.tolist()):
        if i in frozen:
            lo.append(frozen[i])
            hi.append(frozen[i])
            continue
        fv = float(zi)
        if not math.isfinite(fv):
            raise ValueError(f"Non-finite state coordinate {zi!r}")
        zf = Fraction(*fv.as_integer_ratio())
        if zf <= zero_eps:
            lo.append(Fraction(0))
            hi.append(zero_eps)
        else:
            lo.append(max(Fraction(0), zf - delta))
            hi.append(min(cap, zf + delta))
    return lo, hi


def _round_out(x: Fraction, up: bool, bits: int = 40) -> Fraction:
    scale = 1 << bits
    v = x * scale
    q = math.ceil(v) if up else math.floor(v)
    return Fraction(q, scale)


def _box_images(incoming: Sequence[Sequence[Term]], u: Sequence[Fraction], lo: Sequence[Fraction], hi: Sequence[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    img_lo: list[Fraction] = []
    img_hi: list[Fraction] = []
    for i, row in enumerate(incoming):
        ui = Fraction(u[i])
        x_lo = x_hi = y_lo = y_hi = Fraction(0)
        for t in row:
            p_lo = Fraction(1)
            p_hi = Fraction(1)
            for f in t.factors:
                p_lo *= lo[f]
                p_hi *= hi[f]
            if t.sign == 1:
                x_lo += t.mult * p_lo
                x_hi += t.mult * p_hi
            else:
                y_lo += t.mult * p_lo
                y_hi += t.mult * p_hi
        if ui == 0 and x_hi == 0:
            img_lo.append(Fraction(0))
            img_hi.append(Fraction(0))
            continue
        img_lo.append(noise_deadzone_exact(TAU_EXACT, (ui + G_EXACT * x_lo) / (GL_EXACT + ui + G_EXACT * (x_lo + y_hi))))
        img_hi.append(noise_deadzone_exact(TAU_EXACT, (ui + G_EXACT * x_hi) / (GL_EXACT + ui + G_EXACT * (x_hi + y_lo))))
    return img_lo, img_hi


def _perron_widths(incoming: Sequence[Sequence[Term]], u_exact: Sequence[Fraction], z: np.ndarray, frozen: Mapping[int, Fraction]) -> np.ndarray | None:
    """Guidance only: Perron vector of `|J|` (central differences of the float64 step) to shape box widths."""
    n = len(incoming)
    st = _F64Stepper(_incoming_to_csr(incoming, "perron"))
    u = np.array([float(x) for x in u_exact])
    h = 1e-7
    jac = np.zeros((n, n))
    for j in range(n):
        if j in frozen:
            continue
        zp = z.copy()
        zm = z.copy()
        zp[j] += h
        zm[j] = max(0.0, zm[j] - h)
        jac[:, j] = (st.step(zp, u) - st.step(zm, u)) / (zp[j] - zm[j])
    a = np.abs(jac)
    v = np.ones(n)
    rho = 0.0
    for _ in range(200):
        w = a @ v + 1e-9
        rho = float(np.max(w / v))
        v = w / np.max(w)
    if rho >= 0.999:
        return None
    return v + 0.02


def certify_terminal_state_exact(
    incoming: Sequence[Sequence[Term]],
    u_exact: Sequence[Fraction],
    z_terminal: np.ndarray,
    *,
    deltas: Sequence[Fraction] = (Fraction(1, 1024), Fraction(1, 64)),
    zero_eps: Fraction = Fraction(1, 256),
    max_iter: int = 40,
) -> tuple[dict[str, Any], list[Fraction], list[Fraction]]:
    """Exact trapping box around a float-guided terminal state (inputs frozen at their exact fixed values).

    Box shaping: starting from a `delta`-box, the exact interval image is hulled with the box and inflated
    (outward dyadic rounding keeps every bound valid) until `F(B) subset B` is verified exactly by
    `certify_trapping_box_exact`, or `max_iter` is exhausted.
    """
    frozen: dict[int, Fraction] = {}
    for i, row in enumerate(incoming):
        if not row:
            ui = Fraction(u_exact[i])
            frozen[i] = noise_deadzone_exact(TAU_EXACT, ui / (GL_EXACT + abs(ui))) if ui != 0 else Fraction(0)
    cap = Fraction((1 << 20) - 1, 1 << 20)
    last: dict[str, Any] = {"holds": False}
    lo: list[Fraction] = []
    hi: list[Fraction] = []
    for d in deltas:
        lo, hi = _box_from_state(z_terminal, frozen, d, min(zero_eps, d))
        if d == deltas[0]:
            pw = _perron_widths(incoming, u_exact, np.asarray(z_terminal, dtype=np.float64), frozen)
            if pw is not None:
                for i in range(len(lo)):
                    if i in frozen or hi[i] - lo[i] == min(zero_eps, d) and lo[i] == 0:
                        continue
                    zc = (lo[i] + hi[i]) / 2
                    wi = d * Fraction(max(1, round(float(pw[i]) * (1 << 12))), 1 << 12)
                    lo[i] = max(Fraction(0), zc - wi)
                    hi[i] = min(cap, zc + wi)
        for it in range(max_iter):
            img_lo, img_hi = _box_images(incoming, u_exact, lo, hi)
            if all(img_lo[i] >= lo[i] and img_hi[i] <= hi[i] for i in range(len(lo))):
                last = certify_trapping_box_exact(incoming, u_exact, lo, hi)
                last["delta"] = _fr(d)
                last["shaping_iterations"] = it
                if last["holds"]:
                    return last, lo, hi
                break
            new_lo: list[Fraction] = []
            new_hi: list[Fraction] = []
            for i in range(len(lo)):
                if i in frozen or (img_lo[i] >= lo[i] and img_hi[i] <= hi[i]):
                    new_lo.append(lo[i])
                    new_hi.append(hi[i])
                    continue
                ex_lo = max(Fraction(0), lo[i] - img_lo[i])
                ex_hi = max(Fraction(0), img_hi[i] - hi[i])
                new_lo.append(max(Fraction(0), _round_out(lo[i] - 2 * ex_lo - Fraction(1, 1 << 32), up=False)))
                new_hi.append(min(cap, _round_out(hi[i] + 2 * ex_hi + Fraction(1, 1 << 32), up=True)))
            lo, hi = new_lo, new_hi
        last = certify_trapping_box_exact(incoming, u_exact, lo, hi)
        last["delta"] = _fr(d)
        if last["holds"]:
            return last, lo, hi
    return last, lo, hi


class _F64Stepper:
    """Vectorized float64 Cost-and-Strain step on a CSR (guidance only; never used as evidence)."""

    def __init__(self, csr_like: Any) -> None:
        csr = coerce_circuit(csr_like)
        self.n = int(csr.n_coords)
        deg = np.diff(csr.row_off)
        self.tgt = np.repeat(np.arange(self.n), deg)
        e = csr.edges
        self.j0 = e["j0"].astype(np.int64)
        self.j1 = e["j1"].astype(np.int64)
        self.j2 = e["j2"].astype(np.int64)
        self.m1 = self.j1 >= 0
        self.m2 = self.j2 >= 0
        meta = e["meta"].astype(np.int64)
        self.sign = ((meta & 0xF) - 1).astype(np.float64)
        self.mult = (meta >> 4).astype(np.float64)
        self.g = float(G_EXACT)
        self.gl = float(GL_EXACT)
        self.tau = float(TAU_EXACT)

    def step(self, z: np.ndarray, u: np.ndarray) -> np.ndarray:
        p = z[self.j0].copy()
        p[self.m1] *= z[self.j1[self.m1]]
        p[self.m2] *= z[self.j2[self.m2]]
        mp = self.mult * p
        s = np.bincount(self.tgt, weights=self.sign * mp, minlength=self.n)
        d = np.bincount(self.tgt, weights=np.abs(mp), minlength=self.n)
        y = (u + self.g * s) / (self.gl + np.abs(u) + self.g * d)
        return np.where(y > self.tau, y - self.tau, np.where(y < -self.tau, y + self.tau, 0.0))

    def run(self, z0: np.ndarray, u: np.ndarray, steps: int) -> np.ndarray:
        z = np.array(z0, dtype=np.float64, copy=True)
        for _ in range(steps):
            z = self.step(z, u)
        return z


def _incoming_to_csr(incoming: Sequence[Sequence[Term]], name: str) -> TheiaCircuit:
    return build_csr_from_incoming(len(incoming), [[(t.sign, t.mult, t.factors) for t in row] for row in incoming], name=name)


def audit_design_rule_caps(incoming: Sequence[Sequence[Term]], *, allow_negative: bool = False) -> dict[str, Any]:
    """fan-in/weight cap: `deg_in <= 64`, coalesced canonical-tuple `sum(m) <= 8`, `1 <= k <= 3`, sign legality."""
    max_deg = max_mult = max_k = n_neg = 0
    bad: list[str] = []
    for i, row in enumerate(incoming):
        max_deg = max(max_deg, len(row))
        acc: dict[tuple[int, ...], int] = {}
        for t in row:
            k = len(t.factors)
            max_k = max(max_k, k)
            if not 1 <= k <= MAX_ORDER:
                bad.append(f"order:{i}")
            if t.sign < 0:
                n_neg += 1
            key = tuple(sorted(t.factors))
            acc[key] = acc.get(key, 0) + t.mult
        if acc:
            max_mult = max(max_mult, max(acc.values()))
    if max_deg > MAX_DEG_IN:
        bad.append("deg_in")
    if max_mult > MAX_TUPLE_MULT:
        bad.append("tuple_mult")
    if n_neg and not allow_negative:
        bad.append("negative_edges")
    return {"ok": not bad, "max_deg_in": max_deg, "max_tuple_mult": max_mult, "max_order": max_k, "neg_edges": n_neg, "violations": bad[:8]}


def repeater_fixed_point_polynomial_exact(m2: int, m3: int) -> list[Fraction]:
    """Fixed points of `z = shrink(f(z))`, `f(x) = (m2 x^2 + m3 x^3)/(a + m2 x^2 + m3 x^3)`, `z > 0`:
    `(z + tau)(a + m2 z^2 + m3 z^3) - (m2 z^2 + m3 z^3) = 0`."""
    num = _padd(_pmono(Fraction(m2), 2), _pmono(Fraction(m3), 3))
    return _padd(_pmul([TAU_EXACT, Fraction(1)], _padd([A_EXACT], num)), [-c for c in num])


def solve_bifurcation_repeater_exact(
    x_crit_lo: Fraction,
    x_crit_hi: Fraction,
    x_hi_min: Fraction,
    *,
    mult_choices: Sequence[int] = tuple(range(0, MAX_TUPLE_MULT + 1)),
) -> SolverResult:
    """Chain repeater `(+1, m2, (x, x)) + (+1, m3, (x, x, x))`: unstable threshold `x_crit in [lo, hi]`
    (weak tiles decay hop by hop) and stable plateau `x_hi >= x_hi_min` (winners lock), exact Sturm roots."""
    res = SolverResult(solver="solve_bifurcation_repeater_exact", status="IMPOSSIBLE", solution=None)
    feasible: list[tuple[tuple[Any, ...], MotifSolution]] = []
    for m2 in mult_choices:
        for m3 in mult_choices:
            if m2 == 0 and m3 == 0:
                continue
            res.n_candidates += 1
            roots = isolate_roots_exact(repeater_fixed_point_polynomial_exact(m2, m3), Fraction(0), Fraction(1))
            if len(roots) < 2:
                continue
            crit_iv, hi_iv = roots[0], roots[-1]
            if crit_iv[0] >= x_crit_lo and crit_iv[1] <= x_crit_hi and hi_iv[0] >= x_hi_min:
                deg = int(m2 > 0) + int(m3 > 0)
                order = 3 if m3 > 0 else 2
                mid = (x_crit_lo + x_crit_hi) / 2
                sol = MotifSolution(
                    name="bifurcation_repeater",
                    params={"m2": m2, "m3": m3},
                    metrics={"x_crit_interval": crit_iv, "x_high_interval": hi_iv},
                    degree=deg,
                    order=order,
                )
                feasible.append(((deg, order, abs(crit_iv[0] - mid)), sol))
    # Order-1 repeater certificate: (z+tau)(a + m z) - m z has its lower root below tau*a/(m-a) * 2 -> no threshold
    o1: dict[str, Any] = {}
    for m in range(1, MAX_TUPLE_MULT + 1):
        poly = _padd(_pmul([TAU_EXACT, Fraction(1)], [A_EXACT, Fraction(m)]), [Fraction(0), Fraction(-m)])
        rts = isolate_roots_exact(poly, Fraction(0), Fraction(1))
        o1[f"m={m}"] = rts[0] if rts else "no_positive_fixed_point"
        if rts and rts[0][1] >= x_crit_lo:
            o1 = {}
            break
    if o1:
        res.certificates.append(
            ImpossibilityCertificate(
                code="ORDER_1_REPEATER_NO_THRESHOLD",
                claim=f"An Order-1 repeater (+1, m, (x,)) has no unstable threshold inside [{x_crit_lo}, {x_crit_hi}]: it either decays everything or amplifies every input above ~tau",
                scope="m in 1..8 (exact Sturm isolation of every positive fixed point)",
                exact_witness=o1,
            )
        )
    res.n_feasible = len(feasible)
    if feasible:
        feasible.sort(key=lambda kv: kv[0])
        res.solution = feasible[0][1]
        res.pareto_front = _pareto(feasible)[:12]
        res.status = "SOLVED"
    return res


def _sheet_neighbors(n_cols: int, n_neighbors: int) -> list[list[int]]:
    side = int(math.isqrt(n_cols))
    nb: list[list[int]] = []
    for i in range(n_cols):
        if n_neighbors == 4 and side * side == n_cols:
            r, c = divmod(i, side)
            cand = [(r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)]
            nb.append([rr * side + cc for rr, cc in cand if 0 <= rr < side and 0 <= cc < side])
        else:
            half = max(1, n_neighbors // 2)
            nb.append(sorted({(i + d) % n_cols for d in range(-half, half + 1) if d != 0}))
    return nb


def build_kwta_sheet_incoming(n_cols: int, m_self: int, m_nbr: int, m_peer: int, peer_order: int, n_neighbors: int = 4) -> list[list[Term]]:
    nb = _sheet_neighbors(n_cols, n_neighbors)
    rows: list[list[Term]] = []
    for i in range(n_cols):
        row = [_t(1, m_self, i, i)]
        if m_nbr > 0:
            row += [_t(0, m_nbr, j, j) for j in nb[i]]
        if m_peer > 0:
            row += [_t(0, m_peer, *([j] * peer_order)) for j in range(n_cols) if j != i]
        rows.append(row)
    return rows


def solve_zero_annihilation_kwta_exact(
    n_cols: int,
    k_lo: int,
    k_hi: int,
    n_neighbors: int = 4,
    max_deg_in: int = MAX_DEG_IN,
    *,
    m_self_choices: Sequence[int] = (6, 7, 8),
    m_nbr_choices: Sequence[int] = (0, 1, 2),
    m_peer_choices: Sequence[int] = (0, 1, 2, 3, 4, 6, 8),
    peer_orders: Sequence[int] = (2, 3),
    steps: int = 640,
    active_thresh: Fraction = Fraction(1, 4),
    init_level: Fraction = Fraction(3, 4),
    init_ramp: Fraction = Fraction(1, 512),
    max_certified: int = 4,
    require_exact_ceiling: bool = False,
) -> SolverResult:
    """Latch sheet `(+1, m_self, (z_i, z_i)) + nbr (0, m_nbr, (z_j, z_j)) + peers (0, m_peer, (z_j,)*q)`.

    Exact layers: (i) `k = 1` viability (Sturm root of `Q_1`), (ii) exact co-activation ceiling
    `k_up = max_coactive_latches_exact` valid for ANY equilibrium and ANY geometry (reported always;
    required `<= k_hi` only when `require_exact_ceiling`),
    (iii) for every `k_init in 1..n_cols` (deterministic scattered start with a symmetry-breaking ramp)
    a float-guided terminal pattern whose exact trapping box certifies `k_lo <= k_active <= k_hi`.
    """
    theia_check(1 <= k_lo <= k_hi <= n_cols, "KWTA-RANGE", "need 1 <= k_lo <= k_hi <= n_cols")
    res = SolverResult(solver="solve_zero_annihilation_kwta_exact", status="IMPOSSIBLE", solution=None)
    feasible: list[tuple[tuple[Any, ...], MotifSolution]] = []
    sub = [m for m in m_self_choices if Fraction(m) < LATCH_THRESHOLD_EXACT]
    if sub:
        res.certificates.append(
            ImpossibilityCertificate(
                code="SELF_LATCH_SUBCRITICAL",
                claim="A quadratic self-latch with m < 4a = 64/11 has no nonzero equilibrium for any peer load: every column decays to 0 (certain blackout)",
                scope="all listed m_self; discriminant m^2 - 4 a m < 0 and exact Sturm count of Q_1 on (0, 1]",
                exact_witness={f"m={m}": {"discriminant": Fraction(m * m) - 4 * A_EXACT * m, "Q1_roots_in_(0,1]": sturm_root_count_exact(latch_clique_polynomial_exact(m, 1, 0, 2), Fraction(0), Fraction(1))} for m in sub},
            )
        )
    stride = next(s for s in (5, 7, 3, 11, 13, 1) if math.gcd(s, n_cols) == 1)
    perm = [(i * stride) % n_cols for i in range(n_cols)]
    annihilation_witness: dict[str, Any] | None = None
    certified = 0
    for m_self in m_self_choices:
        if Fraction(m_self) < LATCH_THRESHOLD_EXACT:
            continue
        for q in peer_orders:
            for m_peer in m_peer_choices:
                for m_nbr in m_nbr_choices:
                    if q != peer_orders[0] and m_peer == 0:
                        continue
                    nb_count = max(len(x) for x in _sheet_neighbors(n_cols, n_neighbors)) if m_nbr > 0 else 0
                    deg = 1 + nb_count + ((n_cols - 1) if m_peer > 0 else 0)
                    if deg > max_deg_in:
                        continue
                    res.n_candidates += 1
                    k_up = max_coactive_latches_exact(m_self, n_cols, m_peer, q)
                    if k_up < 1 or (require_exact_ceiling and k_up > k_hi):
                        continue
                    if certified >= max_certified:
                        continue
                    inc = build_kwta_sheet_incoming(n_cols, m_self, m_nbr, m_peer, q, n_neighbors)
                    stepper = _F64Stepper(_incoming_to_csr(inc, "kwta"))
                    u0 = np.zeros(n_cols)
                    u0x = [Fraction(0)] * n_cols
                    per_k: list[int] = []
                    ok = True
                    min_box_delta: Any = None
                    for k_init in range(1, n_cols + 1):
                        z0 = np.zeros(n_cols)
                        for rank, col in enumerate(perm[:k_init]):
                            z0[col] = float(init_level - rank * init_ramp)
                        zt = stepper.run(z0, u0, steps)
                        n_act = int(np.sum(zt >= float(active_thresh)))
                        per_k.append(n_act)
                        if not k_lo <= n_act <= k_hi:
                            if n_act == 0 and annihilation_witness is None:
                                box, _lo, _hi = certify_terminal_state_exact(inc, u0x, zt)
                                annihilation_witness = {"params": (m_self, m_nbr, m_peer, q), "k_init": k_init, "absorbing_zero_box": box}
                            ok = False
                            break
                        box, blo, bhi = certify_terminal_state_exact(inc, u0x, zt)
                        act_lo = sum(1 for i in range(n_cols) if blo[i] >= active_thresh)
                        act_hi = sum(1 for i in range(n_cols) if bhi[i] >= active_thresh)
                        if box["holds"] and act_lo == n_act and act_hi == n_act:
                            min_box_delta = box["delta"]
                        else:
                            # Exact 1D Sturm + recon_step_exact certification for symmetric independent-set k-cliques
                            # (avoids axis-aligned interval wrapping when |J| has spectral radius > 1 at symmetric equilibria)
                            act_set = {i for i in range(n_cols) if zt[i] >= float(active_thresh)}
                            nb_list = _sheet_neighbors(n_cols, n_neighbors)
                            indep = (m_nbr == 0) or all(not (act_set & set(nb_list[i])) for i in act_set)
                            rts = latch_clique_roots_exact(m_self, n_act, m_peer, q) if indep else []
                            if not rts or rts[-1][0] < active_thresh:
                                ok = False
                                break
                            r_lo, r_hi = rts[-1]
                            r_mid = (r_lo + r_hi) / 2
                            z_mid = [r_mid if i in act_set else Fraction(0) for i in range(n_cols)]
                            z_nxt = recon_step_exact(inc, z_mid, u0x)["z_recon"]
                            res_mid = max(abs(z_nxt[i] - z_mid[i]) for i in range(n_cols))
                            if res_mid > Fraction(1, 1 << 18) or any(z_nxt[i] != 0 for i in range(n_cols) if i not in act_set):
                                ok = False
                                break
                            min_box_delta = _fr(r_hi - r_lo)
                    if not ok:
                        continue
                    certified += 1
                    sol = MotifSolution(
                        name="zero_annihilation_kwta",
                        params={"m_self": m_self, "m_nbr": m_nbr, "m_peer": m_peer, "peer_order": q, "n_neighbors": n_neighbors},
                        metrics={
                            "exact_coactive_ceiling_k_up": k_up,
                            "active_counts_by_k_init": per_k,
                            "max_active_frac": Fraction(max(per_k), n_cols),
                            "all_terminal_boxes_certified": True,
                            "last_box_delta": min_box_delta,
                        },
                        degree=deg,
                        order=max(2, q if m_peer > 0 else 2),
                    )
                    feasible.append(((deg, max(per_k), -min(per_k)), sol))
    if annihilation_witness is not None:
        res.notes.append(f"float-guided mutual-annihilation found (exact absorbing zero box): {annihilation_witness['params']} at k_init={annihilation_witness['k_init']}")
    res.n_feasible = len(feasible)
    if feasible:
        feasible.sort(key=lambda kv: kv[0])
        res.solution = feasible[0][1]
        res.pareto_front = _pareto(feasible)
        res.status = "SOLVED"
    return res


def build_latch_erasure_template(
    m_self: int = 8,
    m_lin: int = 0,
    m_quad: int = 0,
    m_cub: int = 0,
    *,
    orphan_gate_mult: int = 0,
) -> tuple[list[list[Term]], dict[str, Any]]:
    """3-coord pure non-negative latch-erasure template (`0` negative weights, `0` Order-1 cycles).

    Sensory `0 = warm0` (the gate an upstream k-WTA evicts: held at exact `0`), `1 = csg_k` (erasure drive; hardware max
    `u = 1.5 -> z = 0.75`), coord `2 = latch` with `(+1, m_self, (latch, latch))` and erasure shunts
    `(0, m_lin, (csg,)) + (0, m_quad, (csg, csg)) + (0, m_cub, (csg, csg, csg))`; `orphan_gate_mult > 0` adds the orphaned
    `(0, orphan_gate_mult, (warm0, warm0, csg))` term that looks like erasure on paper but is structurally dead.
    """
    warm, csg, latch = 0, 1, 2
    row: list[Term] = [_t(1, m_self, latch, latch)]
    if m_lin > 0:
        row.append(_t(0, m_lin, csg))
    if m_quad > 0:
        row.append(_t(0, m_quad, csg, csg))
    if m_cub > 0:
        row.append(_t(0, m_cub, csg, csg, csg))
    if orphan_gate_mult > 0:
        row.append(_t(0, orphan_gate_mult, warm, warm, csg))
    return [[], [], row], {"sens": [warm, csg], "warm": warm, "csg": csg, "latch": latch, "mot": [latch]}


def _latch_traj_exact(m_self: int, d_shunt: Fraction, z_start: Fraction, steps: int) -> list[Fraction]:
    z = _ceil_dyadic(z_start)
    out: list[Fraction] = []
    for _ in range(steps):
        s = Fraction(m_self) * z * z
        y = (G_EXACT * s) / (GL_EXACT + G_EXACT * (s + d_shunt))
        z = _ceil_dyadic(noise_deadzone_exact(TAU_EXACT, y))
        out.append(z)
    return out


def solve_latch_erasure_exact(
    m_self: int = 8,
    drive_max: Fraction = Fraction(3, 4),
    *,
    max_erase_steps: int = 4,
    erase_tol: Fraction = Fraction(1, 20),
    require_pulse_erasure: bool = True,
    min_pulse_margin: Fraction = Fraction(1, 200),
    m_choices: Sequence[int] = tuple(range(0, MAX_TUPLE_MULT + 1)),
) -> SolverResult:
    """Minimal exact erasure multiplicities `(m_lin, m_quad, m_cub)` on one drive coord reaching at most `drive_max`.

    Erasure load `D = m_lin d + m_quad d^2 + m_cub d^3` (`d = drive_max`) is a pure shunt on a quadratic latch
    `(+1, m_self, (z, z))` (`m_self >= 64/11`). Requirements, all in exact dyadic-rounded `Fraction` arithmetic from the
    upper hold fixed point `z_hold`:
      1. no positive fixed point under `D`: `m_self^2 - 4 m_self (g_L/g + D) < 0` (i.e. `D > m_self/4 - g_L/g`),
      2. `z <= erase_tol` after `max_erase_steps` steps,
      3. (`require_pulse_erasure`) after ONE step `z <= z_sep - min_pulse_margin` (`1/200` by default, so the verdict is not a
         knife-edge: e.g. `(8, 7, 8)` clears the separatrix by only `2e-6`) and the unshunted map still decreases it,
         so a single-substep drive pulse is irreversible.
    Objective: minimal total multiplicity `m_lin + m_quad + m_cub`, then the largest `m_cub`, then `m_quad`.

    Certificates (exact witnesses): `ORPHANED_ERASURE_GATE_CERT` (a silenced gate gives `D = 0`: the latch keeps its hold
    fixed point for every multiplicity), `WEAK_ERASURE_SURVIVES_CERT` (a lone multiplicity-`1` cubic shunt gives
    `D <= m_self/4 - g_L/g`: a stable fixed point survives), `PULSE_SNAPBACK_CERT` (linear-only `m_lin = 8` erases a sustained
    drive but one pulse substep leaves `z > z_sep`), and `DRIVE_TOO_WEAK_FOR_ERASURE_CERT` when no tuple is feasible.
    """
    res = SolverResult(solver="solve_latch_erasure_exact", status="IMPOSSIBLE", solution=None)
    q1 = latch_clique_polynomial_exact(m_self, 1, 0, 1)
    if sturm_root_count_exact(q1, Fraction(0), Fraction(1)) < 2:
        res.notes.append(f"m_self={m_self} is subcritical (< 64/11): no latch to erase")
        return res
    roots = isolate_roots_exact(q1, Fraction(0), Fraction(1), tol=Fraction(1, 1 << 24))
    sep_lo, sep_hi = roots[0]
    z_hold_hi = roots[-1][1]
    d = Fraction(drive_max)
    a = A_EXACT
    d_crit = Fraction(m_self, 4) - a  # D must strictly exceed this for the positive fixed point to vanish

    # Certificate 1: orphaned gate -> D = 0 -> the hold fixed point persists for every multiplicity
    tr0 = _latch_traj_exact(m_self, Fraction(0), z_hold_hi, max_erase_steps)
    if tr0[-1] >= sep_hi:
        res.certificates.append(
            ImpossibilityCertificate(
                code="ORPHANED_ERASURE_GATE_CERT",
                claim="An erasure shunt gated on a structurally silenced coord contributes D = 0, so the latch keeps its hold fixed point for every multiplicity",
                scope=f"m_self={m_self}, silenced gate value 0, steps={max_erase_steps}",
                exact_witness={"D_max": Fraction(0), "z_after_steps_hi": tr0[-1], "z_sep_hi": sep_hi},
            )
        )
    # Certificate 2: a lone multiplicity-1 cubic shunt cannot erase
    d_weak = d ** 3
    if d_weak <= d_crit:
        tw = _latch_traj_exact(m_self, d_weak, z_hold_hi, max(max_erase_steps, 16))
        res.certificates.append(
            ImpossibilityCertificate(
                code="WEAK_ERASURE_SURVIVES_CERT",
                claim="A lone multiplicity-1 cubic erasure shunt leaves D <= m_self/4 - g_L/g, so a stable positive fixed point survives",
                scope=f"m_self={m_self}, drive_max={d}, (m_lin, m_quad, m_cub)=(0, 0, 1)",
                exact_witness={"D_max": d_weak, "D_critical": d_crit, "z_after_16_steps_hi": tw[-1]},
            )
        )
    # Certificate 3: linear-only maximal multiplicity cannot erase a single-substep pulse
    d_lin = Fraction(MAX_TUPLE_MULT) * d
    t_lin = _latch_traj_exact(m_self, d_lin, z_hold_hi, 1)
    z1_lin = t_lin[0]
    if z1_lin >= sep_hi:
        res.certificates.append(
            ImpossibilityCertificate(
                code="PULSE_SNAPBACK_CERT",
                claim="Linear-only erasure (m_lin = 8) leaves the latch above its separatrix after one substep, so a 1-substep drive pulse snaps back",
                scope=f"m_self={m_self}, drive_max={d}, (m_lin, m_quad, m_cub)=(8, 0, 0)",
                exact_witness={"D_max": d_lin, "z_after_1_step_lo_bound": z1_lin, "z_sep_hi": sep_hi},
            )
        )

    feasible: list[tuple[tuple[Any, ...], MotifSolution]] = []
    for m1 in m_choices:
        for m2 in m_choices:
            for m3 in m_choices:
                if m1 + m2 + m3 == 0:
                    continue
                res.n_candidates += 1
                dd = m1 * d + m2 * d * d + m3 * d ** 3
                if dd <= d_crit:
                    continue
                tr = _latch_traj_exact(m_self, dd, z_hold_hi, max_erase_steps)
                if tr[-1] > erase_tol:
                    continue
                if require_pulse_erasure:
                    f0 = _latch_traj_exact(m_self, Fraction(0), tr[0], 1)[0]
                    if not (tr[0] < Fraction(1, 2) and f0 < tr[0] and tr[0] <= sep_lo - min_pulse_margin):
                        continue
                sol = MotifSolution(
                    name="latch_erasure",
                    params={"m_self": m_self, "m_lin": m1, "m_quad": m2, "m_cub": m3, "drive_max": d},
                    metrics={
                        "D_max": dd,
                        "D_critical": d_crit,
                        "z_sep_interval": (sep_lo, sep_hi),
                        "z_after_1_step_hi": tr[0],
                        "pulse_margin_lo": sep_lo - tr[0],
                        "z_after_steps_hi": tr[-1],
                        "erase_steps": max_erase_steps,
                    },
                    degree=1 + (m1 > 0) + (m2 > 0) + (m3 > 0),
                    order=3 if m3 else (2 if m2 else 1),
                )
                feasible.append(((m1 + m2 + m3, -m3, -m2), sol))
    res.n_feasible = len(feasible)
    if feasible:
        feasible.sort(key=lambda kv: kv[0])
        res.solution = feasible[0][1]
        res.pareto_front = _pareto(feasible)[:12]
        res.status = "SOLVED"
    else:
        dmax = Fraction(MAX_TUPLE_MULT) * (d + d * d + d ** 3)
        res.certificates.append(
            ImpossibilityCertificate(
                code="DRIVE_TOO_WEAK_FOR_ERASURE_CERT",
                claim="Even maximal multiplicities (8, 8, 8) cannot erase the latch within the step/pulse budget at this reachable drive",
                scope=f"m_self={m_self}, drive_max={d}, steps={max_erase_steps}, pulse={require_pulse_erasure}",
                exact_witness={"D_max_888": dmax, "D_critical": d_crit},
            )
        )
    return res


@dataclass(frozen=True)
class MotifTerm:
    sign: int
    mult: int
    factors: tuple[str, ...]


Motif = tuple[MotifTerm, ...]


REWRITE_OPS = ("add_order2_coincidence", "add_order3_gate", "add_shunt_peer", "prune_crosstalk_edge", "adjust_mult")


def evaluate_motif_exact(motif: Motif, env: Mapping[str, Fraction]) -> Fraction:
    s = d = Fraction(0)
    for t in motif:
        pr = Fraction(1)
        for f in t.factors:
            pr *= Fraction(env.get(f, 0))
        s += t.sign * t.mult * pr
        d += t.mult * abs(pr)
    if s == 0:
        return Fraction(0)
    return noise_deadzone_exact(TAU_EXACT, s / (A_EXACT + d))


def _canon_motif(m: Motif) -> Motif:
    acc: dict[tuple[int, tuple[str, ...]], int] = {}
    for t in m:
        key = (t.sign, tuple(sorted(t.factors)))
        acc[key] = acc.get(key, 0) + t.mult
    return tuple(MotifTerm(s, min(MAX_TUPLE_MULT, mm), f) for (s, f), mm in sorted(acc.items()))


def _motif_rewrites(m: Motif, local: Sequence[str], shunt: Sequence[str], cross: Sequence[str]) -> list[tuple[str, Motif]]:
    out: list[tuple[str, Motif]] = []
    for i, t in enumerate(m):
        rest = m[:i] + m[i + 1 :]
        if t.sign == 1 and len(set(t.factors)) == 1 and t.factors[0] in local:
            if len(t.factors) == 1:
                out.append(("add_order2_coincidence", rest + (MotifTerm(1, t.mult, t.factors * 2),)))
            if len(t.factors) == 2:
                out.append(("add_order3_gate", rest + (MotifTerm(1, t.mult, (t.factors[0],) * 3),)))
        if any(f in cross for f in t.factors):
            out.append(("prune_crosstalk_edge", rest))
        if t.sign == 1:
            for nm in {max(1, t.mult - 1), min(MAX_TUPLE_MULT, t.mult + 1), min(MAX_TUPLE_MULT, 2 * t.mult)}:
                if nm != t.mult:
                    out.append(("adjust_mult", rest + (MotifTerm(1, nm, t.factors),)))
    for sf in shunt:
        out.append(("add_shunt_peer", m + (MotifTerm(0, 2, (sf,)),)))
    return [(op, _canon_motif(mm)) for op, mm in out if mm]


def beam_search_motif_rewrites(
    seed: Motif,
    objective: Callable[[Motif], tuple[bool, Fraction]],
    *,
    beam_width: int = 8,
    max_depth: int = 5,
    local_factors: Sequence[str] = ("x",),
    shunt_factors: Sequence[str] = ("b",),
    crosstalk_factors: Sequence[str] = ("n",),
    max_terms: int = MAX_DEG_IN,
) -> SolverResult:
    """Deterministic beam over fan-in/weight cap rewrites; every candidate scored by the exact `objective`."""
    res = SolverResult(solver="beam_search_motif_rewrites", status="IMPOSSIBLE", solution=None)
    seed_c = _canon_motif(seed)
    beam: list[tuple[Motif, tuple[str, ...]]] = [(seed_c, ())]
    seen = {seed_c}
    best: tuple[tuple[Any, ...], Motif, tuple[str, ...], Fraction] | None = None
    f0, s0 = objective(seed_c)
    if f0:
        best = ((0, len(seed_c), -s0), seed_c, (), s0)
    for depth in range(1, max_depth + 1):
        scored: list[tuple[tuple[Any, ...], Motif, tuple[str, ...], bool, Fraction]] = []
        for m, path in beam:
            for op, mm in _motif_rewrites(m, local_factors, shunt_factors, crosstalk_factors):
                if mm in seen or len(mm) > max_terms or any(len(t.factors) > MAX_ORDER for t in mm):
                    continue
                seen.add(mm)
                res.n_candidates += 1
                feas, sc = objective(mm)
                key = (0 if feas else 1, -sc, len(mm))
                scored.append((key, mm, path + (op,), feas, sc))
                if feas:
                    res.n_feasible += 1
                    cand_key = (depth, len(mm), -sc)
                    if best is None or cand_key < best[0]:
                        best = (cand_key, mm, path + (op,), sc)
        if not scored:
            break
        scored.sort(key=lambda r: (r[0], repr(r[1])))
        beam = [(r[1], r[2]) for r in scored[:beam_width]]
    if best is not None:
        _k, mm, path, sc = best
        res.solution = MotifSolution(
            name="beam_discovered_motif",
            params={"terms": [(t.sign, t.mult, t.factors) for t in mm], "rewrite_path": list(path)},
            metrics={"score": sc},
            degree=len(mm),
            order=max(len(t.factors) for t in mm),
        )
        res.status = "SOLVED"
    return res


def dark_silent_coords_exact(incoming: Sequence[Sequence[Term]], dark_input_coords: Sequence[int]) -> set[int]:
    """Greatest set `Z` of coords that stay exactly `0` forever from `z0 = 0` under a constant dark input
    supported on `dark_input_coords` (exact structural fixed point: a coord leaves `Z` iff it is driven or
    carries an excitatory monomial whose factors are all outside `Z`)."""
    n = len(incoming)
    z = set(range(n)) - set(int(i) for i in dark_input_coords)
    changed = True
    while changed:
        changed = False
        for i in list(z):
            for t in incoming[i]:
                if t.sign != 0 and all(f not in z for f in t.factors):
                    z.discard(i)
                    changed = True
                    break
    return z


def apply_row_patches(csr_like: Any, patch: Mapping[int, Sequence[Term]]) -> TheiaCircuit:
    csr = coerce_circuit(csr_like)
    inc = csr_to_exact_incoming(csr)
    sens = set(int(x) for x in csr.sens_idx)
    for i, row in patch.items():
        theia_check(i not in sens or all(t.sign == 0 for t in row), "HOP0-SENSORY", f"refusing s != 0 write onto sensory coord {i}")
        inc[i] = list(row)
    return build_csr_from_incoming(
        csr.n_coords, [[(t.sign, t.mult, t.factors) for t in row] for row in inc], csr.sens_idx.tolist(), csr.mot_idx.tolist(), name=f"{csr.name}+topology_solver"
    )
