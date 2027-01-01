"""theia_dynamics.core._quotient_bdd -- Hash-Consed Shared ROBDD Symbolic Reachability,
Mealy Partition-Refinement Bisimulation (`E_inf`), and `sat_one` Shortest `leaking_witness` Engine.

Breaks the `1,024`-state explicit-BFS ceiling of Pass 3.1/3.3 (`2^32..2^64+` micro-states with zero
explicit state enumeration), backing verified (`TheiaSymbolicAndHybridLifterLaws.lean`).

Strictly standalone `theia` + `arche-dynamics` isolated: pure Python stdlib + sibling `theia.schema`.
Zero bare `assert`s (`-B -O`-safe; fails closed via `theia_check` / `TheiaRefusal`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from .schema import TheiaRefusal, theia_check

REFUSAL_BDD_BUDGET_EXCEEDED: str = "BDD-NODE-BUDGET-EXCEEDED"
DEFAULT_MAX_BDD_NODES: int = 200_000


# =============================================================================
# 1. Hash-Consed Shared ROBDD Manager with Fail-Closed Node-Budget Guard
# =============================================================================


class SymbolicBDDManager:
    """Canonical Reduced Ordered Binary Decision Diagram (ROBDD) manager (`0 = FALSE`, `1 = TRUE`).

    Enforces a strict `max_nodes` ceiling (`BDD-NODE-BUDGET-EXCEEDED`) so exponential boolean
    functions (e.g. wide integer multipliers) fail closed deterministically instead of hanging.
    """

    FALSE: int = 0
    TRUE: int = 1

    def __init__(self, n_vars: int, *, max_nodes: int = DEFAULT_MAX_BDD_NODES) -> None:
        theia_check(int(n_vars) >= 0, "BDD-INVALID-VARS", f"n_vars must be >= 0, got {n_vars}")
        theia_check(int(max_nodes) >= 4, REFUSAL_BDD_BUDGET_EXCEEDED, f"max_nodes={max_nodes} < 4")
        self.n_vars: int = int(n_vars)
        self.max_nodes: int = int(max_nodes)
        # Parallel arrays for fast node lookup: node 0 = FALSE, node 1 = TRUE (sentinel var = n_vars)
        self._var: list[int] = [self.n_vars, self.n_vars]
        self._lo: list[int] = [0, 1]
        self._hi: list[int] = [0, 1]
        self._unique: dict[tuple[int, int, int], int] = {}
        self._ite_cache: dict[tuple[int, int, int], int] = {}
        self._not_cache: dict[int, int] = {0: 1, 1: 0}
        self._quant_cache: dict[tuple[int, frozenset[int], bool], int] = {}
        self._compose_cache: dict[tuple[int, int], int] = {}
        self._compose_epoch: int = 0
        self._var_bdds: list[int] = [self._mk(v, 0, 1) for v in range(self.n_vars)]

    @property
    def node_count(self) -> int:
        return len(self._var)

    def _mk(self, var: int, lo: int, hi: int) -> int:
        if lo == hi:
            return lo
        key = (var, lo, hi)
        hit = self._unique.get(key)
        if hit is not None:
            return hit
        if len(self._var) >= self.max_nodes:
            raise TheiaRefusal(
                f"THEIA[{REFUSAL_BDD_BUDGET_EXCEEDED}]: ROBDD exceeded max_nodes={self.max_nodes} "
                f"while allocating var={var}"
            )
        nid = len(self._var)
        self._var.append(var)
        self._lo.append(lo)
        self._hi.append(hi)
        self._unique[key] = nid
        return nid

    def var(self, v: int) -> int:
        theia_check(0 <= int(v) < self.n_vars, "BDD-VAR-RANGE", f"Variable {v} outside 0..{self.n_vars - 1}")
        return self._var_bdds[int(v)]

    def const(self, val: bool | int) -> int:
        return 1 if val else 0

    def not_(self, f: int) -> int:
        hit = self._not_cache.get(f)
        if hit is not None:
            return hit
        res = self._mk(self._var[f], self.not_(self._lo[f]), self.not_(self._hi[f]))
        self._not_cache[f] = res
        self._not_cache[res] = f
        return res

    def ite(self, f: int, g: int, h: int) -> int:
        if f == 1:
            return g
        if f == 0:
            return h
        if g == h:
            return g
        if g == 1 and h == 0:
            return f
        if g == 0 and h == 1:
            return self.not_(f)

        key = (f, g, h)
        hit = self._ite_cache.get(key)
        if hit is not None:
            return hit

        vf = self._var[f]
        vg = self._var[g]
        vh = self._var[h]
        top = vf
        if vg < top:
            top = vg
        if vh < top:
            top = vh

        f0 = self._lo[f] if vf == top else f
        f1 = self._hi[f] if vf == top else f
        g0 = self._lo[g] if vg == top else g
        g1 = self._hi[g] if vg == top else g
        h0 = self._lo[h] if vh == top else h
        h1 = self._hi[h] if vh == top else h

        r0 = self.ite(f0, g0, h0)
        r1 = self.ite(f1, g1, h1)
        res = self._mk(top, r0, r1)
        self._ite_cache[key] = res
        return res

    def and_(self, f: int, g: int) -> int:
        return self.ite(f, g, 0)

    def or_(self, f: int, g: int) -> int:
        return self.ite(f, 1, g)

    def xor_(self, f: int, g: int) -> int:
        return self.ite(f, self.not_(g), g)

    def iff_(self, f: int, g: int) -> int:
        return self.ite(f, g, self.not_(g))

    def implies_(self, f: int, g: int) -> int:
        return self.ite(f, g, 1)

    def and_many(self, nodes: Sequence[int]) -> int:
        acc = 1
        for n in nodes:
            if n == 0:
                return 0
            acc = self.ite(acc, n, 0)
        return acc

    def or_many(self, nodes: Sequence[int]) -> int:
        acc = 0
        for n in nodes:
            if n == 1:
                return 1
            acc = self.ite(acc, 1, n)
        return acc

    def support(self, f: int) -> set[int]:
        out: set[int] = set()
        seen: set[int] = {0, 1}
        stack = [f]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            out.add(self._var[cur])
            stack.append(self._lo[cur])
            stack.append(self._hi[cur])
        return out

    def dag_size(self, f: int) -> int:
        if f in (0, 1):
            return 1
        seen: set[int] = set()
        stack = [f]
        while stack:
            cur = stack.pop()
            if cur in seen or cur in (0, 1):
                continue
            seen.add(cur)
            stack.append(self._lo[cur])
            stack.append(self._hi[cur])
        return len(seen)

    def restrict(self, f: int, assignment: Mapping[int, int | bool]) -> int:
        if not assignment or f in (0, 1):
            return f
        memo: dict[int, int] = {0: 0, 1: 1}

        def _rec(n: int) -> int:
            hit = memo.get(n)
            if hit is not None:
                return hit
            v = self._var[n]
            if v in assignment:
                res = _rec(self._hi[n] if assignment[v] else self._lo[n])
            else:
                res = self._mk(v, _rec(self._lo[n]), _rec(self._hi[n]))
            memo[n] = res
            return res

        return _rec(f)

    def compose(self, f: int, subst: Mapping[int, int]) -> int:
        """Simultaneous functional substitution `v -> subst[v]` for `v in subst`."""
        if not subst or f in (0, 1):
            return f
        self._compose_epoch += 1
        epoch = self._compose_epoch
        max_subst_var = max(subst.keys())

        def _rec(n: int) -> int:
            if n in (0, 1):
                return n
            v = self._var[n]
            if v > max_subst_var and all(sv == self._var_bdds[k] for k, sv in subst.items() if k >= v):
                # Fast exit only when no substituted variable lies at or below `v`
                return n
            ck = (epoch, n)
            hit = self._compose_cache.get(ck)
            if hit is not None:
                return hit
            r0 = _rec(self._lo[n])
            r1 = _rec(self._hi[n])
            sv = subst.get(v)
            if sv is not None:
                res = self.ite(sv, r1, r0)
            else:
                res = self.ite(self._var_bdds[v], r1, r0)
            self._compose_cache[ck] = res
            return res

        res_out = _rec(f)
        if len(self._compose_cache) > 100_000:
            self._compose_cache.clear()
        return res_out

    def rename_vars(self, f: int, mapping: Mapping[int, int]) -> int:
        """Fast variable renaming `v -> mapping[v]`."""
        if not mapping or f in (0, 1):
            return f
        return self.compose(f, {int(k): self._var_bdds[int(val)] for k, val in mapping.items()})

    def quantify(self, f: int, qvars: frozenset[int] | set[int], *, universal: bool = False) -> int:
        """Exact existential (`universal=False`) or universal (`universal=True`) quantification."""
        if not qvars or f in (0, 1):
            return f
        qf = qvars if isinstance(qvars, frozenset) else frozenset(qvars)
        max_q = max(qf)

        def _rec(n: int) -> int:
            if n in (0, 1):
                return n
            v = self._var[n]
            if v > max_q:
                return n
            ck = (n, qf, universal)
            hit = self._quant_cache.get(ck)
            if hit is not None:
                return hit
            r0 = _rec(self._lo[n])
            r1 = _rec(self._hi[n])
            if v in qf:
                res = self.and_(r0, r1) if universal else self.or_(r0, r1)
            else:
                res = self._mk(v, r0, r1)
            self._quant_cache[ck] = res
            return res

        out = _rec(f)
        if len(self._quant_cache) > 100_000:
            self._quant_cache.clear()
        return out

    def exists(self, f: int, qvars: frozenset[int] | set[int]) -> int:
        return self.quantify(f, qvars, universal=False)

    def forall(self, f: int, qvars: frozenset[int] | set[int]) -> int:
        return self.quantify(f, qvars, universal=True)

    def sat_one(self, f: int, target_vars: Sequence[int] | None = None) -> dict[int, int] | None:
        """Deterministic shortest-zero-preferring satisfying assignment for `f` (`None` if `f == FALSE`)."""
        if f == 0:
            return None
        chosen: dict[int, int] = {}
        cur = f
        while cur not in (0, 1):
            v = self._var[cur]
            lo = self._lo[cur]
            if lo != 0:
                chosen[v] = 0
                cur = lo
            else:
                chosen[v] = 1
                cur = self._hi[cur]
        if target_vars is not None:
            return {int(v): chosen.get(int(v), 0) for v in target_vars}
        return chosen

    def sat_count(self, f: int, domain_vars: Sequence[int]) -> int:
        """Exact `O(|DAG(f)|)` model count of `f` over `domain_vars` (handles `2^64+` without enumeration)."""
        if f == 0:
            return 0
        sorted_dom = sorted(set(int(v) for v in domain_vars))
        pos_of = {v: i for i, v in enumerate(sorted_dom)}
        m = len(sorted_dom)
        if f == 1:
            return 1 << m

        memo: dict[int, tuple[int, int]] = {0: (m, 0), 1: (m, 1)}

        def _count_node(n: int) -> tuple[int, int]:
            hit = memo.get(n)
            if hit is not None:
                return hit
            v = self._var[n]
            p = pos_of.get(v)
            # Every variable in `f` within `domain_vars` has a rank `p`; non-domain vars should not appear
            theia_check(p is not None, "BDD-SATCOUNT-FREE-VAR", f"Free variable {v} outside domain_vars in sat_count")
            idx_p = int(p) if p is not None else m
            p_lo, c_lo = _count_node(self._lo[n])
            p_hi, c_hi = _count_node(self._hi[n])
            total = (c_lo << (p_lo - idx_p - 1)) + (c_hi << (p_hi - idx_p - 1))
            res = (idx_p, total)
            memo[n] = res
            return res

        top_p, top_c = _count_node(f)
        return top_c << top_p


# =============================================================================
# 2. Bit-Vector Symbolic Arithmetic & `TheiaProgramIR -> SymbolicMachineBDD`
# =============================================================================


@dataclass(frozen=True)
class SymbolicMachineBDD:
    """Symbolic ROBDD transition & readout model of a `TheiaProgramIR`."""

    mgr: SymbolicBDDManager
    ir: Any
    input_bit_vars: dict[str, tuple[int, ...]]
    state_s_vars: dict[str, tuple[int, ...]]
    state_stilde_vars: dict[str, tuple[int, ...]]
    state_snext_vars: dict[str, tuple[int, ...]]
    all_u_vars: tuple[int, ...]
    all_s_vars: tuple[int, ...]
    all_stilde_vars: tuple[int, ...]
    all_snext_vars: tuple[int, ...]
    valid_u_bdd: int
    valid_s_bdd: int
    valid_stilde_bdd: int
    init_s_bdd: int
    next_state_bdds: dict[str, tuple[int, ...]]
    output_bdds: dict[str, tuple[int, ...]]


def _bdd_unsigned_lt_const(mgr: SymbolicBDDManager, bits: Sequence[int], limit: int) -> int:
    """Exact BDD for unsigned `bits < limit` (`bits` LSB-first)."""
    w = len(bits)
    if limit <= 0:
        return mgr.FALSE
    if limit >= (1 << w):
        return mgr.TRUE
    acc = mgr.FALSE
    # Evaluate from LSB to MSB: at bit i, if limit bit i is 1, (~b_i) | (b_i & acc); else (~b_i & acc)
    for i in range(w):
        lim_b = (limit >> i) & 1
        bi = bits[i]
        if lim_b == 1:
            acc = mgr.ite(bi, acc, mgr.TRUE)
        else:
            acc = mgr.ite(bi, mgr.FALSE, acc)
    return acc


def _bdd_eq_const_bits(mgr: SymbolicBDDManager, bits: Sequence[int], target_bits: Sequence[int]) -> int:
    terms = [b if tb else mgr.not_(b) for b, tb in zip(bits, target_bits)]
    return mgr.and_many(terms)


def _bdd_eq_vec(mgr: SymbolicBDDManager, a_bits: Sequence[int], b_bits: Sequence[int]) -> int:
    return mgr.and_many([mgr.iff_(a, b) for a, b in zip(a_bits, b_bits)])


def _bdd_ripple_add_sub(
    mgr: SymbolicBDDManager,
    a_bits: Sequence[int],
    b_bits: Sequence[int],
    *,
    subtract: bool = False,
) -> tuple[tuple[int, ...], int]:
    """Symbolic ripple-carry `a + b` or `a - b = a + ~b + 1` (LSB-first)."""
    carry = mgr.TRUE if subtract else mgr.FALSE
    out: list[int] = []
    for a, raw_b in zip(a_bits, b_bits):
        b = mgr.not_(raw_b) if subtract else raw_b
        axb = mgr.xor_(a, b)
        s = mgr.xor_(axb, carry)
        carry = mgr.or_(mgr.and_(a, b), mgr.and_(carry, axb))
        out.append(s)
    return tuple(out), carry


def _bdd_unsigned_lt_vec(mgr: SymbolicBDDManager, a_bits: Sequence[int], b_bits: Sequence[int]) -> int:
    _, cout = _bdd_ripple_add_sub(mgr, a_bits, b_bits, subtract=True)
    return mgr.not_(cout)


def _bdd_signed_or_unsigned_lt(
    mgr: SymbolicBDDManager,
    a_bits: Sequence[int],
    b_bits: Sequence[int],
    *,
    is_signed: bool,
) -> int:
    ult = _bdd_unsigned_lt_vec(mgr, a_bits, b_bits)
    if not is_signed:
        return ult
    sa = a_bits[-1]
    sb = b_bits[-1]
    a_neg_b_pos = mgr.and_(sa, mgr.not_(sb))
    same_sign = mgr.iff_(sa, sb)
    return mgr.or_(a_neg_b_pos, mgr.and_(same_sign, ult))


def _bdd_clamp_enum(mgr: SymbolicBDDManager, bits: Sequence[int], vtype: Any) -> tuple[int, ...]:
    if vtype.kind != "enum":
        return tuple(bits)
    k = int(vtype.width)
    w = len(bits)
    if k >= (1 << w):
        return tuple(bits)
    in_range = _bdd_unsigned_lt_const(mgr, bits, k)
    max_bits = [mgr.const((k - 1 >> i) & 1) for i in range(w)]
    return tuple(mgr.ite(in_range, b, mb) for b, mb in zip(bits, max_bits))


def compile_ir_to_symbolic_bdd(
    ir: Any,
    *,
    max_bdd_nodes: int = DEFAULT_MAX_BDD_NODES,
) -> SymbolicMachineBDD:
    """Bit-blast `TheiaProgramIR` into a shared `SymbolicBDDManager` with interleaved `(s, s_tilde, s_next)` ordering."""
    total_u_bits = sum(d.vtype.total_bits() for d in ir.input_decls)
    total_s_bits = sum(d.vtype.total_bits() for d in ir.state_decls)
    n_bdd_vars = total_u_bits + 3 * total_s_bits
    mgr = SymbolicBDDManager(n_bdd_vars, max_nodes=max_bdd_nodes)

    input_bit_vars: dict[str, tuple[int, ...]] = {}
    all_u: list[int] = []
    cur_u = 0
    valid_u_clauses: list[int] = []
    for d in ir.input_decls:
        w = d.vtype.total_bits()
        uvs = tuple(range(cur_u, cur_u + w))
        cur_u += w
        input_bit_vars[d.name] = uvs
        all_u.extend(uvs)
        u_bdds = [mgr.var(v) for v in uvs]
        if d.vtype.kind == "enum" and d.vtype.width < (1 << w):
            valid_u_clauses.append(_bdd_unsigned_lt_const(mgr, u_bdds, int(d.vtype.width)))
        elif d.vtype.kind == "array" and d.vtype.elem_type is not None and d.vtype.elem_type.kind == "enum":
            et = d.vtype.elem_type
            ew = et.total_bits()
            if et.width < (1 << ew):
                for idx in range(int(d.vtype.width)):
                    valid_u_clauses.append(_bdd_unsigned_lt_const(mgr, u_bdds[idx * ew : (idx + 1) * ew], int(et.width)))

    state_s_vars: dict[str, tuple[int, ...]] = {}
    state_stilde_vars: dict[str, tuple[int, ...]] = {}
    state_snext_vars: dict[str, tuple[int, ...]] = {}
    all_s: list[int] = []
    all_st: list[int] = []
    all_sn: list[int] = []
    valid_s_clauses: list[int] = []
    valid_st_clauses: list[int] = []
    init_clauses: list[int] = []

    base = total_u_bits
    for d in ir.state_decls:
        w = d.vtype.total_bits()
        svs = tuple(base + 3 * i for i in range(w))
        tvs = tuple(base + 3 * i + 1 for i in range(w))
        nvs = tuple(base + 3 * i + 2 for i in range(w))
        base += 3 * w
        state_s_vars[d.name] = svs
        state_stilde_vars[d.name] = tvs
        state_snext_vars[d.name] = nvs
        all_s.extend(svs)
        all_st.extend(tvs)
        all_sn.extend(nvs)

        s_bdds = [mgr.var(v) for v in svs]
        t_bdds = [mgr.var(v) for v in tvs]
        init_bits = d.vtype.to_bits(d.init_value)
        init_clauses.append(_bdd_eq_const_bits(mgr, s_bdds, init_bits))

        if d.vtype.kind == "enum" and d.vtype.width < (1 << w):
            valid_s_clauses.append(_bdd_unsigned_lt_const(mgr, s_bdds, int(d.vtype.width)))
            valid_st_clauses.append(_bdd_unsigned_lt_const(mgr, t_bdds, int(d.vtype.width)))
        elif d.vtype.kind == "array" and d.vtype.elem_type is not None and d.vtype.elem_type.kind == "enum":
            et = d.vtype.elem_type
            ew = et.total_bits()
            if et.width < (1 << ew):
                for idx in range(int(d.vtype.width)):
                    valid_s_clauses.append(_bdd_unsigned_lt_const(mgr, s_bdds[idx * ew : (idx + 1) * ew], int(et.width)))
                    valid_st_clauses.append(_bdd_unsigned_lt_const(mgr, t_bdds[idx * ew : (idx + 1) * ew], int(et.width)))

    # Evaluate every SSA statement into a tuple of ROBDD node IDs
    env_bits: dict[str, tuple[int, ...]] = {}
    env_types: dict[str, Any] = {}
    for d in ir.state_decls:
        env_bits[f"state.{d.name}"] = tuple(mgr.var(v) for v in state_s_vars[d.name])
        env_types[f"state.{d.name}"] = d.vtype
    for d in ir.input_decls:
        env_bits[f"input.{d.name}"] = tuple(mgr.var(v) for v in input_bit_vars[d.name])
        env_types[f"input.{d.name}"] = d.vtype

    def _resize(bits: Sequence[int], src_t: Any, dst_t: Any) -> tuple[int, ...]:
        w_dst = dst_t.total_bits()
        cur = list(bits)
        if len(cur) >= w_dst:
            out = tuple(cur[:w_dst])
        else:
            pad = cur[-1] if src_t.kind == "int" else mgr.FALSE
            out = tuple(cur + [pad] * (w_dst - len(cur)))
        return _bdd_clamp_enum(mgr, out, dst_t)

    for st in ir.stmts:
        op = st.op
        args = st.args
        vt = st.vtype
        if op == "const":
            res = tuple(mgr.const(bt) for bt in vt.to_bits(args[0]))
        elif op == "cast":
            res = _resize(env_bits[args[0]], env_types[args[0]], vt)
        elif op == "not":
            res = (mgr.not_(mgr.or_many(env_bits[args[0]])),)
        elif op == "bit_not":
            res = _bdd_clamp_enum(mgr, tuple(mgr.not_(b) for b in env_bits[args[0]]), vt)
        elif op == "and":
            res = (mgr.and_(mgr.or_many(env_bits[args[0]]), mgr.or_many(env_bits[args[1]])),)
        elif op == "or":
            res = (mgr.or_(mgr.or_many(env_bits[args[0]]), mgr.or_many(env_bits[args[1]])),)
        elif op == "bit_and":
            res = _bdd_clamp_enum(mgr, tuple(mgr.and_(a, b) for a, b in zip(env_bits[args[0]], env_bits[args[1]])), vt)
        elif op == "bit_or":
            res = _bdd_clamp_enum(mgr, tuple(mgr.or_(a, b) for a, b in zip(env_bits[args[0]], env_bits[args[1]])), vt)
        elif op == "bit_xor":
            res = _bdd_clamp_enum(mgr, tuple(mgr.xor_(a, b) for a, b in zip(env_bits[args[0]], env_bits[args[1]])), vt)
        elif op == "rshift_const":
            sh = int(args[1])
            sb = env_bits[args[0]]
            pad = sb[-1] if env_types[args[0]].kind == "int" else mgr.FALSE
            shifted = list(sb[sh:]) + [pad] * min(sh, len(sb))
            res = _bdd_clamp_enum(mgr, shifted, vt)
        elif op == "lshift_const":
            sh = int(args[1])
            sb = env_bits[args[0]]
            shifted = [mgr.FALSE] * min(sh, len(sb)) + list(sb[: max(0, len(sb) - sh)])
            res = _bdd_clamp_enum(mgr, shifted, vt)
        elif op == "add":
            s_out, _ = _bdd_ripple_add_sub(mgr, env_bits[args[0]], env_bits[args[1]], subtract=False)
            res = _bdd_clamp_enum(mgr, s_out, vt)
        elif op == "sub":
            s_out, _ = _bdd_ripple_add_sub(mgr, env_bits[args[0]], env_bits[args[1]], subtract=True)
            res = _bdd_clamp_enum(mgr, s_out, vt)
        elif op in ("eq", "ne"):
            eq_b = _bdd_eq_vec(mgr, env_bits[args[0]], env_bits[args[1]])
            res = (eq_b if op == "eq" else mgr.not_(eq_b),)
        elif op in ("lt", "le", "gt", "ge"):
            a_b = env_bits[args[0]]
            b_b = env_bits[args[1]]
            is_s = env_types[args[0]].kind == "int"
            if op == "lt":
                c_b = _bdd_signed_or_unsigned_lt(mgr, a_b, b_b, is_signed=is_s)
            elif op == "gt":
                c_b = _bdd_signed_or_unsigned_lt(mgr, b_b, a_b, is_signed=is_s)
            elif op == "le":
                c_b = mgr.not_(_bdd_signed_or_unsigned_lt(mgr, b_b, a_b, is_signed=is_s))
            else:
                c_b = mgr.not_(_bdd_signed_or_unsigned_lt(mgr, a_b, b_b, is_signed=is_s))
            res = (c_b,)
        elif op == "select":
            cond = mgr.or_many(env_bits[args[0]])
            res = _bdd_clamp_enum(
                mgr,
                tuple(mgr.ite(cond, tb, fb) for tb, fb in zip(env_bits[args[1]], env_bits[args[2]])),
                vt,
            )
        elif op == "array_get_const":
            arr_t = env_types[args[0]]
            ew = arr_t.elem_type.total_bits()
            idx = int(args[1])
            res = tuple(env_bits[args[0]][idx * ew : (idx + 1) * ew])
        elif op == "array_get":
            arr_t = env_types[args[0]]
            arr_len = int(arr_t.width)
            ew = arr_t.elem_type.total_bits()
            arr_b = env_bits[args[0]]
            idx_b = env_bits[args[1]]
            idx_t = env_types[args[1]]
            # Default clamp: if signed < 0 -> elem 0, else min(arr_len - 1, idx)
            acc_elem = tuple(arr_b[(arr_len - 1) * ew : arr_len * ew])
            for k_i in range(arr_len - 2, -1, -1):
                k_bits = idx_t.to_bits(k_i)
                is_k = _bdd_eq_const_bits(mgr, idx_b, k_bits)
                elem_k = arr_b[k_i * ew : (k_i + 1) * ew]
                acc_elem = tuple(mgr.ite(is_k, ek, ak) for ek, ak in zip(elem_k, acc_elem))
            if idx_t.kind == "int":
                is_neg = idx_b[-1]
                elem_0 = arr_b[0:ew]
                acc_elem = tuple(mgr.ite(is_neg, e0, ak) for e0, ak in zip(elem_0, acc_elem))
            res = acc_elem
        elif op == "array_set_const":
            arr_t = vt
            ew = arr_t.elem_type.total_bits()
            idx = int(args[1])
            arr_b = list(env_bits[args[0]])
            val_b = env_bits[args[2]]
            arr_b[idx * ew : (idx + 1) * ew] = list(val_b)
            res = tuple(arr_b)
        elif op == "array_set":
            arr_t = vt
            arr_len = int(arr_t.width)
            ew = arr_t.elem_type.total_bits()
            arr_b = env_bits[args[0]]
            idx_b = env_bits[args[1]]
            idx_t = env_types[args[1]]
            val_b = env_bits[args[2]]
            out_arr: list[int] = []
            for k_i in range(arr_len):
                is_k = _bdd_eq_const_bits(mgr, idx_b, idx_t.to_bits(k_i))
                old_slice = arr_b[k_i * ew : (k_i + 1) * ew]
                out_arr.extend(mgr.ite(is_k, nb, ob) for nb, ob in zip(val_b, old_slice))
            res = tuple(out_arr)
        else:
            theia_check(False, "BDD-UNKNOWN-SSA-OP", f"Unsupported SSA op in symbolic BDD compiler: {op}")
            res = ()

        env_bits[st.dst] = res
        env_types[st.dst] = vt

    next_state_bdds: dict[str, tuple[int, ...]] = {}
    for nm, ssa_nm in ir.next_state_map:
        decl = ir.state_by_name()[nm]
        next_state_bdds[nm] = _resize(env_bits[ssa_nm], env_types[ssa_nm], decl.vtype)

    output_bdds: dict[str, tuple[int, ...]] = {}
    for nm, ssa_nm in ir.output_map:
        decl = ir.output_by_name()[nm]
        output_bdds[nm] = _resize(env_bits[ssa_nm], env_types[ssa_nm], decl.vtype)

    return SymbolicMachineBDD(
        mgr=mgr,
        ir=ir,
        input_bit_vars=input_bit_vars,
        state_s_vars=state_s_vars,
        state_stilde_vars=state_stilde_vars,
        state_snext_vars=state_snext_vars,
        all_u_vars=tuple(all_u),
        all_s_vars=tuple(all_s),
        all_stilde_vars=tuple(all_st),
        all_snext_vars=tuple(all_sn),
        valid_u_bdd=mgr.and_many(valid_u_clauses),
        valid_s_bdd=mgr.and_many(valid_s_clauses),
        valid_stilde_bdd=mgr.and_many(valid_st_clauses),
        init_s_bdd=mgr.and_many(init_clauses),
        next_state_bdds=next_state_bdds,
        output_bdds=output_bdds,
    )


# =============================================================================
# 3. Symbolic Reachability (`R_inf`), Partition Refinement (`E_inf`) & Witness Extraction
# =============================================================================


def _decode_state_from_assignment(
    sym: SymbolicMachineBDD,
    asgn: Mapping[int, int],
    *,
    use_tilde: bool = False,
    defaults: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    vmap = sym.state_stilde_vars if use_tilde else sym.state_s_vars
    out: dict[str, Any] = {}
    for d in sym.ir.state_decls:
        if defaults is not None and d.name in defaults and all(v not in asgn for v in vmap[d.name]):
            out[d.name] = defaults[d.name]
            continue
        bits = [int(asgn.get(v, 0)) for v in vmap[d.name]]
        out[d.name] = d.vtype.from_bits(bits)
    return out


def _decode_input_from_assignment(sym: SymbolicMachineBDD, asgn: Mapping[int, int]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for d in sym.ir.input_decls:
        bits = [int(asgn.get(v, 0)) for v in sym.input_bit_vars[d.name]]
        out[d.name] = d.vtype.from_bits(bits)
    return out


def _encode_state_restrict_map(
    sym: SymbolicMachineBDD,
    state: Mapping[str, Any],
    *,
    use_tilde: bool = False,
    var_subset: Sequence[str] | None = None,
) -> dict[int, int]:
    vmap = sym.state_stilde_vars if use_tilde else sym.state_s_vars
    names = set(var_subset) if var_subset is not None else {d.name for d in sym.ir.state_decls}
    out: dict[int, int] = {}
    for d in sym.ir.state_decls:
        if d.name not in names:
            continue
        bits = d.vtype.to_bits(state.get(d.name, d.init_value))
        for bv, bt in zip(vmap[d.name], bits):
            out[bv] = int(bt)
    return out


def _symbolic_nonnegative_reachability(
    sym: SymbolicMachineBDD,
    cone_var_names: Sequence[str],
    *,
    const_map: Mapping[int, int] | None = None,
    alias_subst: Mapping[int, int] | None = None,
    max_steps: int = 1024,
) -> tuple[int, int, list[int], bool]:
    """Partitioned early-quantification symbolic frontier BDD reachability `R_inf` on `cone_var_names`.

    Returns `(reachable_bdd, steps_taken, r_layers, reachability_closed)` where
    `reachability_closed` is `True` iff the frontier hit exact fixpoint (`new_states == 0`).
    """
    mgr = sym.mgr
    cone_set = list(dict.fromkeys(cone_var_names))
    if not cone_set:
        return mgr.TRUE, 0, [mgr.TRUE], True

    # Prepare next-state BDDs restricted by known constants and clone aliases
    f_cone: list[tuple[int, int]] = []  # (snext_var, F_bdd)
    rename_sn_to_s: dict[int, int] = {}
    cone_s_vars: list[int] = []
    init_clauses: list[int] = []

    for nm in cone_set:
        d = sym.ir.state_by_name()[nm]
        init_bits = d.vtype.to_bits(d.init_value)
        for sv, snv, fb, ib in zip(sym.state_s_vars[nm], sym.state_snext_vars[nm], sym.next_state_bdds[nm], init_bits):
            fb_simp = mgr.restrict(fb, const_map) if const_map else fb
            if alias_subst:
                fb_simp = mgr.compose(fb_simp, alias_subst)
            f_cone.append((snv, fb_simp))
            rename_sn_to_s[snv] = sv
            cone_s_vars.append(sv)
            init_clauses.append(mgr.var(sv) if ib else mgr.not_(mgr.var(sv)))

    # Non-cone state variables (if any remain outside cone) are treated as universally valid free inputs
    cone_s_set = set(cone_s_vars)
    free_vars: set[int] = set(sym.all_u_vars)
    for _, fb in f_cone:
        for v in mgr.support(fb):
            if v not in cone_s_set:
                free_vars.add(v)

    # Precompute bit transition relations `T_j = (snext_j <-> F_j)` and Burch-Clarke-Long early quantification schedule
    part_rels: list[int] = []
    part_supports: list[set[int]] = []
    for snv, fb in f_cone:
        tj = mgr.iff_(mgr.var(snv), fb)
        part_rels.append(tj)
        part_supports.append((mgr.support(fb) & (cone_s_set | free_vars)))

    quant_all = cone_s_set | free_vars
    early_q_schedule: list[frozenset[int]] = []
    for j in range(len(part_rels)):
        later_used: set[int] = set()
        for k in range(j + 1, len(part_rels)):
            later_used |= part_supports[k]
        already_q: set[int] = set()
        for prev_q in early_q_schedule:
            already_q |= prev_q
        can_q = ((quant_all - later_used) - already_q)
        early_q_schedule.append(frozenset(can_q))

    r_init = mgr.and_many(init_clauses)
    valid_u = sym.valid_u_bdd
    reachable = r_init
    frontier = r_init
    r_layers: list[int] = [r_init]
    steps = 0
    reachability_closed = False

    for step_idx in range(int(max_steps)):
        if frontier == 0:
            reachability_closed = True
            break
        cur = mgr.and_(frontier, valid_u)
        for tj, qset in zip(part_rels, early_q_schedule):
            cur = mgr.and_(cur, tj)
            if qset:
                cur = mgr.exists(cur, qset)
        img_s = mgr.rename_vars(cur, rename_sn_to_s)
        new_states = mgr.and_(img_s, mgr.not_(reachable))
        if new_states == 0:
            reachability_closed = True
            break
        reachable = mgr.or_(reachable, new_states)
        r_layers.append(reachable)
        frontier = new_states
        steps = step_idx + 1

    return reachable, steps, r_layers, reachability_closed


def _symbolic_cone_reachability(
    sym: SymbolicMachineBDD,
    cone_var_names: Sequence[str],
    *,
    const_map: Mapping[int, int] | None = None,
    alias_subst: Mapping[int, int] | None = None,
    max_steps: int = 1024,
) -> tuple[int, int, list[int]]:
    """Backward-compatible 3-tuple wrapper around `_symbolic_nonnegative_reachability`."""
    reachable, steps, r_layers, _closed = _symbolic_nonnegative_reachability(
        sym,
        cone_var_names,
        const_map=const_map,
        alias_subst=alias_subst,
        max_steps=max_steps,
    )
    return reachable, steps, r_layers


def _reconstruct_symbolic_reaching_trace(
    sym: SymbolicMachineBDD,
    cone_var_names: Sequence[str],
    r_layers: Sequence[int],
    target_state: Mapping[str, Any],
    *,
    const_map: Mapping[int, int] | None = None,
    alias_subst: Mapping[int, int] | None = None,
) -> list[dict[str, Any]]:
    """Backward symbolic shortest reaching input sequence from `R_0` to `target_state` on `cone_var_names`."""
    mgr = sym.mgr
    if not cone_var_names or len(r_layers) <= 1:
        return []

    cone_s_vars = [v for nm in cone_var_names for v in sym.state_s_vars[nm]]
    f_map: list[tuple[str, int, int]] = []  # (decl_name, bit_idx, F_simp)
    for nm in cone_var_names:
        for bi, fb in enumerate(sym.next_state_bdds[nm]):
            fb_s = mgr.restrict(fb, const_map) if const_map else fb
            if alias_subst:
                fb_s = mgr.compose(fb_s, alias_subst)
            f_map.append((nm, bi, fb_s))

    # Find earliest layer `t` containing `target_state`
    cur_target = dict(target_state)
    t_layer = 0
    for idx_l, rl in enumerate(r_layers):
        t_rest = _encode_state_restrict_map(sym, cur_target, use_tilde=False, var_subset=cone_var_names)
        if mgr.restrict(rl, t_rest) == 1:
            t_layer = idx_l
            break
    if t_layer == 0:
        return []

    rev_inputs: list[dict[str, Any]] = []
    default_st = sym.ir.default_state()
    for step_t in range(t_layer, 0, -1):
        prev_r = r_layers[step_t - 1]
        hit_clauses = [prev_r, sym.valid_u_bdd]
        for nm, bi, fb_s in f_map:
            t_bits = sym.ir.state_by_name()[nm].vtype.to_bits(cur_target[nm])
            hit_clauses.append(fb_s if t_bits[bi] else mgr.not_(fb_s))
        pre_bdd = mgr.and_many(hit_clauses)
        asgn = mgr.sat_one(pre_bdd, [*cone_s_vars, *sym.all_u_vars])
        if asgn is None:
            break
        rev_inputs.append(_decode_input_from_assignment(sym, asgn))
        cur_target = _decode_state_from_assignment(sym, asgn, use_tilde=False, defaults=default_st)
    rev_inputs.reverse()
    return rev_inputs


def run_symbolic_bdd_quotient(
    ir: Any,
    *,
    max_bdd_nodes: int = DEFAULT_MAX_BDD_NODES,
    max_bisim_horizon: int = 1024,
    max_reach_steps: int = 1024,
    max_macro_classes_peel: int = 1024,
    allow_incomplete_on_node_budget: bool = False,
) -> dict[str, Any]:
    """Exact Symbolic ROBDD Quotient, Clone Merger & `sat_one` Shortest `leaking_witness` Engine.

    Soundness invariants enforced unconditionally across internal & exported packages:
      - Small-cone constant folding (Step A) and observable-cone constant/clone/unobservability
        elimination (Step D) are FORBIDDEN whenever symbolic reachability does not close
        (`reachability_closed == False`).
      - Backward Mealy support elimination (Step C) and reachable-unobservability elimination
        (Step D) are FORBIDDEN whenever the bisimulation tower does not stabilize
        (`refinement_stabilized == False`).
      - `bisim_classes_exact == True` and `certificate_status == "exact"` hold IFF
        `reachability_closed and refinement_stabilized and peel_complete`.
      - Step, horizon, or peel exhaustion returns `certificate_status == "bounded_incomplete"`
        with `0` false variable eliminations; ROBDD `max_bdd_nodes` exhaustion fails closed with
        `TheiaRefusal(BDD-NODE-BUDGET-EXCEEDED)` by default (or `bounded_incomplete` when
        `allow_incomplete_on_node_budget=True`).
    """
    total_declared_domain = 1
    for d in ir.state_decls:
        total_declared_domain *= d.vtype.domain_size()

    def _bounded_incomplete_fallback(reason: str, *, mgr_nodes: int = 0) -> dict[str, Any]:
        return {
            "backend": "symbolic_bdd",
            "eliminated_vars": {},
            "constant_overrides": {},
            "clone_aliases": {},
            "merged_clones": [],
            "n_bisim_classes": 0,
            "reachability_closed": False,
            "refinement_stabilized": False,
            "peel_complete": False,
            "bisim_classes_exact": False,
            "certificate_status": "bounded_incomplete",
            "budget_exhausted_reason": reason,
            "bisim_tower_depth": 0,
            "obs_cone_vars": [d.name for d in ir.state_decls],
            "obs_cone_reach_steps": 0,
            "obs_cone_reachable_states": 0,
            "total_declared_state_space": total_declared_domain,
            "symbolic_reachable_states": 0,
            "macro_representatives": [],
            "var_witnesses": {},
            "witness_reach_traces": {},
            "bdd_total_nodes": mgr_nodes,
            "e_inf_dag_nodes": 0,
            "r_obs_dag_nodes": 0,
        }

    try:
        sym = compile_ir_to_symbolic_bdd(ir, max_bdd_nodes=max_bdd_nodes)
    except TheiaRefusal as exc:
        if allow_incomplete_on_node_budget and REFUSAL_BDD_BUDGET_EXCEEDED in str(exc):
            return _bounded_incomplete_fallback(str(exc), mgr_nodes=int(max_bdd_nodes))
        raise

    mgr = sym.mgr
    u_qset = frozenset(sym.all_u_vars)
    s_to_stilde = {sv: tv for sv, tv in zip(sym.all_s_vars, sym.all_stilde_vars)}
    s_var_to_decl: dict[int, str] = {}
    st_var_to_decl: dict[int, str] = {}
    for d in ir.state_decls:
        for sv, tv in zip(sym.state_s_vars[d.name], sym.state_stilde_vars[d.name]):
            s_var_to_decl[sv] = d.name
            st_var_to_decl[tv] = d.name

    eliminated_vars: dict[str, str] = {}
    constant_overrides: dict[str, Any] = {}
    clone_aliases: dict[str, str] = {}
    merged_clones: list[dict[str, Any]] = []
    const_bit_assign_s: dict[int, int] = {}
    const_bit_assign_both: dict[int, int] = {}

    try:
        # ---- Step A: Small-cone symbolic constant detection (`<= 10` bit backward cones) ----
        dep_graph: dict[str, set[str]] = {}
        for d in ir.state_decls:
            deps: set[str] = set()
            for fb in sym.next_state_bdds[d.name]:
                for v in mgr.support(fb):
                    owner = s_var_to_decl.get(v)
                    if owner is not None:
                        deps.add(owner)
            dep_graph[d.name] = deps

        def _backward_cone(seeds: set[str]) -> list[str]:
            seen_c = set(seeds)
            stk = list(seeds)
            while stk:
                cur_nm = stk.pop()
                for p_nm in dep_graph.get(cur_nm, ()):
                    if p_nm not in seen_c:
                        seen_c.add(p_nm)
                        stk.append(p_nm)
            return [d.name for d in ir.state_decls if d.name in seen_c]

        for d in ir.state_decls:
            cone_d = _backward_cone({d.name})
            cone_bits = sum(ir.state_by_name()[nm].vtype.total_bits() for nm in cone_d)
            if cone_bits <= 10:
                r_small, _, _, r_small_closed = _symbolic_nonnegative_reachability(
                    sym, cone_d, max_steps=int(max_reach_steps)
                )
                if r_small_closed:
                    init_eq_d = _bdd_eq_const_bits(
                        mgr,
                        [mgr.var(v) for v in sym.state_s_vars[d.name]],
                        d.vtype.to_bits(d.init_value),
                    )
                    if mgr.and_(r_small, mgr.not_(init_eq_d)) == 0:
                        val_c = d.vtype.normalize_value(d.init_value)
                        constant_overrides[d.name] = val_c
                        eliminated_vars[d.name] = f"pass_3_1_constant_state_folded({val_c})"
                        for sv, tv, bt in zip(
                            sym.state_s_vars[d.name], sym.state_stilde_vars[d.name], d.vtype.to_bits(val_c)
                        ):
                            const_bit_assign_s[sv] = int(bt)
                            const_bit_assign_both[sv] = int(bt)
                            const_bit_assign_both[tv] = int(bt)

        # ---- Step B: 1-Step Inductive Symbolic Clone Folding (global over all valid (s, u)) ----
        alias_subst_s: dict[int, int] = {}
        alias_subst_both: dict[int, int] = {}
        active_after_a = [d for d in ir.state_decls if d.name not in eliminated_vars]
        for i_a in range(len(active_after_a)):
            da = active_after_a[i_a]
            if da.name in eliminated_vars:
                continue
            for i_b in range(i_a + 1, len(active_after_a)):
                db = active_after_a[i_b]
                if db.name in eliminated_vars or da.vtype != db.vtype:
                    continue
                if da.vtype.normalize_value(da.init_value) != db.vtype.normalize_value(db.init_value):
                    continue
                trial_subst = dict(alias_subst_s)
                for sv_a, sv_b in zip(sym.state_s_vars[da.name], sym.state_s_vars[db.name]):
                    trial_subst[sv_b] = mgr.var(sv_a)
                fa_s = [
                    mgr.compose(mgr.restrict(fb, const_bit_assign_s), trial_subst)
                    for fb in sym.next_state_bdds[da.name]
                ]
                fb_s = [
                    mgr.compose(mgr.restrict(fb, const_bit_assign_s), trial_subst)
                    for fb in sym.next_state_bdds[db.name]
                ]
                eq_next = _bdd_eq_vec(mgr, fa_s, fb_s)
                viol = mgr.and_(mgr.and_(sym.valid_s_bdd, sym.valid_u_bdd), mgr.not_(eq_next))
                if viol == 0:
                    clone_aliases[db.name] = da.name
                    eliminated_vars[db.name] = f"pass_3_3_clone_collapsed_to:{da.name}"
                    merged_clones.append(
                        {
                            "eliminated_var": db.name,
                            "canonical_var": da.name,
                            "n_cloned_column_pairs": da.vtype.total_bits(),
                        }
                    )
                    for sv_a, sv_b, tv_a, tv_b in zip(
                        sym.state_s_vars[da.name],
                        sym.state_s_vars[db.name],
                        sym.state_stilde_vars[da.name],
                        sym.state_stilde_vars[db.name],
                    ):
                        alias_subst_s[sv_b] = mgr.var(sv_a)
                        alias_subst_both[sv_b] = mgr.var(sv_a)
                        alias_subst_both[tv_b] = mgr.var(tv_a)

        # Prepare simplified `(F_s, F_stilde)` and `(O_s, O_stilde)` after Steps A & B
        f_s_map: dict[int, int] = {}
        f_st_map: dict[int, int] = {}
        for d in ir.state_decls:
            if d.name in eliminated_vars:
                continue
            for sv, tv, fb in zip(
                sym.state_s_vars[d.name], sym.state_stilde_vars[d.name], sym.next_state_bdds[d.name]
            ):
                fb_clean = mgr.restrict(fb, const_bit_assign_s) if const_bit_assign_s else fb
                if alias_subst_s:
                    fb_clean = mgr.compose(fb_clean, alias_subst_s)
                f_s_map[sv] = fb_clean
                f_st_map[tv] = mgr.rename_vars(fb_clean, s_to_stilde)

        both_next_subst: dict[int, int] = {**f_s_map, **f_st_map}

        # ---- Step C: Backward Symbolic Mealy Bisimulation Tower `E_0 = TRUE, E_1, ..., E_inf` ----
        out_eq_clauses: list[int] = []
        for od in ir.output_decls:
            for ob in sym.output_bdds[od.name]:
                ob_s = mgr.restrict(ob, const_bit_assign_s) if const_bit_assign_s else ob
                if alias_subst_s:
                    ob_s = mgr.compose(ob_s, alias_subst_s)
                ob_st = mgr.rename_vars(ob_s, s_to_stilde)
                out_eq_clauses.append(mgr.iff_(ob_s, ob_st))

        step1_out_eq_u = mgr.and_many(out_eq_clauses)
        e1 = mgr.forall(mgr.implies_(sym.valid_u_bdd, step1_out_eq_u), u_qset)
        e_tower: list[int] = [mgr.TRUE, e1]

        cur_e = e1
        refinement_stabilized = False
        for _ in range(1, int(max_bisim_horizon)):
            pulled = mgr.compose(cur_e, both_next_subst)
            all_u_next = mgr.forall(mgr.implies_(sym.valid_u_bdd, pulled), u_qset)
            nxt_e = mgr.and_(cur_e, all_u_next)
            if nxt_e == cur_e:
                refinement_stabilized = True
                break
            e_tower.append(nxt_e)
            cur_e = nxt_e
        e_inf = cur_e

        if refinement_stabilized:
            e_inf_support_decls = {
                s_var_to_decl[v] for v in mgr.support(e_inf) if v in s_var_to_decl
            } | {
                st_var_to_decl[v] for v in mgr.support(e_inf) if v in st_var_to_decl
            }
            for d in ir.state_decls:
                if d.name in eliminated_vars:
                    continue
                if d.name not in e_inf_support_decls:
                    syn_in_out = any(
                        any(s_var_to_decl.get(v) == d.name for v in mgr.support(ob))
                        for od in ir.output_decls
                        for ob in sym.output_bdds[od.name]
                    )
                    eliminated_vars[d.name] = (
                        "pass_3_1_differential_cosmetic_zombie_zero_observable_effect"
                        if (syn_in_out or dep_graph.get(d.name))
                        else "pass_3_1_syntactic_dead_cone_of_influence"
                    )

        # ---- Step D: Exact Symbolic Reachability `R_inf` on Surviving Observable Cone ----
        obs_seeds = {d.name for d in ir.state_decls if d.name not in eliminated_vars}
        obs_cone = [nm for nm in _backward_cone(obs_seeds) if nm not in eliminated_vars]
        r_obs, reach_steps, r_layers, reachability_closed = _symbolic_nonnegative_reachability(
            sym,
            obs_cone,
            const_map=const_bit_assign_s,
            alias_subst=alias_subst_s,
            max_steps=int(max_reach_steps),
        )
        r_obs_tilde = mgr.rename_vars(r_obs, s_to_stilde)

        if reachability_closed:
            for d in list(ir.state_decls):
                if d.name in eliminated_vars or d.name not in obs_cone:
                    continue
                init_eq_d = _bdd_eq_const_bits(
                    mgr,
                    [mgr.var(v) for v in sym.state_s_vars[d.name]],
                    d.vtype.to_bits(d.init_value),
                )
                if mgr.and_(r_obs, mgr.not_(init_eq_d)) == 0:
                    val_c = d.vtype.normalize_value(d.init_value)
                    constant_overrides[d.name] = val_c
                    eliminated_vars[d.name] = f"pass_3_1_constant_state_folded({val_c})"

            rem_obs = [d for d in ir.state_decls if d.name not in eliminated_vars and d.name in obs_cone]
            for i_a in range(len(rem_obs)):
                da = rem_obs[i_a]
                if da.name in eliminated_vars:
                    continue
                for i_b in range(i_a + 1, len(rem_obs)):
                    db = rem_obs[i_b]
                    if db.name in eliminated_vars or da.vtype != db.vtype:
                        continue
                    eq_ab = _bdd_eq_vec(
                        mgr,
                        [mgr.var(v) for v in sym.state_s_vars[da.name]],
                        [mgr.var(v) for v in sym.state_s_vars[db.name]],
                    )
                    if mgr.and_(r_obs, mgr.not_(eq_ab)) == 0:
                        clone_aliases[db.name] = da.name
                        eliminated_vars[db.name] = f"pass_3_3_clone_collapsed_to:{da.name}"
                        merged_clones.append(
                            {
                                "eliminated_var": db.name,
                                "canonical_var": da.name,
                                "n_cloned_column_pairs": da.vtype.total_bits(),
                            }
                        )
                        for sv_a, sv_b, tv_a, tv_b in zip(
                            sym.state_s_vars[da.name],
                            sym.state_s_vars[db.name],
                            sym.state_stilde_vars[da.name],
                            sym.state_stilde_vars[db.name],
                        ):
                            alias_subst_s[sv_b] = mgr.var(sv_a)
                            alias_subst_both[sv_b] = mgr.var(sv_a)
                            alias_subst_both[tv_b] = mgr.var(tv_a)

        surviving_decls = [d for d in ir.state_decls if d.name not in eliminated_vars]
        var_witnesses: dict[
            str, tuple[dict[str, Any], dict[str, Any], tuple[dict[str, Any], ...], int, str, Any, Any]
        ] = {}
        default_st = ir.default_state()

        for d in list(surviving_decls):
            other_eq_clauses: list[int] = []
            for od in surviving_decls:
                if od.name == d.name or od.name in eliminated_vars:
                    continue
                other_eq_clauses.append(
                    _bdd_eq_vec(
                        mgr,
                        [mgr.var(v) for v in sym.state_s_vars[od.name]],
                        [mgr.var(v) for v in sym.state_stilde_vars[od.name]],
                    )
                )
            diff_d = mgr.not_(
                _bdd_eq_vec(
                    mgr,
                    [mgr.var(v) for v in sym.state_s_vars[d.name]],
                    [mgr.var(v) for v in sym.state_stilde_vars[d.name]],
                )
            )
            pair_guard = mgr.and_many([r_obs, r_obs_tilde, diff_d, *other_eq_clauses])
            div_inf = mgr.and_(pair_guard, mgr.not_(e_inf))
            if div_inf == 0:
                if reachability_closed and refinement_stabilized:
                    eliminated_vars[d.name] = "pass_3_1_differential_cosmetic_zombie_zero_observable_effect"
                continue

            best_k = 1
            div_k_bdd = div_inf
            for k_idx in range(len(e_tower) - 1, 0, -1):
                cand = mgr.and_(mgr.and_(pair_guard, e_tower[k_idx - 1]), mgr.not_(e_tower[k_idx]))
                if cand != 0:
                    best_k = k_idx
                    div_k_bdd = cand
                    break

            cone_s_all = [v for nm in obs_cone for v in sym.state_s_vars[nm]]
            cone_st_all = [v for nm in obs_cone for v in sym.state_stilde_vars[nm]]
            asgn = mgr.sat_one(div_k_bdd, [*cone_s_all, *cone_st_all])
            theia_check(asgn is not None, "BDD-WITNESS-SAT-FAIL", f"Failed sat_one on non-zero witness BDD for {d.name}")
            asgn_d = asgn if asgn is not None else {}

            s1 = _decode_state_from_assignment(sym, asgn_d, use_tilde=False, defaults=default_st)
            s2 = _decode_state_from_assignment(sym, asgn_d, use_tilde=True, defaults=default_st)
            for c_nm, c_val in constant_overrides.items():
                s1[c_nm] = c_val
                s2[c_nm] = c_val
            for al_nm, tgt_nm in clone_aliases.items():
                s1[al_nm] = s1[tgt_nm]
                s2[al_nm] = s2[tgt_nm]

            from .program_ir import eval_program_ir_step

            cur1 = dict(s1)
            cur2 = dict(s2)
            ws_list: list[dict[str, Any]] = []
            div_pin = ir.output_decls[0].name
            out_v1: Any = 0
            out_v2: Any = 0

            for rem_k in range(best_k, 0, -1):
                if rem_k == 1:
                    target_bad_u = mgr.and_(sym.valid_u_bdd, mgr.not_(step1_out_eq_u))
                else:
                    pulled_prev = mgr.compose(e_tower[rem_k - 1], both_next_subst)
                    target_bad_u = mgr.and_(sym.valid_u_bdd, mgr.not_(pulled_prev))

                rest_map = {
                    **_encode_state_restrict_map(sym, cur1, use_tilde=False, var_subset=obs_cone),
                    **_encode_state_restrict_map(sym, cur2, use_tilde=True, var_subset=obs_cone),
                }
                u_cond = mgr.restrict(target_bad_u, rest_map)
                u_asgn = mgr.sat_one(u_cond, sym.all_u_vars)
                theia_check(
                    u_asgn is not None, "BDD-WITNESS-TRACE-FAIL", f"Failed input sat_one at step {rem_k} for {d.name}"
                )
                inp_step = _decode_input_from_assignment(sym, u_asgn if u_asgn is not None else {})
                ws_list.append(inp_step)
                n1, o1 = eval_program_ir_step(ir, cur1, inp_step)
                n2, o2 = eval_program_ir_step(ir, cur2, inp_step)
                if rem_k == 1:
                    for od in ir.output_decls:
                        if o1[od.name] != o2[od.name]:
                            div_pin = od.name
                            out_v1 = o1[od.name]
                            out_v2 = o2[od.name]
                            break
                cur1, cur2 = n1, n2

            var_witnesses[d.name] = (s1, s2, tuple(ws_list), best_k, div_pin, out_v1, out_v2)

        witness_reach_traces: dict[str, tuple[list[dict[str, Any]], list[dict[str, Any]]]] = {}
        for w_var, (ws1, ws2, *_rest) in var_witnesses.items():
            tr1 = _reconstruct_symbolic_reaching_trace(
                sym, obs_cone, r_layers, ws1, const_map=const_bit_assign_s, alias_subst=alias_subst_s
            )
            tr2 = _reconstruct_symbolic_reaching_trace(
                sym, obs_cone, r_layers, ws2, const_map=const_bit_assign_s, alias_subst=alias_subst_s
            )
            witness_reach_traces[w_var] = (tr1, tr2)

        # ---- Step E: Exact Symbolic Equivalence-Class Peeler (`rem = rem & ~E_inf(s, s_rep)`) ----
        rem_classes_bdd = r_obs
        macro_reps: list[dict[str, Any]] = []
        while rem_classes_bdd != 0 and len(macro_reps) < int(max_macro_classes_peel):
            rep_asgn = mgr.sat_one(rem_classes_bdd, [v for nm in obs_cone for v in sym.state_s_vars[nm]])
            if rep_asgn is None:
                break
            rep_state = _decode_state_from_assignment(sym, rep_asgn, use_tilde=False, defaults=default_st)
            for c_nm, c_val in constant_overrides.items():
                rep_state[c_nm] = c_val
            for al_nm, tgt_nm in clone_aliases.items():
                rep_state[al_nm] = rep_state[tgt_nm]
            macro_reps.append(rep_state)

            tilde_map = _encode_state_restrict_map(sym, rep_state, use_tilde=True, var_subset=obs_cone)
            eq_cls_bdd = mgr.restrict(e_inf, tilde_map)
            rem_classes_bdd = mgr.and_(rem_classes_bdd, mgr.not_(eq_cls_bdd))

        peel_complete = rem_classes_bdd == 0
        bisim_classes_exact = bool(reachability_closed and refinement_stabilized and peel_complete)
        certificate_status = "exact" if bisim_classes_exact else "bounded_incomplete"

        reasons: list[str] = []
        if not reachability_closed:
            reasons.append(f"max_reach_steps={max_reach_steps}")
        if not refinement_stabilized:
            reasons.append(f"max_bisim_horizon={max_bisim_horizon}")
        if not peel_complete:
            reasons.append(f"max_macro_classes_peel={max_macro_classes_peel}")

        cone_all_s_vars = [v for nm in obs_cone for v in sym.state_s_vars[nm]]
        obs_cone_reachable_count = mgr.sat_count(r_obs, cone_all_s_vars) if cone_all_s_vars else 1

        free_cosmetic_domain = 1
        for d in ir.state_decls:
            dom_d = d.vtype.domain_size()
            if d.name not in obs_cone and d.name not in constant_overrides and d.name not in clone_aliases:
                free_cosmetic_domain *= dom_d

        symbolic_raw_reachable_estimate = obs_cone_reachable_count * free_cosmetic_domain

        return {
            "backend": "symbolic_bdd",
            "eliminated_vars": eliminated_vars,
            "constant_overrides": constant_overrides,
            "clone_aliases": clone_aliases,
            "merged_clones": merged_clones,
            "n_bisim_classes": len(macro_reps),
            "reachability_closed": bool(reachability_closed),
            "refinement_stabilized": bool(refinement_stabilized),
            "peel_complete": bool(peel_complete),
            "bisim_classes_exact": bisim_classes_exact,
            "certificate_status": certificate_status,
            "budget_exhausted_reason": "; ".join(reasons) if reasons else None,
            "bisim_tower_depth": len(e_tower) - 1,
            "obs_cone_vars": obs_cone,
            "obs_cone_reach_steps": reach_steps,
            "obs_cone_reachable_states": obs_cone_reachable_count,
            "total_declared_state_space": total_declared_domain,
            "symbolic_reachable_states": symbolic_raw_reachable_estimate,
            "macro_representatives": macro_reps,
            "var_witnesses": var_witnesses,
            "witness_reach_traces": witness_reach_traces,
            "bdd_total_nodes": mgr.node_count,
            "e_inf_dag_nodes": mgr.dag_size(e_inf),
            "r_obs_dag_nodes": mgr.dag_size(r_obs),
        }
    except TheiaRefusal as exc:
        if allow_incomplete_on_node_budget and REFUSAL_BDD_BUDGET_EXCEEDED in str(exc):
            return _bounded_incomplete_fallback(str(exc), mgr_nodes=mgr.node_count)
        raise
