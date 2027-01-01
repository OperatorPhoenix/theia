"""theia_dynamics.core.program_ir -- Parser-Free Typed Bounded SSA Program Representation (`TheiaProgramIR`).

Shared intermediate representation decoupling symbolic ROBDD quotienting (`theia.core.quotient`)
from high-level front-end compilers (`theia_silicon.compiler`, hardware lifters, etc.).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from .schema import theia_check

REFUSAL_UNBOUNDED_TYPE: str = "PROG-UNBOUNDED-TYPE"
REFUSAL_UNBOUNDED_CONTROL: str = "PROG-UNBOUNDED-CONTROL"
REFUSAL_INVALID_SCHEMA: str = "PROG-INVALID-SCHEMA"
REFUSAL_TYPE_MISMATCH: str = "PROG-TYPE-MISMATCH"

# Static bounds for bounded state/input/output registers (up to 16-bit scalars and length-64 fixed arrays)
MAX_UINT_WIDTH: int = 16
MIN_INT_WIDTH: int = 2
MAX_INT_WIDTH: int = 16
MIN_ENUM_STATES: int = 2
MAX_ENUM_STATES: int = 16
MAX_ARRAY_LEN: int = 64
MAX_UNROLL_ITERS: int = 64


@dataclass(frozen=True)
class VarType:
    """Statically bounded source type supported by `TheiaProgramIR`."""

    kind: str  # "bool" | "uint" | "int" | "enum" | "array"
    width: int = 1  # bit width for bool/uint/int; cardinality K for enum; length L for array
    elem_type: VarType | None = None
    labels: tuple[str, ...] = ()

    def bit_width(self) -> int:
        return self.total_bits()

    def total_bits(self) -> int:
        if self.kind == "bool":
            return 1
        if self.kind in ("uint", "int"):
            return int(self.width)
        if self.kind == "enum":
            return max(1, (int(self.width) - 1).bit_length())
        if self.kind == "array":
            theia_check(self.elem_type is not None, REFUSAL_INVALID_SCHEMA, "FixedArray missing elem_type")
            et = self.elem_type
            return int(self.width) * et.total_bits() if et is not None else 0
        theia_check(False, REFUSAL_UNBOUNDED_TYPE, f"Unsupported type kind: {self.kind}")
        return 0

    def domain_size(self) -> int:
        if self.kind == "bool":
            return 2
        if self.kind in ("uint", "int"):
            return 1 << int(self.width)
        if self.kind == "enum":
            return int(self.width)
        if self.kind == "array":
            theia_check(self.elem_type is not None, REFUSAL_INVALID_SCHEMA, "FixedArray missing elem_type")
            et = self.elem_type
            return int(et.domain_size()) ** int(self.width) if et is not None else 0
        theia_check(False, REFUSAL_UNBOUNDED_TYPE, f"Unsupported type kind: {self.kind}")
        return 0

    def normalize_value(self, raw: Any) -> Any:
        if self.kind == "bool":
            return 1 if bool(raw) else 0
        if self.kind == "uint":
            mask = (1 << int(self.width)) - 1
            return int(raw) & mask
        if self.kind == "int":
            w = int(self.width)
            mask = (1 << w) - 1
            v = int(raw) & mask
            sign_bit = 1 << (w - 1)
            return v - (1 << w) if (v & sign_bit) else v
        if self.kind == "enum":
            v = int(raw)
            theia_check(0 <= v < int(self.width), REFUSAL_TYPE_MISMATCH, f"Enum value {v} outside 0..{self.width - 1}")
            return v
        if self.kind == "array":
            theia_check(self.elem_type is not None, REFUSAL_INVALID_SCHEMA, "FixedArray missing elem_type")
            et = self.elem_type
            theia_check(isinstance(raw, (list, tuple)), REFUSAL_TYPE_MISMATCH, f"FixedArray value must be sequence, got {type(raw).__name__}")
            theia_check(len(raw) == int(self.width), REFUSAL_TYPE_MISMATCH, f"FixedArray len {len(raw)} != {self.width}")
            return tuple(et.normalize_value(x) for x in raw) if et is not None else ()
        theia_check(False, REFUSAL_UNBOUNDED_TYPE, f"Unsupported type kind: {self.kind}")
        return 0

    def to_bits(self, raw: Any) -> tuple[int, ...]:
        val = self.normalize_value(raw)
        if self.kind == "bool":
            return (1 if val else 0,)
        if self.kind == "uint":
            return tuple((int(val) >> i) & 1 for i in range(int(self.width)))
        if self.kind == "int":
            mask = (1 << int(self.width)) - 1
            uval = int(val) & mask
            return tuple((uval >> i) & 1 for i in range(int(self.width)))
        if self.kind == "enum":
            bw = self.total_bits()
            return tuple((int(val) >> i) & 1 for i in range(bw))
        if self.kind == "array":
            et = self.elem_type
            theia_check(et is not None, REFUSAL_INVALID_SCHEMA, "FixedArray missing elem_type")
            out: list[int] = []
            for item in val:
                if et is not None:
                    out.extend(et.to_bits(item))
            return tuple(out)
        return ()

    def from_bits(self, bits: Sequence[int]) -> Any:
        if self.kind == "bool":
            return 1 if int(bits[0]) else 0
        if self.kind == "uint":
            acc = 0
            for i in range(int(self.width)):
                acc |= (1 if int(bits[i]) else 0) << i
            return acc
        if self.kind == "int":
            acc = 0
            for i in range(int(self.width)):
                acc |= (1 if int(bits[i]) else 0) << i
            return self.normalize_value(acc)
        if self.kind == "enum":
            acc = 0
            for i, b in enumerate(bits):
                acc |= (1 if int(b) else 0) << i
            return min(acc, int(self.width) - 1)
        if self.kind == "array":
            et = self.elem_type
            theia_check(et is not None, REFUSAL_INVALID_SCHEMA, "FixedArray missing elem_type")
            if et is None:
                return ()
            eb = et.total_bits()
            return tuple(et.from_bits(bits[i * eb : (i + 1) * eb]) for i in range(int(self.width)))
        return 0

    def to_json(self) -> dict[str, Any]:
        out: dict[str, Any] = {"kind": self.kind, "width": int(self.width), "total_bits": self.total_bits()}
        if self.elem_type is not None:
            out["elem_type"] = self.elem_type.to_json()
        if self.labels:
            out["labels"] = list(self.labels)
        return out


def bool_type() -> VarType:
    return VarType(kind="bool", width=1)


def uint_type(width: int) -> VarType:
    w = int(width)
    theia_check(1 <= w <= MAX_UINT_WIDTH, REFUSAL_UNBOUNDED_TYPE, f"UInt width must be in 1..{MAX_UINT_WIDTH}, got {w}")
    return VarType(kind="uint", width=w)


def int_type(width: int) -> VarType:
    w = int(width)
    theia_check(MIN_INT_WIDTH <= w <= MAX_INT_WIDTH, REFUSAL_UNBOUNDED_TYPE, f"Int width must be in {MIN_INT_WIDTH}..{MAX_INT_WIDTH}, got {w}")
    return VarType(kind="int", width=w)


def enum_type(k: int, labels: Sequence[str] = ()) -> VarType:
    kv = int(k)
    theia_check(MIN_ENUM_STATES <= kv <= MAX_ENUM_STATES, REFUSAL_UNBOUNDED_TYPE, f"Enum cardinality must be in {MIN_ENUM_STATES}..{MAX_ENUM_STATES}, got {kv}")
    return VarType(kind="enum", width=kv, labels=tuple(str(x) for x in labels))


def fixed_array_type(elem: VarType, length: int) -> VarType:
    lv = int(length)
    theia_check(1 <= lv <= MAX_ARRAY_LEN, REFUSAL_UNBOUNDED_TYPE, f"FixedArray length must be in 1..{MAX_ARRAY_LEN}, got {lv}")
    theia_check(elem.kind != "array", REFUSAL_UNBOUNDED_TYPE, "Nested FixedArray is not supported in v1")
    return VarType(kind="array", width=lv, elem_type=elem)


@dataclass(frozen=True)
class VarDecl:
    """Declared state, input, or output variable in `TheiaProgramIR`."""

    name: str
    vtype: VarType
    role: str  # "state" | "input" | "output"
    init_value: Any = 0

    def to_json(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "role": self.role,
            "type": self.vtype.to_json(),
            "init_value": list(self.init_value) if isinstance(self.init_value, tuple) else self.init_value,
        }


@dataclass(frozen=True)
class SSAStmt:
    """Single typed SSA assignment `dst = op(*args)` (pure, acyclic, statically bounded)."""

    dst: str
    vtype: VarType
    op: str
    args: tuple[Any, ...]

    def to_json(self) -> dict[str, Any]:
        return {
            "dst": self.dst,
            "type": self.vtype.to_json(),
            "op": self.op,
            "args": [list(a) if isinstance(a, tuple) else a for a in self.args],
        }


@dataclass(frozen=True)
class LoopKernelDescriptor:
    """Cost-annotated iterative arithmetic loop kernel eligible for Mode-B co-processor offload."""

    kernel_id: int
    kind: str  # "counted_add" | "euclid_gcd"
    trip_count: int
    width: int
    unroll_cost: int
    trigger_ssa: str
    arg0_ssa: str
    arg1_ssa: str
    arg2_ssa: str
    result_ssa: str
    result_aux_ssa: str | None
    unrolled_stmt_dsts: frozenset[str]
    program_slots: tuple[tuple[str, str, str], ...]

    def to_json(self) -> dict[str, Any]:
        return {
            "kernel_id": self.kernel_id,
            "kind": self.kind,
            "trip_count": self.trip_count,
            "width": self.width,
            "unroll_cost": self.unroll_cost,
            "trigger_ssa": self.trigger_ssa,
            "arg0_ssa": self.arg0_ssa,
            "arg1_ssa": self.arg1_ssa,
            "arg2_ssa": self.arg2_ssa,
            "result_ssa": self.result_ssa,
            "result_aux_ssa": self.result_aux_ssa,
            "n_unrolled_stmts": len(self.unrolled_stmt_dsts),
            "program_slots": [list(s) for s in self.program_slots],
        }


@dataclass(frozen=True)
class TheiaProgramIR:
    """Canonical fail-closed SSA intermediate representation of a bounded step program."""

    name: str
    source_sha256: str
    state_decls: tuple[VarDecl, ...]
    input_decls: tuple[VarDecl, ...]
    output_decls: tuple[VarDecl, ...]
    stmts: tuple[SSAStmt, ...]
    next_state_map: tuple[tuple[str, str], ...]
    output_map: tuple[tuple[str, str], ...]
    loop_kernels: tuple[LoopKernelDescriptor, ...] = ()

    def state_by_name(self) -> dict[str, VarDecl]:
        return {d.name: d for d in self.state_decls}

    def input_by_name(self) -> dict[str, VarDecl]:
        return {d.name: d for d in self.input_decls}

    def output_by_name(self) -> dict[str, VarDecl]:
        return {d.name: d for d in self.output_decls}

    def default_state(self) -> dict[str, Any]:
        return {d.name: d.vtype.normalize_value(d.init_value) for d in self.state_decls}

    def default_inputs(self) -> dict[str, Any]:
        return {d.name: d.vtype.normalize_value(d.init_value) for d in self.input_decls}

    def to_json(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "source_sha256": self.source_sha256,
            "state_decls": [d.to_json() for d in self.state_decls],
            "input_decls": [d.to_json() for d in self.input_decls],
            "output_decls": [d.to_json() for d in self.output_decls],
            "n_ssa_stmts": len(self.stmts),
            "next_state_map": dict(self.next_state_map),
            "output_map": dict(self.output_map),
            "loop_kernels": [k.to_json() for k in self.loop_kernels],
        }


def eval_program_ir_step(
    ir: TheiaProgramIR,
    state: Mapping[str, Any],
    inputs: Mapping[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Exact deterministic Python reference semantics for one frame of `TheiaProgramIR`."""
    vals: dict[str, Any] = {}
    for d in ir.state_decls:
        vals[f"state.{d.name}"] = d.vtype.normalize_value(state.get(d.name, d.init_value))
    for d in ir.input_decls:
        vals[f"input.{d.name}"] = d.vtype.normalize_value(inputs.get(d.name, d.init_value))

    for st in ir.stmts:
        op = st.op
        args = st.args
        vt = st.vtype
        if op == "const":
            res = vt.normalize_value(args[0])
        elif op == "cast":
            res = vt.normalize_value(vals[args[0]])
        elif op == "not":
            res = 0 if vals[args[0]] else 1
        elif op == "bit_not":
            res = vt.normalize_value(~int(vals[args[0]]))
        elif op == "and":
            res = 1 if (vals[args[0]] and vals[args[1]]) else 0
        elif op == "or":
            res = 1 if (vals[args[0]] or vals[args[1]]) else 0
        elif op == "add":
            res = vt.normalize_value(int(vals[args[0]]) + int(vals[args[1]]))
        elif op == "sub":
            res = vt.normalize_value(int(vals[args[0]]) - int(vals[args[1]]))
        elif op == "bit_and":
            res = vt.normalize_value(int(vals[args[0]]) & int(vals[args[1]]))
        elif op == "bit_or":
            res = vt.normalize_value(int(vals[args[0]]) | int(vals[args[1]]))
        elif op == "bit_xor":
            res = vt.normalize_value(int(vals[args[0]]) ^ int(vals[args[1]]))
        elif op == "rshift_const":
            res = vt.normalize_value(int(vals[args[0]]) >> int(args[1]))
        elif op == "lshift_const":
            res = vt.normalize_value(int(vals[args[0]]) << int(args[1]))
        elif op == "eq":
            res = 1 if vals[args[0]] == vals[args[1]] else 0
        elif op == "ne":
            res = 1 if vals[args[0]] != vals[args[1]] else 0
        elif op == "lt":
            res = 1 if int(vals[args[0]]) < int(vals[args[1]]) else 0
        elif op == "le":
            res = 1 if int(vals[args[0]]) <= int(vals[args[1]]) else 0
        elif op == "gt":
            res = 1 if int(vals[args[0]]) > int(vals[args[1]]) else 0
        elif op == "ge":
            res = 1 if int(vals[args[0]]) >= int(vals[args[1]]) else 0
        elif op == "select":
            res = vt.normalize_value(vals[args[1]] if vals[args[0]] else vals[args[2]])
        elif op == "array_get_const":
            arr = vals[args[0]]
            res = vt.normalize_value(arr[int(args[1])])
        elif op == "array_get":
            arr = vals[args[0]]
            idx = max(0, min(len(arr) - 1, int(vals[args[1]])))
            res = vt.normalize_value(arr[idx])
        elif op == "array_set_const":
            arr = list(vals[args[0]])
            arr[int(args[1])] = vals[args[2]]
            res = vt.normalize_value(tuple(arr))
        elif op == "array_set":
            arr = list(vals[args[0]])
            idx = int(vals[args[1]])
            if 0 <= idx < len(arr):
                arr[idx] = vals[args[2]]
            res = vt.normalize_value(tuple(arr))
        else:
            theia_check(False, REFUSAL_INVALID_SCHEMA, f"Unknown SSA op '{op}'")
            res = 0
        vals[st.dst] = res

    nxt_state = {nm: ir.state_by_name()[nm].vtype.normalize_value(vals[ssa_n]) for nm, ssa_n in ir.next_state_map}
    outputs = {nm: ir.output_by_name()[nm].vtype.normalize_value(vals[ssa_n]) for nm, ssa_n in ir.output_map}
    return nxt_state, outputs
