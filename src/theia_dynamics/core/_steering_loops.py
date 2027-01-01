"""theia_dynamics.core._steering_loops -- Domain-Blind `O(1)` Pathological-Loop Detector & Mitigator (`L1..L6`).

Provides a pure-Python + NumPy, `-B -O`-safe (`0` bare `assert`s) pathological-loop detection
and somatic mitigation engine for arbitrary state/action streams in `O(1)` amortized per step:
  - `L1_FIXED_POINT_GRIND`
  - `L2_SHORT_PERIOD_CYCLE`
  - `L3_BOUNDED_ATTRACTOR_TRAP`
  - `L4_ACTION_MONOCULTURE_STALL`
  - `L5_UNPRODUCTIVE_OVERLAY_TRAP`
  - `L6_ZERO_PROGRESS_REVISIT_FARM`
"""
from __future__ import annotations

from collections import deque
from dataclasses import asdict, dataclass
import hashlib
import json
import time
from typing import Any, Mapping, Sequence

import numpy as np

from .schema import theia_check

THEIA_FLAG_PATHOLOGICAL_LOOP_TRAP: int = 1 << 10


LOOP_MITIGATOR_SCHEMA_VERSION: str = "theia_loop_mitigator_v1"


LOOP_L1_FIXED_POINT: str = "L1_FIXED_POINT_GRIND"


LOOP_L2_SHORT_CYCLE: str = "L2_SHORT_PERIOD_CYCLE"


LOOP_L3_ATTRACTOR: str = "L3_BOUNDED_ATTRACTOR_TRAP"


LOOP_L4_ACTION_MONO: str = "L4_ACTION_MONOCULTURE_STALL"


LOOP_L5_OVERLAY: str = "L5_UNPRODUCTIVE_OVERLAY_TRAP"


LOOP_L6_REVISIT_FARM: str = "L6_ZERO_PROGRESS_REVISIT_FARM"


ALL_LOOP_CLASSES: tuple[str, ...] = (
    LOOP_L1_FIXED_POINT,
    LOOP_L2_SHORT_CYCLE,
    LOOP_L3_ATTRACTOR,
    LOOP_L4_ACTION_MONO,
    LOOP_L5_OVERLAY,
    LOOP_L6_REVISIT_FARM,
)


def _canon_key(val: Any) -> str:
    """Convert any hashable key (`int`, `str`, `tuple`, etc.) into a compact JSON-safe string token."""
    if val is None:
        return "none"
    if isinstance(val, str):
        return f"s:{val}"
    if isinstance(val, (int, np.integer)):
        return f"i:{int(val)}"
    if isinstance(val, (tuple, list)):
        return "t:(" + ",".join(_canon_key(x) for x in val) + ")"
    if isinstance(val, float):
        return f"f:{val:.6f}"
    return f"r:{val!r}"


def _normalize_progress(val: Any) -> Any:
    """Convert progress_key into JSON-safe nested list/primitive representation for exact comparison."""
    if val is None:
        return None
    if isinstance(val, (bool, int, np.integer)):
        return int(val)
    if isinstance(val, (float, np.floating)):
        return float(val)
    if isinstance(val, str):
        return val
    if isinstance(val, (tuple, list)):
        return [_normalize_progress(x) for x in val]
    return str(val)


def _progress_is_greater(cur: Any, best: Any) -> bool:
    """Return True iff `cur` strictly advances past `best` (monotone lexicographic tuple/scalar compare)."""
    if cur is None:
        return False
    if best is None:
        return True
    try:
        return bool(cur > best)
    except TypeError:
        return bool(cur != best)


@dataclass(frozen=True)
class LoopMitigatorConfig:
    """Configuration for `PathologicalLoopMitigator` with tuned presets per world regime."""

    l1_min_streak: int = 4
    l1_frame_min_streak: int = 8
    l2_max_period: int = 24
    l2_min_cycles: int = 2
    l3_window: int = 24
    l3_max_unique: int = 4
    l4_window: int = 16
    l4_top_share: float = 0.85
    l4_alt_min_share: float = 0.40
    l4_suppress_on_frame_change: bool = False
    l4_suppress_on_new_state: bool = False
    l5_min_streak: int = 1
    l5_reentry_streak_boost: int = 3
    l6_min_revisits: int = 2
    l6_min_no_progress_steps: int = 2
    l6_stick_min_revisits: int = 4
    max_seen_states: int = 4096
    max_overlay_reentries: int = 1024
    reset_seen_on_progress: bool = True
    base_loss_stick: float = 0.12
    l5_base_loss_stick: float = 0.22
    l6_base_loss_stick: float = 0.10
    escalate_alpha: float = 0.25
    max_loss_stick: float = 0.85
    waveform: str = "tonic"  # "tonic" | "phasic_pulse" | "sawtooth"
    pulse_period: int = 0
    pulse_duty: float = 0.5
    telemetry_trap_frac_thr: float = 0.60
    sustained_min_steps: int = 12

    @classmethod
    def for_persistent_world(cls) -> "LoopMitigatorConfig":
        """Preset for persistent open worlds (e.g., persistent open-world environments): stronger corner-wedge escalation up to `0.90`."""
        return cls(
            l1_min_streak=4,
            l1_frame_min_streak=8,
            l2_max_period=24,
            l2_min_cycles=2,
            l3_window=28,
            l3_max_unique=8,
            l4_window=16,
            l4_top_share=0.85,
            l4_alt_min_share=0.40,
            l4_suppress_on_frame_change=False,
            l4_suppress_on_new_state=True,
            l5_min_streak=1,
            l5_reentry_streak_boost=3,
            l6_min_revisits=2,
            l6_min_no_progress_steps=2,
            l6_stick_min_revisits=4,
            base_loss_stick=0.14,
            l5_base_loss_stick=0.26,
            l6_base_loss_stick=0.12,
            escalate_alpha=0.25,
            max_loss_stick=0.90,
            telemetry_trap_frac_thr=0.60,
            sustained_min_steps=12,
        )

    @classmethod
    def for_turn_based(cls) -> "LoopMitigatorConfig":
        """Preset for turn-based puzzle/arcade worlds (ARC-3, MiniGrid, PuzzleScript, Skill Gym)."""
        return cls(
            l1_min_streak=4,
            l1_frame_min_streak=8,
            l2_max_period=24,
            l2_min_cycles=2,
            l3_window=24,
            l3_max_unique=4,
            l4_window=16,
            l4_top_share=0.85,
            l4_alt_min_share=0.40,
            l4_suppress_on_frame_change=False,
            l4_suppress_on_new_state=False,
            l5_min_streak=1,
            l5_reentry_streak_boost=3,
            l6_min_revisits=2,
            l6_min_no_progress_steps=2,
            l6_stick_min_revisits=4,
            base_loss_stick=0.12,
            l5_base_loss_stick=0.22,
            l6_base_loss_stick=0.10,
            escalate_alpha=0.25,
            max_loss_stick=0.65,
            telemetry_trap_frac_thr=0.60,
            sustained_min_steps=12,
        )

    @classmethod
    def for_realtime(cls) -> "LoopMitigatorConfig":
        """Preset for realtime continuous worlds (Atari 2600, Crafter): suppresses L4 when screen changes."""
        return cls(
            l1_min_streak=10,
            l1_frame_min_streak=12,
            l2_max_period=24,
            l2_min_cycles=2,
            l3_window=32,
            l3_max_unique=4,
            l4_window=28,
            l4_top_share=0.90,
            l4_alt_min_share=0.42,
            l4_suppress_on_frame_change=True,
            l5_min_streak=2,
            l5_reentry_streak_boost=3,
            l6_min_revisits=3,
            l6_min_no_progress_steps=4,
            l6_stick_min_revisits=6,
            base_loss_stick=0.10,
            l5_base_loss_stick=0.20,
            l6_base_loss_stick=0.08,
            escalate_alpha=0.20,
            max_loss_stick=0.45,
            telemetry_trap_frac_thr=0.60,
            sustained_min_steps=16,
        )


@dataclass(frozen=True)
class LoopMitigationOutput:
    """Per-step world-blind loop detection & somatic mitigation verdict."""

    active_loops: tuple[str, ...]
    primary_loop: str
    context: str
    loop_period: int
    active_loop_streak: int
    loss_stick: float
    pay_scale: float
    in_pathological_loop: bool
    progressed: bool
    breakout_relief: bool
    exempt: bool
    theia_flags: int
    loop_heat: float = 0.0

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["active_loops"] = list(self.active_loops)
        d["theia_flags"] = int(self.theia_flags)
        d["loop_heat"] = float(self.loop_heat)
        return d


@dataclass(frozen=True)
class LoopDiagnosticSummary:
    """Episode / Day diagnostic summary emitted into `summarize()`, `theia_telemetry_v1` & `live_hud`."""

    schema: str
    total_steps: int
    exempt_steps: int
    total_loop_steps: int
    loop_fraction: float
    active_loop_streak: int
    max_loop_streak: int
    active_loops: tuple[str, ...]
    in_pathological_loop: bool
    sustained_loop_trap: bool
    counts_by_class: dict[str, int]
    dominant_loop_class: str
    n_breakouts: int
    n_carrots_suppressed: int
    cumulative_loss_stick: float
    contexts: tuple[str, ...]
    theia_flags: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "total_steps": int(self.total_steps),
            "exempt_steps": int(self.exempt_steps),
            "total_loop_steps": int(self.total_loop_steps),
            "loop_fraction": float(self.loop_fraction),
            "active_loop_streak": int(self.active_loop_streak),
            "max_loop_streak": int(self.max_loop_streak),
            "active_loops": list(self.active_loops),
            "in_pathological_loop": bool(self.in_pathological_loop),
            "sustained_loop_trap": bool(self.sustained_loop_trap),
            "counts_by_class": dict(self.counts_by_class),
            "dominant_loop_class": str(self.dominant_loop_class),
            "n_breakouts": int(self.n_breakouts),
            "n_carrots_suppressed": int(self.n_carrots_suppressed),
            "cumulative_loss_stick": float(self.cumulative_loss_stick),
            "contexts": list(self.contexts),
            "theia_flags": int(self.theia_flags),
        }


class _ContextState:
    """Independent per-context rolling windows, cycle ring, visit heat & overlay re-entry tracker."""

    __slots__ = (
        "ctx_step",
        "steps_since_progress",
        "prev_state_key",
        "prev_frame_hash",
        "same_state_streak",
        "same_frame_streak",
        "cycle_match_steps",
        "cycle_period",
        "overlay_streak",
        "was_in_overlay",
        "active_overlay_key",
        "active_loop_streak",
        "was_in_loop",
        "ring_buf",
        "ring_cap",
        "ring_len",
        "ring_head",
        "last_pos",
        "window_ring",
        "window_counts",
        "action_ring",
        "action_counts",
        "seen_states",
        "overlay_reentries",
    )

    def __init__(self, cfg: LoopMitigatorConfig) -> None:
        self.ring_cap: int = max(4, 2 * int(cfg.l2_max_period))
        self.ring_buf: list[str] = [""] * self.ring_cap
        self.ring_len: int = 0
        self.ring_head: int = 0
        self.ctx_step: int = 0
        self.steps_since_progress: int = 0
        self.prev_state_key: str | None = None
        self.prev_frame_hash: int | None = None
        self.same_state_streak: int = 0
        self.same_frame_streak: int = 0
        self.cycle_match_steps: int = 0
        self.cycle_period: int = 0
        self.overlay_streak: int = 0
        self.was_in_overlay: bool = False
        self.active_overlay_key: str = ""
        self.active_loop_streak: int = 0
        self.was_in_loop: bool = False
        self.last_pos: dict[str, int] = {}
        self.window_ring: deque[str] = deque()
        self.window_counts: dict[str, int] = {}
        self.action_ring: deque[str] = deque()
        self.action_counts: dict[str, int] = {}
        self.seen_states: dict[str, int] = {}
        self.overlay_reentries: dict[str, int] = {}

    def ring_push(self, key: str) -> None:
        self.ring_buf[self.ring_head] = key
        self.ring_head = (self.ring_head + 1) % self.ring_cap
        if self.ring_len < self.ring_cap:
            self.ring_len += 1

    def ring_back(self, back_offset: int) -> str:
        """Return element `back_offset` positions behind the newest entry (`0` = newest)."""
        idx = (self.ring_head - 1 - back_offset) % self.ring_cap
        return self.ring_buf[idx]

    def reset_on_progress(self, *, reset_seen: bool) -> None:
        self.steps_since_progress = 0
        self.same_state_streak = 0
        self.same_frame_streak = 0
        self.cycle_match_steps = 0
        self.cycle_period = 0
        self.overlay_streak = 0
        self.was_in_overlay = False
        self.active_overlay_key = ""
        self.active_loop_streak = 0
        self.was_in_loop = False
        self.ring_len = 0
        self.ring_head = 0
        self.last_pos.clear()
        self.window_ring.clear()
        self.window_counts.clear()
        self.action_ring.clear()
        self.action_counts.clear()
        if reset_seen:
            self.seen_states.clear()
            self.overlay_reentries.clear()

    def export_dict(self) -> dict[str, Any]:
        # Export ring elements in chronological oldest -> newest order
        ring_items = [self.ring_back(self.ring_len - 1 - k) for k in range(self.ring_len)]
        return {
            "ctx_step": self.ctx_step,
            "steps_since_progress": self.steps_since_progress,
            "prev_state_key": self.prev_state_key,
            "prev_frame_hash": self.prev_frame_hash,
            "same_state_streak": self.same_state_streak,
            "same_frame_streak": self.same_frame_streak,
            "cycle_match_steps": self.cycle_match_steps,
            "cycle_period": self.cycle_period,
            "overlay_streak": self.overlay_streak,
            "was_in_overlay": self.was_in_overlay,
            "active_overlay_key": self.active_overlay_key,
            "active_loop_streak": self.active_loop_streak,
            "was_in_loop": self.was_in_loop,
            "ring_items": ring_items,
            "last_pos": dict(self.last_pos),
            "window_ring": list(self.window_ring),
            "action_ring": list(self.action_ring),
            "seen_states": dict(self.seen_states),
            "overlay_reentries": dict(self.overlay_reentries),
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any], cfg: LoopMitigatorConfig) -> "_ContextState":
        st = cls(cfg)
        st.ctx_step = int(data.get("ctx_step", 0))
        st.steps_since_progress = int(data.get("steps_since_progress", 0))
        psk = data.get("prev_state_key")
        st.prev_state_key = None if psk is None else str(psk)
        pfh = data.get("prev_frame_hash")
        st.prev_frame_hash = None if pfh is None else int(pfh)
        st.same_state_streak = int(data.get("same_state_streak", 0))
        st.same_frame_streak = int(data.get("same_frame_streak", 0))
        st.cycle_match_steps = int(data.get("cycle_match_steps", 0))
        st.cycle_period = int(data.get("cycle_period", 0))
        st.overlay_streak = int(data.get("overlay_streak", 0))
        st.was_in_overlay = bool(data.get("was_in_overlay", False))
        st.active_overlay_key = str(data.get("active_overlay_key", ""))
        st.active_loop_streak = int(data.get("active_loop_streak", 0))
        st.was_in_loop = bool(data.get("was_in_loop", False))

        for item in data.get("ring_items", ()):
            st.ring_push(str(item))
        st.last_pos = {str(k): int(v) for k, v in data.get("last_pos", {}).items()}

        w_cap = max(1, int(cfg.l3_window))
        for item in list(data.get("window_ring", ()))[-w_cap:]:
            s_it = str(item)
            st.window_ring.append(s_it)
            st.window_counts[s_it] = st.window_counts.get(s_it, 0) + 1

        a_cap = max(1, int(cfg.l4_window))
        for item in list(data.get("action_ring", ()))[-a_cap:]:
            a_it = str(item)
            st.action_ring.append(a_it)
            st.action_counts[a_it] = st.action_counts.get(a_it, 0) + 1

        st.seen_states = {str(k): int(v) for k, v in data.get("seen_states", {}).items()}
        st.overlay_reentries = {str(k): int(v) for k, v in data.get("overlay_reentries", {}).items()}
        return st


class PathologicalLoopMitigator:
    """World-blind `O(1)`-amortized pathological-loop detector & somatic mitigator across `L1..L6`."""

    def __init__(self, config: LoopMitigatorConfig | None = None) -> None:
        self.cfg: LoopMitigatorConfig = config or LoopMitigatorConfig.for_turn_based()
        theia_check(self.cfg.l1_min_streak >= 1, "LOOP-CFG-L1", "l1_min_streak must be >= 1")
        theia_check(self.cfg.l2_max_period >= 2, "LOOP-CFG-L2", "l2_max_period must be >= 2")
        theia_check(self.cfg.l3_window >= 4, "LOOP-CFG-L3", "l3_window must be >= 4")
        theia_check(self.cfg.l4_window >= 4, "LOOP-CFG-L4", "l4_window must be >= 4")
        theia_check(0.0 <= self.cfg.base_loss_stick <= self.cfg.max_loss_stick <= 1.50, "LOOP-CFG-STICK", "Invalid stick bounds")
        theia_check(
            self.cfg.waveform in ("tonic", "phasic_pulse", "sawtooth"),
            "LOOP-CFG-WAVEFORM",
            f"Invalid waveform: {self.cfg.waveform!r}",
        )
        theia_check(int(self.cfg.pulse_period) >= 0, "LOOP-CFG-PERIOD", "pulse_period must be >= 0")
        theia_check(0.0 < float(self.cfg.pulse_duty) <= 1.0, "LOOP-CFG-DUTY", "pulse_duty must be in (0, 1]")
        self._contexts: dict[str, _ContextState] = {}
        self._best_progress: Any = None
        self._progress_sig: str = "none"
        self._total_steps: int = 0
        self._exempt_steps: int = 0
        self._total_loop_steps: int = 0
        self._max_loop_streak: int = 0
        self._last_active_loops: tuple[str, ...] = ()
        self._last_active_streak: int = 0
        self._last_context: str = "default"
        self._progress_events: int = 0
        self._counts_by_class: dict[str, int] = {c: 0 for c in ALL_LOOP_CLASSES}
        self._n_breakouts: int = 0
        self._n_carrots_suppressed: int = 0
        self._cumulative_loss_stick: float = 0.0
        self.last_loop_heat: float = 0.0

    def reset(self) -> None:
        """Reset all per-context rings, visit heat, and summary counters deterministically."""
        self._contexts.clear()
        self._best_progress = None
        self._progress_sig = "none"
        self._total_steps = 0
        self._exempt_steps = 0
        self._total_loop_steps = 0
        self._max_loop_streak = 0
        self._last_active_loops = ()
        self._last_active_streak = 0
        self._last_context = "default"
        self._progress_events = 0
        self._counts_by_class = {c: 0 for c in ALL_LOOP_CLASSES}
        self._n_breakouts = 0
        self._n_carrots_suppressed = 0
        self._cumulative_loss_stick = 0.0
        self.last_loop_heat = 0.0

    def _get_ctx(self, name: str) -> _ContextState:
        st = self._contexts.get(name)
        if st is None:
            st = _ContextState(self.cfg)
            self._contexts[name] = st
        return st

    def _smooth_stick(self, base: float, eff_streak: int) -> float:
        if eff_streak <= 0:
            return 0.0
        mx = float(self.cfg.max_loss_stick)
        b = min(mx, max(0.0, float(base)))
        alpha = max(0.0, float(self.cfg.escalate_alpha))
        if eff_streak <= 1 or alpha <= 0.0:
            return b
        frac = 1.0 - (1.0 / (1.0 + alpha * float(eff_streak - 1)))
        return min(mx, b + (mx - b) * frac)

    def _modulate_waveform(self, base: float, raw_stick: float, eff_streak: int) -> float:
        """Apply optional `waveform` (`tonic` | `phasic_pulse` | `sawtooth`) modulation over `pulse_period`."""
        wf = self.cfg.waveform
        period = int(self.cfg.pulse_period)
        if raw_stick <= 0.0 or wf == "tonic" or period <= 0:
            return raw_stick
        phase = max(0, int(eff_streak) - 1) % period
        if wf == "phasic_pulse":
            duty = min(1.0, max(1e-6, float(self.cfg.pulse_duty)))
            on_ticks = max(1, int(round(duty * float(period))))
            return raw_stick if phase < on_ticks else 0.0
        if wf == "sawtooth":
            if period <= 1:
                return raw_stick
            b = min(raw_stick, max(0.0, float(base)))
            ramp = float(phase) / float(period - 1)
            return b + (raw_stick - b) * ramp
        return raw_stick

    def observe(
        self,
        state_key: Any = None,
        *,
        frame_hash: int | None = None,
        action_sig: Any = 0,
        progress_key: Any = None,
        in_overlay: bool = False,
        overlay_key: Any = None,
        context: str = "default",
        exempt_from_loop: bool = False,
        taper_scale: float = 1.0,
    ) -> LoopMitigationOutput:
        """Observe one step and return bounded somatic mitigation & exact loop classification (`O(1)` amortized)."""
        cfg = self.cfg
        ctx_name = str(context) if context else "default"
        ctx = self._get_ctx(ctx_name)
        self._total_steps += 1
        self._last_context = ctx_name

        eff_taper = min(1.0, max(0.0, float(taper_scale)))
        norm_prog = _normalize_progress(progress_key)

        # 1. Exemption path (cutscenes, animations, scripted waits): freeze streaks cleanly, 0 stick, full pay
        if exempt_from_loop:
            self._exempt_steps += 1
            if norm_prog is not None and _progress_is_greater(norm_prog, self._best_progress):
                self._best_progress = norm_prog
                self._progress_sig = _canon_key(norm_prog)
                self._progress_events += 1
            self._last_active_loops = ()
            self._last_active_streak = 0
            self.last_loop_heat = 0.0
            return LoopMitigationOutput(
                active_loops=(),
                primary_loop="NONE",
                context=ctx_name,
                loop_period=0,
                active_loop_streak=0,
                loss_stick=0.0,
                pay_scale=1.0,
                in_pathological_loop=False,
                progressed=False,
                breakout_relief=False,
                exempt=True,
                theia_flags=0,
                loop_heat=0.0,
            )

        # Normalize state & action tokens
        raw_state = state_key if state_key is not None else frame_hash
        s_key = _canon_key(raw_state)
        a_key = _canon_key(action_sig)
        f_hash_i = None if frame_hash is None else int(frame_hash)

        # 2. Monotone progress check
        progressed = False
        if norm_prog is not None:
            if self._best_progress is None:
                self._best_progress = norm_prog
                self._progress_sig = _canon_key(norm_prog)
            elif _progress_is_greater(norm_prog, self._best_progress):
                self._best_progress = norm_prog
                self._progress_sig = _canon_key(norm_prog)
                progressed = True
                self._progress_events += 1

        if progressed:
            was_looping = ctx.was_in_loop
            for c_st in self._contexts.values():
                c_st.reset_on_progress(reset_seen=cfg.reset_seen_on_progress)
            # Record the new progress state cleanly as step 1 of the new epoch
            ctx.ctx_step += 1
            ctx.prev_state_key = s_key
            ctx.prev_frame_hash = f_hash_i
            ctx.ring_push(s_key)
            ctx.last_pos[s_key] = ctx.ctx_step
            ctx.window_ring.append(s_key)
            ctx.window_counts[s_key] = 1
            ctx.action_ring.append(a_key)
            ctx.action_counts[a_key] = 1
            heat_key = f"{s_key}|{self._progress_sig}"
            ctx.seen_states[heat_key] = 1
            if was_looping:
                self._n_breakouts += 1
            self._last_active_loops = ()
            self._last_active_streak = 0
            self.last_loop_heat = 0.0
            return LoopMitigationOutput(
                active_loops=(),
                primary_loop="NONE",
                context=ctx_name,
                loop_period=0,
                active_loop_streak=0,
                loss_stick=0.0,
                pay_scale=1.0,
                in_pathological_loop=False,
                progressed=True,
                breakout_relief=was_looping,
                exempt=False,
                theia_flags=0,
                loop_heat=0.0,
            )

        # 3. Advance per-context step & detect L1..L6
        ctx.ctx_step += 1
        t = ctx.ctx_step
        ctx.steps_since_progress += 1

        active: list[str] = []
        frame_changed = (
            f_hash_i is not None
            and ctx.prev_frame_hash is not None
            and f_hash_i != ctx.prev_frame_hash
        )

        # --- L1: Fixed-point grind ---
        if ctx.prev_state_key is not None and s_key == ctx.prev_state_key:
            ctx.same_state_streak += 1
        else:
            ctx.same_state_streak = 0

        if f_hash_i is not None and ctx.prev_frame_hash is not None and f_hash_i == ctx.prev_frame_hash:
            ctx.same_frame_streak += 1
        else:
            ctx.same_frame_streak = 0

        l1_hit = (ctx.same_state_streak >= cfg.l1_min_streak) or (
            f_hash_i is not None and ctx.same_frame_streak >= cfg.l1_frame_min_streak
        )
        if l1_hit:
            active.append(LOOP_L1_FIXED_POINT)

        # --- L2: Exact short-period cycle (2 <= p <= l2_max_period) ---
        prev_t = ctx.last_pos.get(s_key, -1000000000)
        p_cand = t - prev_t
        ctx.ring_push(s_key)
        ctx.last_pos[s_key] = t
        if len(ctx.last_pos) > 8 * cfg.l2_max_period:
            cutoff = t - 2 * cfg.l2_max_period
            ctx.last_pos = {k: pos for k, pos in ctx.last_pos.items() if pos >= cutoff}

        l2_period_found = 0
        if ctx.cycle_period >= 2 and ctx.ring_len > ctx.cycle_period:
            # Continue tracking active period-p cycle in O(1)
            if ctx.ring_back(ctx.cycle_period) == s_key and s_key != ctx.prev_state_key:
                ctx.cycle_match_steps += 1
                l2_period_found = ctx.cycle_period
            else:
                ctx.cycle_match_steps = 0
                ctx.cycle_period = 0

        if l2_period_found == 0 and 2 <= p_cand <= cfg.l2_max_period and ctx.ring_len >= 2 * p_cand:
            # Verify exact period-p recurrence across the full window of length p_cand
            matched = True
            has_distinct = False
            for k_off in range(p_cand):
                v_cur = ctx.ring_back(k_off)
                v_prev = ctx.ring_back(k_off + p_cand)
                if v_cur != v_prev:
                    matched = False
                    break
                if v_cur != s_key:
                    has_distinct = True
            if matched and has_distinct and ctx.steps_since_progress >= p_cand * cfg.l2_min_cycles:
                ctx.cycle_period = p_cand
                ctx.cycle_match_steps = p_cand
                l2_period_found = p_cand

        l2_hit = bool(
            l2_period_found >= 2
            and ctx.cycle_match_steps >= l2_period_found * max(1, cfg.l2_min_cycles - 1)
        )
        if l2_hit:
            active.append(LOOP_L2_SHORT_CYCLE)

        # --- L3: Bounded attractor trap (rolling W with <= K unique states) ---
        ctx.window_ring.append(s_key)
        ctx.window_counts[s_key] = ctx.window_counts.get(s_key, 0) + 1
        if len(ctx.window_ring) > cfg.l3_window:
            old_w = ctx.window_ring.popleft()
            c_old = ctx.window_counts.get(old_w, 0) - 1
            if c_old <= 0:
                ctx.window_counts.pop(old_w, None)
            else:
                ctx.window_counts[old_w] = c_old

        # Instant clean-break relief: if `s_key` is brand-new in the window (`count == 1`), never fire L3!
        is_fresh_outside_attractor = ctx.window_counts.get(s_key, 0) == 1
        n_uniq_w = len(ctx.window_counts)
        l3_hit = bool(
            len(ctx.window_ring) >= cfg.l3_window
            and ctx.steps_since_progress >= cfg.l3_window
            and 2 <= n_uniq_w <= cfg.l3_max_unique
            and not is_fresh_outside_attractor
        )
        if l3_hit:
            active.append(LOOP_L3_ATTRACTOR)

        # Progress-keyed visit heat (`(state_key, progress_sig)`), computed before L4 so
        # `l4_suppress_on_new_state=True` never false-fires on straight-line travel across distinct tiles!
        heat_key = f"{s_key}|{self._progress_sig}"
        if heat_key not in ctx.seen_states and len(ctx.seen_states) >= cfg.max_seen_states:
            ctx.seen_states.pop(next(iter(ctx.seen_states)))
        visit_cnt = ctx.seen_states.get(heat_key, 0) + 1
        ctx.seen_states[heat_key] = visit_cnt

        # --- L4: Action monoculture stall (1-button lock or 2-button alternation with 0 progress) ---
        ctx.action_ring.append(a_key)
        ctx.action_counts[a_key] = ctx.action_counts.get(a_key, 0) + 1
        if len(ctx.action_ring) > cfg.l4_window:
            old_a = ctx.action_ring.popleft()
            ca_old = ctx.action_counts.get(old_a, 0) - 1
            if ca_old <= 0:
                ctx.action_counts.pop(old_a, None)
            else:
                ctx.action_counts[old_a] = ca_old

        l4_hit = False
        if (
            len(ctx.action_ring) >= cfg.l4_window
            and ctx.steps_since_progress >= cfg.l4_window
            and not (cfg.l4_suppress_on_frame_change and frame_changed)
            and not (cfg.l4_suppress_on_new_state and visit_cnt == 1)
            and ctx.action_counts.get(a_key, 0) > 1  # fresh action switch gets instant relief
        ):
            n_a_uniq = len(ctx.action_counts)
            w_a_len = float(len(ctx.action_ring))
            if n_a_uniq == 1:
                l4_hit = True
            elif n_a_uniq == 2:
                vals = list(ctx.action_counts.values())
                top_share = float(max(vals)) / w_a_len
                min_share = float(min(vals)) / w_a_len
                if top_share >= cfg.l4_top_share or min_share >= cfg.l4_alt_min_share:
                    l4_hit = True
            else:
                top_share = float(max(ctx.action_counts.values())) / w_a_len
                if top_share >= cfg.l4_top_share:
                    l4_hit = True
        if l4_hit:
            active.append(LOOP_L4_ACTION_MONO)

        # --- L5: Unproductive overlay trap + cross-entry re-entry escalation ---
        eff_overlay_streak = 0
        exited_overlay_cleanly = bool(ctx.was_in_overlay and not in_overlay)
        if in_overlay:
            ov_tok = _canon_key(overlay_key) if overlay_key is not None else s_key
            ov_key = f"{ov_tok}|{self._progress_sig}"
            if not ctx.was_in_overlay or ov_key != ctx.active_overlay_key:
                # Fresh entry or re-entry into an unproductive overlay at the same `(locus, progress)`!
                if ov_key not in ctx.overlay_reentries and len(ctx.overlay_reentries) >= cfg.max_overlay_reentries:
                    ctx.overlay_reentries.pop(next(iter(ctx.overlay_reentries)))
                ctx.overlay_reentries[ov_key] = ctx.overlay_reentries.get(ov_key, 0) + 1
                ctx.active_overlay_key = ov_key
            ctx.overlay_streak += 1
            ctx.was_in_overlay = True
            reentries = ctx.overlay_reentries.get(ov_key, 1)
            eff_overlay_streak = ctx.overlay_streak + int(cfg.l5_reentry_streak_boost) * max(0, reentries - 1)
            if ctx.overlay_streak >= cfg.l5_min_streak:
                active.append(LOOP_L5_OVERLAY)
        else:
            # Instant clean-break relief on closing overlay (closing a menu is a real exit transition,
            # so reset fixed-point streaks and never punish the B-close escape tick!)
            if exited_overlay_cleanly:
                ctx.same_state_streak = 0
                ctx.same_frame_streak = 0
                if LOOP_L1_FIXED_POINT in active:
                    active.remove(LOOP_L1_FIXED_POINT)
            ctx.overlay_streak = 0
            ctx.was_in_overlay = False
            ctx.active_overlay_key = ""

        # --- L6: Zero-progress revisit carrot suppression (progress-keyed visit heat) ---
        l6_hit = bool(
            ctx.steps_since_progress >= cfg.l6_min_no_progress_steps
            and visit_cnt >= cfg.l6_min_revisits
        )
        l6_stick_eligible = bool(l6_hit and visit_cnt >= cfg.l6_stick_min_revisits)
        if l6_hit:
            active.append(LOOP_L6_REVISIT_FARM)

        # Update previous state/frame pointers
        ctx.prev_state_key = s_key
        ctx.prev_frame_hash = f_hash_i

        # 4. Somatic mitigation policy (pay_scale + bounded escalating loss_stick + instant breakout relief)
        hard_loops = [c for c in active if c != LOOP_L6_REVISIT_FARM]
        in_stick_loop = False if exited_overlay_cleanly else bool(hard_loops or l6_stick_eligible)
        in_any_loop = len(active) > 0

        breakout_relief = False
        if in_stick_loop:
            ctx.active_loop_streak += 1
            ctx.was_in_loop = True
            self._total_loop_steps += 1
            if ctx.active_loop_streak > self._max_loop_streak:
                self._max_loop_streak = ctx.active_loop_streak
        else:
            if ctx.was_in_loop:
                breakout_relief = True
                self._n_breakouts += 1
            ctx.active_loop_streak = 0
            ctx.was_in_loop = False

        if in_any_loop:
            pay_scale = 0.0
            self._n_carrots_suppressed += 1
            for c_code in active:
                self._counts_by_class[c_code] = self._counts_by_class.get(c_code, 0) + 1
        else:
            pay_scale = 1.0

        # Smooth escalating stick + normalized loop_heat in [0.0, 1.0] + optional pulse/sawtooth modulation
        raw_stick = 0.0
        eff_base_for_wf = cfg.base_loss_stick
        eff_streak_for_wf = ctx.active_loop_streak
        if in_stick_loop:
            if LOOP_L5_OVERLAY in active:
                eff_s = max(ctx.active_loop_streak, eff_overlay_streak)
                cand = self._smooth_stick(cfg.l5_base_loss_stick, eff_s)
                if cand >= raw_stick:
                    raw_stick = cand
                    eff_base_for_wf = cfg.l5_base_loss_stick
                    eff_streak_for_wf = eff_s
            if hard_loops and (LOOP_L5_OVERLAY not in active or len(hard_loops) > 1):
                cand = self._smooth_stick(cfg.base_loss_stick, ctx.active_loop_streak)
                if cand >= raw_stick:
                    raw_stick = cand
                    eff_base_for_wf = cfg.base_loss_stick
                    eff_streak_for_wf = ctx.active_loop_streak
            if not hard_loops and l6_stick_eligible:
                s_l6 = visit_cnt - cfg.l6_stick_min_revisits + 1
                cand = self._smooth_stick(cfg.l6_base_loss_stick, s_l6)
                if cand >= raw_stick:
                    raw_stick = cand
                    eff_base_for_wf = cfg.l6_base_loss_stick
                    eff_streak_for_wf = s_l6

        loop_heat = (
            round(min(1.0, max(0.0, raw_stick / max(1e-9, float(cfg.max_loss_stick)))), 6)
            if in_stick_loop
            else 0.0
        )
        self.last_loop_heat = loop_heat
        mod_stick = self._modulate_waveform(eff_base_for_wf, raw_stick, eff_streak_for_wf) if eff_taper > 0.0 else 0.0
        loss_stick = round(min(cfg.max_loss_stick, eff_taper * mod_stick), 6)
        self._cumulative_loss_stick += loss_stick

        active_tuple = tuple(active)
        primary = active_tuple[0] if active_tuple else "NONE"
        self._last_active_loops = active_tuple
        self._last_active_streak = ctx.active_loop_streak

        # Emit THEIA_FLAG_PATHOLOGICAL_LOOP_TRAP only on sustained trapping (not transient 1-step bumps!)
        non_exempt = max(1, self._total_steps - self._exempt_steps)
        cur_frac = float(self._total_loop_steps) / float(non_exempt)
        sustained = bool(
            (ctx.active_loop_streak >= cfg.sustained_min_steps)
            or (
                non_exempt >= cfg.sustained_min_steps
                and cur_frac >= cfg.telemetry_trap_frac_thr
                and self._progress_events == 0
            )
        )
        step_flags = THEIA_FLAG_PATHOLOGICAL_LOOP_TRAP if sustained else 0

        return LoopMitigationOutput(
            active_loops=active_tuple,
            primary_loop=primary,
            context=ctx_name,
            loop_period=l2_period_found if l2_hit else 0,
            active_loop_streak=ctx.active_loop_streak,
            loss_stick=loss_stick,
            pay_scale=pay_scale,
            in_pathological_loop=in_stick_loop,
            progressed=False,
            breakout_relief=breakout_relief,
            exempt=False,
            theia_flags=step_flags,
            loop_heat=loop_heat,
        )

    def summarize(self) -> LoopDiagnosticSummary:
        """Emit compact `LoopDiagnosticSummary` for `summarize()`, `theia_telemetry_v1`, and `live_hud`."""
        non_exempt = max(1, self._total_steps - self._exempt_steps)
        loop_frac = float(self._total_loop_steps) / float(non_exempt) if self._total_steps > self._exempt_steps else 0.0
        dom_cls = "NONE"
        dom_cnt = 0
        for c_code in ALL_LOOP_CLASSES:
            cnt = int(self._counts_by_class.get(c_code, 0))
            if cnt > dom_cnt:
                dom_cnt = cnt
                dom_cls = c_code
        sustained = bool(
            (self._last_active_streak >= self.cfg.sustained_min_steps)
            or (
                non_exempt >= self.cfg.sustained_min_steps
                and loop_frac >= self.cfg.telemetry_trap_frac_thr
                and self._progress_events == 0
            )
        )
        flags = THEIA_FLAG_PATHOLOGICAL_LOOP_TRAP if sustained else 0
        return LoopDiagnosticSummary(
            schema=LOOP_MITIGATOR_SCHEMA_VERSION,
            total_steps=self._total_steps,
            exempt_steps=self._exempt_steps,
            total_loop_steps=self._total_loop_steps,
            loop_fraction=round(loop_frac, 6),
            active_loop_streak=self._last_active_streak,
            max_loop_streak=self._max_loop_streak,
            active_loops=self._last_active_loops,
            in_pathological_loop=(self._last_active_streak > 0),
            sustained_loop_trap=sustained,
            counts_by_class=dict(self._counts_by_class),
            dominant_loop_class=dom_cls,
            n_breakouts=self._n_breakouts,
            n_carrots_suppressed=self._n_carrots_suppressed,
            cumulative_loss_stick=round(self._cumulative_loss_stick, 6),
            contexts=tuple(sorted(self._contexts.keys())),
            theia_flags=flags,
        )

    def export_state(self) -> dict[str, Any]:
        """Export complete deterministic mitigator state as a pure JSON-serializable dict."""
        return {
            "schema": LOOP_MITIGATOR_SCHEMA_VERSION,
            "best_progress": self._best_progress,
            "progress_sig": self._progress_sig,
            "total_steps": self._total_steps,
            "exempt_steps": self._exempt_steps,
            "total_loop_steps": self._total_loop_steps,
            "max_loop_streak": self._max_loop_streak,
            "last_active_loops": list(self._last_active_loops),
            "last_active_streak": self._last_active_streak,
            "last_context": self._last_context,
            "progress_events": self._progress_events,
            "counts_by_class": dict(self._counts_by_class),
            "n_breakouts": self._n_breakouts,
            "n_carrots_suppressed": self._n_carrots_suppressed,
            "cumulative_loss_stick": self._cumulative_loss_stick,
            "last_loop_heat": self.last_loop_heat,
            "contexts": {name: ctx.export_dict() for name, ctx in self._contexts.items()},
        }

    def import_state(self, data: Mapping[str, Any]) -> None:
        """Restore complete deterministic mitigator state from `export_state()` losslessly."""
        self.reset()
        if not data:
            return
        self._best_progress = data.get("best_progress", None)
        self._progress_sig = str(data.get("progress_sig", "none"))
        self._total_steps = int(data.get("total_steps", 0))
        self._exempt_steps = int(data.get("exempt_steps", 0))
        self._total_loop_steps = int(data.get("total_loop_steps", 0))
        self._max_loop_streak = int(data.get("max_loop_streak", 0))
        self._last_active_loops = tuple(str(x) for x in data.get("last_active_loops", ()))
        self._last_active_streak = int(data.get("last_active_streak", 0))
        self._last_context = str(data.get("last_context", "default"))
        self._progress_events = int(data.get("progress_events", 0))
        raw_cnt = data.get("counts_by_class", {})
        for c_code in ALL_LOOP_CLASSES:
            self._counts_by_class[c_code] = int(raw_cnt.get(c_code, 0))
        self._n_breakouts = int(data.get("n_breakouts", 0))
        self._n_carrots_suppressed = int(data.get("n_carrots_suppressed", 0))
        self._cumulative_loss_stick = float(data.get("cumulative_loss_stick", 0.0))
        self.last_loop_heat = float(data.get("last_loop_heat", 0.0))
        raw_ctx = data.get("contexts", {})
        if isinstance(raw_ctx, Mapping):
            for name, c_dict in raw_ctx.items():
                if isinstance(c_dict, Mapping):
                    self._contexts[str(name)] = _ContextState.from_dict(c_dict, self.cfg)
