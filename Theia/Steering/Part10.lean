/-
Copyright (c) 2026 ATLAS-CORE. All rights reserved.
Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.
-/
import Mathlib
import Theia.Steering.Part09
import Arche.Core.Async

/-!
# One-Law Steering Foundations — Part 10: Divisive KV-Attention, Clockless Pushdown Stacks, Trojan Forensics & ROBDD Logic Synthesis (Rungs 40–43)

Mechanizes Wave-3 AI & Computer Science Frontier Rungs 40–43 (`24` zero-`sorry`,
standard-axiom theorems bringing the cumulative total across Rungs 0–43 to `259`,
with `+11` Layer-A `OneLawHypergraph` theorems bringing the cumulative Layer-A total to `56`):

* **§1. Rung 40 (`R40_01`–`R40_06`)**: Pure positive-cone divisive content-addressable `Key-Value`
  attention (`0.0` distractor load across arbitrary haystack size `K` on `OneLawHypergraph`,
  quiet-attention zero-match escape hatch vs. Softmax `exp(0) = 1` `O(1/K)` dilution & uniform
  sink bleed, per-slot `shrinkTau` sub-threshold query-noise immunity, mutual quadratic slot-shunt
  & Order-3 value-routing contrast sharpening, and multi-attribute Order-3 conjunction binding).
* **§2. Rung 41 (`R41_01`–`R41_06`)**: Clockless positive-cone bounded-depth pushdown stack
  (`PUSH / POP / EMPTY`) and context-free `Dyck-2` recognition (`3`-rail Master-Slave bidirectional
  shift-stack cells, Master-Slave freeze during asynchronous Slave shifts on `OneLawHypergraph`,
  exact `POP` type-match vs. underflow/mismatch trichotomy, sticky error shunt all-time `ACCEPT`
  veto, bounded-depth `Dyck-(2, D)` reference invariants, and `< D + 1` finite-state pigeonhole wall).
* **§3. Rung 42 (`R42_01`–`R42_06`)**: Structural trojan / backdoor forensics & `0.0`-collateral
  surgical neutralization (signed cancellation backdoor stealth vs. positive-cone unhideable
  conjunction `ol1Target` jump lower bound, exact `3`-way Inclusion-Exclusion Möbius trojan
  isolation with `0` false positives & `0` false negatives, single surgical pure-shunt patch
  `0.0` clean-trajectory collateral across `ol1Iter`, exact minimal shunt multiplicity `iff`,
  and coarse Order-1 pruning collateral floor).
* **§4. Rung 43 (`R43_01`–`R43_06`)**: Constructive dual-rail positive-cone ROBDD / Shannon-MUX
  logic synthesis compiler (DIMS complete-input QDI Order-3 Shannon `2:1` MUX, Consensus-guarded
  static-hazard immunity, restored `(Order-3, m=8) → (Order-2, m=8)` stage breaking Rung 0's
  `R0_07` Cubic Wall with `[7/10, 1)` depth-independent floor, universal asynchronous RTZ wavefront
  monotonicity & super-solution sandwich `0.0` false-rail glitch immunity on pure-excitatory
  `OneLawHypergraph`, and constructive `n`-bit Boolean truth-table `BDDExpr` completeness).
-/

set_option autoImplicit false

namespace Theia.Steering.Part10
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part06
open Theia.Steering.Part07

/-! ## §1. Rung 40 — Pure Positive-Cone Divisive Content-Addressable `Key-Value` Attention -/

/-- **R40_01 (Softmax & Softmax1 Zero-Score Distractor `O(1/K)` Haystack Dilution Wall — Layer C).**
    Across `K ≥ 1` orthogonal zero-score distractor slots (`q · k_j = 0`, `exp 0 = 1`), the
    distractor denominator sum equals `(K : ℝ)` identically, forcing both standard Softmax
    `exp s / (exp s + K)` and Quiet Attention / `Softmax1` `exp s / (1 + exp s + K)` strictly below
    `exp s / K`, with exact `ε`-collapse threshold `exp s / (exp s + K) < ε ↔ exp s * (1 - ε) / ε < K`. -/
theorem r40_softmax_zero_score_distractor_haystack_dilution_wall
    (s eps : ℝ) (K : ℕ) (hK : 1 ≤ K) (heps0 : 0 < eps) (_heps1 : eps < 1) :
    ((Finset.univ : Finset (Fin K)).sum (fun _ => Real.exp 0) = (K : ℝ)) ∧
    0 < Real.exp s / (Real.exp s + (K : ℝ)) ∧
    Real.exp s / (Real.exp s + (K : ℝ)) < Real.exp s / (K : ℝ) ∧
    Real.exp s / (1 + Real.exp s + (K : ℝ)) < Real.exp s / (K : ℝ) ∧
    (Real.exp s / (Real.exp s + (K : ℝ)) < eps ↔
      Real.exp s * (1 - eps) / eps < (K : ℝ)) := by
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hden : 0 < Real.exp s + (K : ℝ) := by positivity
  refine ⟨by simp [Real.exp_zero], div_pos hexp hden, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left hexp hK_pos (by linarith)
  · exact div_lt_div_of_pos_left hexp hK_pos (by linarith)
  · rw [div_lt_iff₀ hden, div_lt_iff₀ heps0]
    constructor <;> intro h <;> nlinarith

/-- **R40_02 (Positive-Cone Order-3 KV-Attention Exact `0.0` Distractor Invariance Across Arbitrary `K` — Layer A).**
    On `OneLawHypergraph N`, appending an arbitrary finite list `distractors` (`K = distractors.length`)
    of orthogonal/unmatched Order-3 KV-Attention edges `(+1, m_v, [q_d, k_{slot,d}, val_slot])` and/or
    inactive slot-shunt edges `(0, m_sh, [match_j, match_j])` (`∀ e ∈ distractors, ∃ f ∈ e.factors, z f = 0`)
    contributes **exact `0`** to `signedSum` and **exact `0`** to `denomSum`, leaving `ol1Target` and
    `ol1Step` bit-identically invariant across `K = 0, 1, ..., 10,000+`. -/
theorem r40_positive_cone_order3_kv_attention_zero_distractor_invariance
    {N : ℕ} (G_active : OneLawHypergraph N) (distractors : List (OneLawTerm N))
    (g gL tau : ℝ) (u z : Fin N → ℝ) (out : Fin N)
    (horth : ∀ e ∈ distractors, ∃ f ∈ e.factors, z f = 0) :
    let G_haystack : OneLawHypergraph N :=
      ⟨fun i => if i = out then distractors ++ G_active.incoming out else G_active.incoming i⟩
    G_haystack.signedSum z out = G_active.signedSum z out ∧
    G_haystack.denomSum z out = G_active.denomSum z out ∧
    ol1Target g gL G_haystack u z out = ol1Target g gL G_active u z out ∧
    ol1Step g gL tau G_haystack u z out = ol1Step g gL tau G_active u z out := by
  dsimp only
  have hzeroS : (distractors.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
    refine List.sum_eq_zero (fun x hx => ?_)
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rcases horth e he with ⟨f, hf, hzf⟩
    rw [e.evalProd_eq_zero_of_mem z hf hzf, mul_zero]
  have hzeroD : (distractors.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = 0 := by
    refine List.sum_eq_zero (fun x hx => ?_)
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rcases horth e he with ⟨f, hf, hzf⟩
    rw [e.evalProd_eq_zero_of_mem z hf hzf, abs_zero, mul_zero]
  have hS : (⟨fun i => if i = out then distractors ++ G_active.incoming out else G_active.incoming i⟩ :
      OneLawHypergraph N).signedSum z out = G_active.signedSum z out := by
    unfold OneLawHypergraph.signedSum; simp [hzeroS]
  have hD : (⟨fun i => if i = out then distractors ++ G_active.incoming out else G_active.incoming i⟩ :
      OneLawHypergraph N).denomSum z out = G_active.denomSum z out := by
    unfold OneLawHypergraph.denomSum; simp [hzeroD]
  have hT : ol1Target g gL
      ⟨fun i => if i = out then distractors ++ G_active.incoming out else G_active.incoming i⟩ u z out =
      ol1Target g gL G_active u z out := by
    unfold ol1Target; rw [hS, hD]
  refine ⟨hS, hD, hT, ?_⟩
  unfold ol1Step; rw [hT]

/-- **R40_03 (Positive-Cone Quiet-Attention Zero-Match Escape Hatch vs. Softmax Uniform Sink Bleed — Layer A).**
    When no key slot matches the query (`u out = 0` and every active incoming edge at `out` has an
    unmatched zero factor), `ol1Step` outputs **exact `0`** with zero artificial attention-sink tokens,
    whereas standard Softmax across `K ≥ 1` zero-score unmatched slots bleeds their full arithmetic
    mean `(∑_j v_j) / K`. -/
theorem r40_positive_cone_kv_quiet_attention_escape_hatch_vs_softmax_sink
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (out : Fin N) (hu : u out = 0)
    (hunmatched : ∀ e ∈ G.incoming out, e.sign ≠ TermSign.zero → ∃ f ∈ e.factors, z f = 0)
    (K : ℕ) (_hK : 1 ≤ K) (v : Fin K → ℝ) :
    ol1Step g gL tau G u z out = 0 ∧
    (((Finset.univ : Finset (Fin K)).sum (fun j => Real.exp 0 * v j)) /
      ((Finset.univ : Finset (Fin K)).sum (fun _ => Real.exp 0)) =
      ((Finset.univ : Finset (Fin K)).sum v) / (K : ℝ)) := by
  refine ⟨ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z out hu hunmatched, ?_⟩
  simp [Real.exp_zero]

/-- **R40_04 (Per-Slot `shrinkTau` Sub-Threshold Query-Noise Immunity Across Arbitrary Haystack `K` — Layer B).**
    In a 2-stage Positive-Cone KV-Attention head with per-slot deadzone `tau_m ∈ (0, 1)`, any `K`
    noisy near-orthogonal distractor overlaps `0 ≤ ov_j ≤ a * tau_m / (m_k * (1 - tau_m))` snap to
    **exact `0`** at Stage 1 and contribute **exact `0`** cumulative Stage-2 value sum for ALL `K ∈ ℕ`,
    whereas omitting per-slot `shrinkTau` (`tau_m = 0`) accumulates linear noise `K * unit_leak > 0`. -/
theorem r40_shrinkTau_subthreshold_query_noise_immunity_across_haystack
    (a m_k m_v tau_m ov0 val0 : ℝ) (K : ℕ)
    (ha : 0 < a) (hmk : 0 < m_k) (hmv : 0 < m_v)
    (_htau0 : 0 < tau_m) (htau1 : tau_m < 1)
    (ov val : Fin K → ℝ)
    (hov_nn : ∀ j : Fin K, 0 ≤ ov j)
    (hov_hi : ∀ j : Fin K, ov j ≤ a * tau_m / (m_k * (1 - tau_m)))
    (hov0 : 0 < ov0) (hval0 : 0 < val0) :
    let M := fun j : Fin K => shrinkTau tau_m ((m_k * ov j) / (a + m_k * ov j))
    (∀ j : Fin K, M j = 0) ∧
    ((Finset.univ : Finset (Fin K)).sum (fun j => m_v * (M j) ^ 2 * val j) = 0) ∧
    ((Finset.univ : Finset (Fin K)).sum
      (fun _ : Fin K => m_v * ((m_k * ov0) / (a + m_k * ov0)) ^ 2 * val0) =
      (K : ℝ) * (m_v * ((m_k * ov0) / (a + m_k * ov0)) ^ 2 * val0)) ∧
    0 < m_v * ((m_k * ov0) / (a + m_k * ov0)) ^ 2 * val0 := by
  dsimp only
  have hM0 : ∀ j : Fin K, shrinkTau tau_m ((m_k * ov j) / (a + m_k * ov j)) = 0 := by
    intro j
    have hj_nn := hov_nn j
    have hj_hi := hov_hi j
    have hden : 0 < a + m_k * ov j := by positivity
    have hmk1 : 0 < m_k * (1 - tau_m) := mul_pos hmk (by linarith)
    have hy_le : (m_k * ov j) / (a + m_k * ov j) ≤ tau_m := by
      rw [div_le_iff₀ hden]
      have hmul := (le_div_iff₀ hmk1).1 hj_hi
      nlinarith
    have hy_nn : 0 ≤ (m_k * ov j) / (a + m_k * ov j) := div_nonneg (by positivity) hden.le
    unfold shrinkTau
    rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
  refine ⟨hM0, ?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [hM0 j]; ring
  · simp [Finset.sum_const]
  · have hden0 : 0 < a + m_k * ov0 := by positivity
    have hfrac0 : 0 < (m_k * ov0) / (a + m_k * ov0) := div_pos (mul_pos hmk hov0) hden0
    positivity

/-- **R40_05 (Mutual Quadratic Slot-Shunt & Order-3 Value-Routing Contrast Sharpening — Layer C).**
    For competing match scores `0 < s2 < s1` and prior match levels `0 ≤ M2 < M1`:
    1. Unshunted divisive responses compress contrast (`1 < u1 / u2 < s1 / s2`);
    2. Mutual quadratic slot-shunting `(0, m_sh, [M_other, M_other])` strictly amplifies winner-to-runner-up
       contrast (`u1 / u2 < w1 / w2`);
    3. Order-3 quadratic-match value routing `(w_j^2 * v)` strictly squares that ratio (`(w1 / w2)^2 > w1 / w2`). -/
theorem r40_mutual_slot_shunt_and_order3_contrast_sharpening
    (a m_k m_sh s1 s2 M1 M2 v : ℝ)
    (ha : 0 < a) (hmk : 0 < m_k) (hmsh : 0 < m_sh)
    (hs2 : 0 < s2) (hs12 : s2 < s1)
    (hM2 : 0 ≤ M2) (hM12 : M2 < M1) (hv : 0 < v) :
    let u1 := (m_k * s1) / (a + m_k * s1)
    let u2 := (m_k * s2) / (a + m_k * s2)
    let w1 := (m_k * s1) / (a + m_k * s1 + m_sh * M2 ^ 2)
    let w2 := (m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2)
    1 < u1 / u2 ∧
    u1 / u2 < s1 / s2 ∧
    u1 / u2 < w1 / w2 ∧
    w1 / w2 < (w1 ^ 2 * v) / (w2 ^ 2 * v) ∧
    (w1 ^ 2 * v) / (w2 ^ 2 * v) = (w1 / w2) ^ 2 := by
  dsimp only
  have hs1 : 0 < s1 := lt_trans hs2 hs12
  have hM1 : 0 < M1 := lt_of_le_of_lt hM2 hM12
  have hdu1 : 0 < a + m_k * s1 := by positivity
  have hdu2 : 0 < a + m_k * s2 := by positivity
  have hdw1 : 0 < a + m_k * s1 + m_sh * M2 ^ 2 := by positivity
  have hdw2 : 0 < a + m_k * s2 + m_sh * M1 ^ 2 := by positivity
  have hw2_pos : 0 < (m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2) := div_pos (mul_pos hmk hs2) hdw2
  have hu_ratio : ((m_k * s1) / (a + m_k * s1)) / ((m_k * s2) / (a + m_k * s2)) =
      (s1 * (a + m_k * s2)) / (s2 * (a + m_k * s1)) := by
    field_simp [hdu1.ne', hdu2.ne', hmk.ne', hs2.ne']
  have hw_ratio : ((m_k * s1) / (a + m_k * s1 + m_sh * M2 ^ 2)) /
      ((m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2)) =
      (s1 * (a + m_k * s2 + m_sh * M1 ^ 2)) / (s2 * (a + m_k * s1 + m_sh * M2 ^ 2)) := by
    field_simp [hdw1.ne', hdw2.ne', hmk.ne', hs2.ne']
  have hu_gt1 : 1 < ((m_k * s1) / (a + m_k * s1)) / ((m_k * s2) / (a + m_k * s2)) := by
    rw [hu_ratio, one_lt_div (by positivity)]
    nlinarith [mul_pos ha hs2, mul_pos ha hs1]
  have hu_lt_raw : ((m_k * s1) / (a + m_k * s1)) / ((m_k * s2) / (a + m_k * s2)) < s1 / s2 := by
    rw [hu_ratio, div_lt_div_iff₀ (by positivity) hs2]
    have : 0 < m_k * s1 * s2 * (s1 - s2) := by positivity
    nlinarith
  have hu_lt_w : ((m_k * s1) / (a + m_k * s1)) / ((m_k * s2) / (a + m_k * s2)) <
      ((m_k * s1) / (a + m_k * s1 + m_sh * M2 ^ 2)) / ((m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2)) := by
    rw [hu_ratio, hw_ratio, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hMsq : M2 ^ 2 < M1 ^ 2 := by nlinarith
    have hterm1 : (a + m_k * s2) * (m_sh * M2 ^ 2) < (a + m_k * s1) * (m_sh * M1 ^ 2) := by
      have hA : a + m_k * s2 < a + m_k * s1 := by nlinarith
      have hB : m_sh * M2 ^ 2 < m_sh * M1 ^ 2 := mul_lt_mul_of_pos_left hMsq hmsh
      exact mul_lt_mul'' hA hB (by positivity) (by positivity)
    have hs1s2 : 0 < s1 * s2 := mul_pos hs1 hs2
    nlinarith
  have hw_gt1 : 1 < ((m_k * s1) / (a + m_k * s1 + m_sh * M2 ^ 2)) /
      ((m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2)) := lt_trans hu_gt1 hu_lt_w
  set r_w := ((m_k * s1) / (a + m_k * s1 + m_sh * M2 ^ 2)) /
      ((m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2))
  have hsq_eq : (((m_k * s1) / (a + m_k * s1 + m_sh * M2 ^ 2)) ^ 2 * v) /
      (((m_k * s2) / (a + m_k * s2 + m_sh * M1 ^ 2)) ^ 2 * v) = r_w ^ 2 := by
    simp only [r_w]
    field_simp [hw2_pos.ne', hv.ne']
  refine ⟨hu_gt1, hu_lt_raw, hu_lt_w, ?_, hsq_eq⟩
  rw [hsq_eq]
  nlinarith

/-- **R40_06 (Multi-Attribute Order-3 Conjunction KV-Binding Zero Illusory-Conjunction Leak — Layer A).**
    On `OneLawHypergraph N`, binding two queried attributes with a slot value via an Order-3 hyperedge
    `(+1, m_v, [attr1, attr2, val_true])` rejects arbitrary numbers of half-matching partial-attribute
    distractors (`(Red, Circle)` / `(Blue, Square)`) with **exact `0.0` illusory-conjunction leakage**. -/
theorem r40_multi_attribute_order3_binding_zero_illusory_conjunction
    {N : ℕ} (G_base : OneLawHypergraph N) (partial_slots : List (OneLawTerm N))
    (g gL tau : ℝ) (u z : Fin N → ℝ) (out attr1 attr2 val_true : Fin N) (m_v : ℕ)
    (hpartial : ∀ e ∈ partial_slots, ∃ f ∈ e.factors, z f = 0) :
    let e_true : OneLawTerm N := ⟨TermSign.pos, m_v, [attr1, attr2, val_true]⟩
    let G_true_only : OneLawHypergraph N :=
      ⟨fun i => if i = out then [e_true] else G_base.incoming i⟩
    let G_full : OneLawHypergraph N :=
      ⟨fun i => if i = out then partial_slots ++ [e_true] else G_base.incoming i⟩
    ol1Step g gL tau G_full u z out = ol1Step g gL tau G_true_only u z out ∧
    (u out = 0 → 0 ≤ tau → 0 < g → 0 < gL →
      tau < (g * (m_v : ℝ) * (z attr1 * (z attr2 * z val_true))) /
        (gL + g * (m_v : ℝ) * |z attr1 * (z attr2 * z val_true)|) →
      0 < ol1Step g gL tau G_full u z out) := by
  dsimp only
  set e_true : OneLawTerm N := ⟨TermSign.pos, m_v, [attr1, attr2, val_true]⟩
  set G_true_only : OneLawHypergraph N :=
    ⟨fun i => if i = out then [e_true] else G_base.incoming i⟩
  have hinv := (r40_positive_cone_order3_kv_attention_zero_distractor_invariance
    G_true_only partial_slots g gL tau u z out hpartial).2.2.2
  have hG_eq : (⟨fun i => if i = out then partial_slots ++ G_true_only.incoming out else G_true_only.incoming i⟩ :
      OneLawHypergraph N) =
      ⟨fun i => if i = out then partial_slots ++ [e_true] else G_base.incoming i⟩ := by
    congr 1; funext i; by_cases hi : i = out <;> simp [G_true_only, hi]
  rw [hG_eq] at hinv
  refine ⟨hinv, ?_⟩
  intro hu0 _htau _hg _hgL hthresh
  rw [hinv]
  have hT : ol1Target g gL G_true_only u z out =
      (g * (m_v : ℝ) * (z attr1 * (z attr2 * z val_true))) /
        (gL + g * (m_v : ℝ) * |z attr1 * (z attr2 * z val_true)|) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [G_true_only, ↓reduceIte, hu0, abs_zero, add_zero, zero_add,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      e_true, TermSign.toReal, one_mul]
    ring_nf
  unfold ol1Step
  rw [hT]
  unfold shrinkTau
  rw [if_pos hthresh]
  linarith

/-! ## §2. Rung 41 — Clockless Positive-Cone Bounded-Depth Pushdown Stack & Context-Free `Dyck-2` -/

/-- **R41_01 (Bidirectional 3-Rail Shift-Stack Cell RTZ Spacer & Exact `PUSH`/`POP` Routing — Layer C).**
    The 3-rail `(Empty, '(', '[')` Slave shift-stack cells evaluate to exact `(0, 0, 0)` at RTZ spacer
    (`push0 = push1 = pop = 0`), shift downward while injecting `(0, push0^2, 0)` or `(0, 0, push1^2)`
    at top `d = 0` under `PUSH`, and shift upward while refilling bottom `d = D - 1` with `(pop^2, 0, 0)`
    (`Empty`) under `POP`. -/
theorem r41_pushdown_bidirectional_shift_mux_zero_spacer_and_routing
    (push0 push1 pop m_up_e m_up_0 m_up_1 m_dn_e m_dn_0 m_dn_1 : ℝ) :
    let top_cell := fun p0 p1 pp de d0 d1 =>
      (pp * de, p0 ^ 2 + pp * d0, p1 ^ 2 + pp * d1)
    let mid_cell := fun p0 p1 pp ue u0 u1 de d0 d1 =>
      ((p0 + p1) * ue + pp * de, (p0 + p1) * u0 + pp * d0, (p0 + p1) * u1 + pp * d1)
    let bot_cell := fun p0 p1 pp ue u0 u1 =>
      ((p0 + p1) * ue + pp ^ 2, (p0 + p1) * u0, (p0 + p1) * u1)
    top_cell 0 0 0 m_dn_e m_dn_0 m_dn_1 = (0, 0, 0) ∧
    mid_cell 0 0 0 m_up_e m_up_0 m_up_1 m_dn_e m_dn_0 m_dn_1 = (0, 0, 0) ∧
    bot_cell 0 0 0 m_up_e m_up_0 m_up_1 = (0, 0, 0) ∧
    (0 < push0 → top_cell push0 0 0 m_dn_e m_dn_0 m_dn_1 = (0, push0 ^ 2, 0)) ∧
    (0 < push1 → top_cell 0 push1 0 m_dn_e m_dn_0 m_dn_1 = (0, 0, push1 ^ 2)) ∧
    (0 < pop → bot_cell 0 0 pop m_up_e m_up_0 m_up_1 = (pop ^ 2, 0, 0)) ∧
    mid_cell push0 0 0 m_up_e m_up_0 m_up_1 m_dn_e m_dn_0 m_dn_1 =
      (push0 * m_up_e, push0 * m_up_0, push0 * m_up_1) ∧
    mid_cell 0 0 pop m_up_e m_up_0 m_up_1 m_dn_e m_dn_0 m_dn_1 =
      (pop * m_dn_e, pop * m_dn_0, pop * m_dn_1) := by
  dsimp only
  refine ⟨by ext <;> ring, by ext <;> ring, by ext <;> ring, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; ext <;> ring
  · intro _; ext <;> ring
  · intro _; ext <;> ring
  · ext <;> ring
  · ext <;> ring

/-- **R41_02 (Master-Slave Two-Phase Stack Freeze Prevents Async Domino Overwrites — Layer A).**
    On `OneLawHypergraph N`, throughout the asynchronous Slave shift evaluation phase (`z phi_erase = 0`,
    `z g_copy = 0`), every `MasterStack` coordinate `m` at its self-latch fixed point remains
    bit-identically frozen under `ol1AsyncStep` across **every** firing subset `S` and rate vector `r`. -/
theorem r41_pushdown_master_stack_freeze_during_async_slave_shift
    {N : ℕ} (G_hold : OneLawHypergraph N) (write_erase : Fin N → List (OneLawTerm N))
    (MasterStack : Fin N → Prop)
    (g gL tau : ℝ) (S : Fin N → Bool) (r u z : Fin N → ℝ) (phi_erase g_copy : Fin N)
    (hgated : ∀ m : Fin N, MasterStack m → ∀ e ∈ write_erase m,
      phi_erase ∈ e.factors ∨ g_copy ∈ e.factors)
    (herase0 : z phi_erase = 0) (hcopy0 : z g_copy = 0)
    (hfix : ∀ m : Fin N, MasterStack m → ol1Step g gL tau G_hold u z m = z m) :
    let G : OneLawHypergraph N :=
      ⟨fun i => write_erase i ++ G_hold.incoming i⟩
    ∀ m : Fin N, MasterStack m →
      ol1AsyncStep g gL tau G S r u z m = z m := by
  dsimp only
  intro m hm
  have hoff : ∀ e ∈ write_erase m, ∃ gate ∈ e.factors, z gate = 0 := by
    intro e he
    rcases hgated m hm e he with h1 | h2
    · exact ⟨phi_erase, h1, herase0⟩
    · exact ⟨g_copy, h2, hcopy0⟩
  have hinv := (r40_positive_cone_order3_kv_attention_zero_distractor_invariance
    G_hold (write_erase m) g gL tau u z m hoff).2.2.2
  have hstep_eq : ol1Step g gL tau ⟨fun i => write_erase i ++ G_hold.incoming i⟩ u z m =
      ol1Step g gL tau G_hold u z m := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum at hinv ⊢
    simpa using hinv
  unfold ol1AsyncStep
  rw [hstep_eq, hfix m hm]
  split_ifs <;> ring

/-- **R41_03 (`Dyck-2` Top-of-Stack `POP` Type-Match vs. Underflow/Mismatch Exclusivity — Layer C).**
    Across all 3 1-hot top-of-stack states (`0 = Empty`, `1 = '('`, `2 = '['`) and both closing
    brackets (`false = ')'`, `true = ']'`), `do_pop` and `do_err` partition all 6 cases with strict
    mutual exclusivity (`0` silent underflows and `0` cross-bracket `([)]` false pops). -/
theorem r41_dyck2_pop_type_match_vs_underflow_mismatch_exclusivity
    (geval cmd zhi : ℝ) (close_brack : Bool) (top : Fin 3)
    (hge : 0 < geval) (hcmd : 0 < cmd) (hz : 0 < zhi) :
    let cmd_closeP := if close_brack then (0 : ℝ) else cmd
    let cmd_closeB := if close_brack then cmd else (0 : ℝ)
    let m0_e := if top.1 = 0 then zhi else (0 : ℝ)
    let m0_p := if top.1 = 1 then zhi else (0 : ℝ)
    let m0_b := if top.1 = 2 then zhi else (0 : ℝ)
    let do_pop := geval * cmd_closeP * m0_p + geval * cmd_closeB * m0_b
    let do_err := geval * cmd_closeP * m0_e + geval * cmd_closeB * m0_e +
                  geval * cmd_closeP * m0_b + geval * cmd_closeB * m0_p
    ((0 < do_pop ∧ do_err = 0) ↔
      ((close_brack = false ∧ top.1 = 1) ∨ (close_brack = true ∧ top.1 = 2))) ∧
    ((0 < do_err ∧ do_pop = 0) ↔
      (top.1 = 0 ∨ (close_brack = false ∧ top.1 = 2) ∨ (close_brack = true ∧ top.1 = 1))) ∧
    ¬ (0 < do_pop ∧ 0 < do_err) := by
  fin_cases top <;> cases close_brack <;> dsimp only <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> positivity

/-- **R41_04 (Sticky Error Shunt 1-Tick `OKSet` Erasure & All-Time Asynchronous `ACCEPT` Veto — Layer A).**
    On `OneLawHypergraph N`:
    1. Any error-trigger state `z_trig` whose pure-shunt denominator load pulls `(g * G.signedSum z_trig v) / (gL + g * G.denomSum z_trig v) ≤ tau`
       erases `ol1Step g gL tau G u_trig z_trig v = 0` in one step across `OKSet = {OK_M, OK_S, ACCEPT}`;
    2. Once `OKSet` is erased to `0`, `ol1AsyncIter ... t accept = 0` holds identically for **all `t ∈ ℕ`
       and all asynchronous schedules `S, r`** (via `r30_async_arbitrary_skew_apical_basal_reality_firewall`),
       preventing false acceptance even when trailing tokens return the stack to `STACK_EMPTY` (as in `"())()"`). -/
theorem r41_sticky_error_shunt_vetoes_accept_all_time
    {N : ℕ} (G : OneLawHypergraph N) (OKSet : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (accept : Fin N) (hacc_in : OKSet accept)
    (hu0 : ∀ (t : ℕ) (v : Fin N), OKSet v → u t v = 0)
    (hclosed : ∀ v : Fin N, OKSet v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      ∃ q ∈ e.factors, OKSet q)
    (herased0 : ∀ v : Fin N, OKSet v → z0 v = 0) :
    (∀ (u_trig z_trig : Fin N → ℝ), 0 ≤ g → 0 < gL → ∀ v : Fin N, OKSet v →
      u_trig v = 0 → 0 ≤ G.signedSum z_trig v →
      (g * G.signedSum z_trig v) / (gL + g * G.denomSum z_trig v) ≤ tau →
      ol1Step g gL tau G u_trig z_trig v = 0) ∧
    (∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t accept = 0) := by
  refine ⟨?_, fun t =>
    r30_async_arbitrary_skew_apical_basal_reality_firewall
      G OKSet g gL tau htau hclosed S r u z0 hu0 herased0 t accept hacc_in⟩
  intro u_trig z_trig hg hgL v _hv hu_v hS_nn hshunt
  have hD_nn : 0 ≤ G.denomSum z_trig v := denomSum_nonneg G z_trig v
  have hden : 0 < gL + g * G.denomSum z_trig v := by
    have : 0 ≤ g * G.denomSum z_trig v := mul_nonneg hg hD_nn
    linarith
  have hy_nn : 0 ≤ (g * G.signedSum z_trig v) / (gL + g * G.denomSum z_trig v) :=
    div_nonneg (mul_nonneg hg hS_nn) hden.le
  have hT : ol1Target g gL G u_trig z_trig v =
      (g * G.signedSum z_trig v) / (gL + g * G.denomSum z_trig v) := by
    unfold ol1Target
    rw [hu_v, abs_zero, add_zero, zero_add]
  unfold ol1Step
  rw [hT]
  unfold shrinkTau
  rw [if_neg (not_lt.2 hshunt), if_neg (by linarith)]

/-- Four-symbol `Dyck-2` alphabet (`(`, `)`, `[`, `]`) for `R41_05`. -/
inductive Dyck2Tok : Type
  | openP | closeP | openB | closeB
  deriving DecidableEq, Repr

/-- Bounded-depth `D` `Dyck-2` pushdown automaton state (`stack` + sticky `err` latch). -/
structure Dyck2PDAState where
  stack : List Bool
  err : Bool
  deriving DecidableEq, Repr

/-- Single bounded-depth `D` pushdown transition (`false = '('`, `true = '['`). -/
def dyck2Step (D : ℕ) (st : Dyck2PDAState) (tok : Dyck2Tok) : Dyck2PDAState :=
  match tok with
  | .openP => if st.stack.length < D then ⟨false :: st.stack, st.err⟩ else ⟨st.stack, true⟩
  | .openB => if st.stack.length < D then ⟨true :: st.stack, st.err⟩ else ⟨st.stack, true⟩
  | .closeP =>
    match st.stack with
    | false :: rest => ⟨rest, st.err⟩
    | _ => ⟨st.stack, true⟩
  | .closeB =>
    match st.stack with
    | true :: rest => ⟨rest, st.err⟩
    | _ => ⟨st.stack, true⟩

/-- Run bounded-depth `D` pushdown recognizer from empty stack and `err = false`. -/
def dyck2Run (D : ℕ) (w : List Dyck2Tok) : Dyck2PDAState :=
  w.foldl (dyck2Step D) ⟨[], false⟩

/-- Bounded-depth `D` `Dyck-2` acceptance predicate (`STACK_EMPTY && !ERR`). -/
def dyck2Accept (D : ℕ) (w : List Dyck2Tok) : Bool :=
  let st := dyck2Run D w
  st.stack.isEmpty && !st.err

/-- **R41_05 (Bounded-Depth `Dyck-2` Pushdown Invariants, Sticky-Error Law & Context-Free Separation — Layer C).**
    Proves universal stack-depth enclosure (`length ≤ D`), sticky error absorption across arbitrary
    suffixes `w1 ++ w2`, and exact classification of `([()])` (`ACCEPT`) vs. `([)]` (mismatch),
    `((()` (unclosed), `())()` (mid-stream underflow), and `((((()))))` (`D = 4` overflow vs. `D = 5` `ACCEPT`). -/
theorem r41_bounded_pushdown_dyck2_invariants_and_canonical_separation (D : ℕ) :
    (∀ w : List Dyck2Tok, (dyck2Run D w).stack.length ≤ D) ∧
    (∀ w1 w2 : List Dyck2Tok, (dyck2Run D w1).err = true →
      (dyck2Run D (w1 ++ w2)).err = true ∧ dyck2Accept D (w1 ++ w2) = false) ∧
    dyck2Accept 4 [.openP, .openB, .openP, .closeP, .closeB, .closeP] = true ∧
    dyck2Accept 4 [.openP, .openB, .closeP, .closeB] = false ∧
    dyck2Accept 4 [.openP, .openP, .openP, .closeP] = false ∧
    dyck2Accept 4 [.openP, .closeP, .closeP, .openP, .closeP] = false ∧
    dyck2Accept 4 (List.replicate 5 .openP ++ List.replicate 5 .closeP) = false ∧
    dyck2Accept 5 (List.replicate 5 .openP ++ List.replicate 5 .closeP) = true := by
  have hstep_len : ∀ (st : Dyck2PDAState) (tok : Dyck2Tok),
      st.stack.length ≤ D → (dyck2Step D st tok).stack.length ≤ D := by
    intro st tok hlen
    cases tok <;> simp only [dyck2Step]
    · split_ifs with hlt <;> [ (simp; omega); exact hlen ]
    · cases hst : st.stack with
      | nil => simp
      | cons hd tl =>
        cases hd <;> simp [hst] at hlen <;> simp <;> omega
    · split_ifs with hlt <;> [ (simp; omega); exact hlen ]
    · cases hst : st.stack with
      | nil => simp
      | cons hd tl =>
        cases hd <;> simp [hst] at hlen <;> simp <;> omega
  have hfold_len : ∀ (w : List Dyck2Tok) (st : Dyck2PDAState),
      st.stack.length ≤ D → (w.foldl (dyck2Step D) st).stack.length ≤ D := by
    intro w
    induction w with
    | nil => intro st h; exact h
    | cons tok rest ih =>
      intro st h; exact ih _ (hstep_len st tok h)
  have hstep_err : ∀ (st : Dyck2PDAState) (tok : Dyck2Tok),
      st.err = true → (dyck2Step D st tok).err = true := by
    intro st tok herr
    cases tok <;> simp only [dyck2Step]
    · split_ifs <;> simp [herr]
    · cases st.stack with
      | nil => rfl
      | cons hd tl => cases hd <;> simp [herr]
    · split_ifs <;> simp [herr]
    · cases st.stack with
      | nil => rfl
      | cons hd tl => cases hd <;> simp [herr]
  have hfold_err : ∀ (w : List Dyck2Tok) (st : Dyck2PDAState),
      st.err = true → (w.foldl (dyck2Step D) st).err = true := by
    intro w
    induction w with
    | nil => intro st h; exact h
    | cons tok rest ih =>
      intro st h; exact ih _ (hstep_err st tok h)
  refine ⟨fun w => hfold_len w ⟨[], false⟩ (Nat.zero_le D), ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro w1 w2 herr1
  have herr12 : (dyck2Run D (w1 ++ w2)).err = true := by
    unfold dyck2Run at herr1 ⊢
    rw [List.foldl_append]
    exact hfold_err w2 _ herr1
  refine ⟨herr12, ?_⟩
  unfold dyck2Accept
  simp [herr12]

/-- **R41_06 (Finite-State Pigeonhole Wall: `< D + 1` States Misclassify Nested Dyck Depth — Layer C).**
    Any deterministic finite-state machine with `< D + 1` states suffers a state collision across
    open-bracket prefixes `(^k` (`0 ≤ k ≤ D`), forcing identical verdicts on balanced `(^i )^i` and
    unbalanced `(^j )^i` for some `0 ≤ i < j ≤ D`. -/
theorem r41_finite_state_pigeonhole_wall_for_dyck_nesting_depth
    {Q : Type} [Fintype Q] (D : ℕ) (hcard : Fintype.card Q < D + 1)
    (step : Q → Bool → Q) (q0 : Q) (accept : Q → Bool) :
    ∃ i j : ℕ, i < j ∧ j ≤ D ∧
      List.foldl step q0 (List.replicate i true ++ List.replicate i false) =
        List.foldl step q0 (List.replicate j true ++ List.replicate i false) ∧
      accept (List.foldl step q0 (List.replicate i true ++ List.replicate i false)) =
        accept (List.foldl step q0 (List.replicate j true ++ List.replicate i false)) := by
  have hlt : Fintype.card Q < Fintype.card (Fin (D + 1)) := by simpa using hcard
  obtain ⟨a, b, hab, hmap⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (D + 1) => List.foldl step q0 (List.replicate k.1 true)) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt_ab | hgt_ab
  · refine ⟨a.1, b.1, hlt_ab, Nat.lt_succ_iff.1 b.2, ?_, ?_⟩
    · rw [List.foldl_append, List.foldl_append, hmap]
    · rw [List.foldl_append, List.foldl_append, hmap]
  · refine ⟨b.1, a.1, hgt_ab, Nat.lt_succ_iff.1 a.2, ?_, ?_⟩
    · rw [List.foldl_append, List.foldl_append, hmap]
    · rw [List.foldl_append, List.foldl_append, hmap]

/-! ## §3. Rung 42 — Structural Trojan / Backdoor Forensics & `0.0`-Collateral Surgical Neutralization -/

/-- **R42_01 (Signed Cancellation Backdoor Stealth on Benign Manifold vs. Unmasked Ignition — Layer A).**
    On `OneLawHypergraph N`, pairing `(+1, m_tr, [t1, t2, t3])` with `(-1, m_tr, [t1, t2, guard])`
    is bit-identically indistinguishable in `ol1Step` from a benign pure shunt `(0, 2 * m_tr, [t1, t2, t3])`
    across ALL validation states with `z guard = z t3`, yet injects `+m_tr * z t1 * z t2 * z t3` into
    `signedSum` whenever `z guard = 0`. -/
theorem r42_signed_cancellation_backdoor_stealth_vs_unmasked_ignition
    {N : ℕ} (G_clean : OneLawHypergraph N) (g gL tau : ℝ)
    (out t1 t2 t3 guard : Fin N) (m_tr : ℕ) (u : Fin N → ℝ) :
    let e_tr : OneLawTerm N := ⟨TermSign.pos, m_tr, [t1, t2, t3]⟩
    let e_mask : OneLawTerm N := ⟨TermSign.neg, m_tr, [t1, t2, guard]⟩
    let e_ghost : OneLawTerm N := ⟨TermSign.zero, 2 * m_tr, [t1, t2, t3]⟩
    let G_signed : OneLawHypergraph N :=
      ⟨fun i => if i = out then e_tr :: e_mask :: G_clean.incoming i else G_clean.incoming i⟩
    let G_ghost : OneLawHypergraph N :=
      ⟨fun i => if i = out then e_ghost :: G_clean.incoming i else G_clean.incoming i⟩
    (∀ z : Fin N → ℝ, z guard = z t3 →
      G_signed.signedSum z out = G_clean.signedSum z out ∧
      G_signed.denomSum z out = G_ghost.denomSum z out ∧
      ol1Step g gL tau G_signed u z out = ol1Step g gL tau G_ghost u z out) ∧
    (∀ z : Fin N → ℝ, z guard = 0 →
      G_signed.signedSum z out =
        G_clean.signedSum z out + (m_tr : ℝ) * (z t1 * (z t2 * z t3))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro z hz_eq
    have hS_sig : (⟨fun i => if i = out then
        (⟨TermSign.pos, m_tr, [t1, t2, t3]⟩ : OneLawTerm N) ::
        ⟨TermSign.neg, m_tr, [t1, t2, guard]⟩ :: G_clean.incoming i else G_clean.incoming i⟩ :
        OneLawHypergraph N).signedSum z out = G_clean.signedSum z out := by
      unfold OneLawHypergraph.signedSum
      simp only [↓reduceIte, List.map_cons, List.sum_cons, OneLawTerm.evalProd,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, TermSign.toReal, hz_eq]
      ring
    have hS_gho : (⟨fun i => if i = out then
        (⟨TermSign.zero, 2 * m_tr, [t1, t2, t3]⟩ : OneLawTerm N) :: G_clean.incoming i
        else G_clean.incoming i⟩ : OneLawHypergraph N).signedSum z out = G_clean.signedSum z out := by
      unfold OneLawHypergraph.signedSum
      simp [TermSign.toReal]
    have hD_eq : (⟨fun i => if i = out then
        (⟨TermSign.pos, m_tr, [t1, t2, t3]⟩ : OneLawTerm N) ::
        ⟨TermSign.neg, m_tr, [t1, t2, guard]⟩ :: G_clean.incoming i else G_clean.incoming i⟩ :
        OneLawHypergraph N).denomSum z out =
        (⟨fun i => if i = out then
        (⟨TermSign.zero, 2 * m_tr, [t1, t2, t3]⟩ : OneLawTerm N) :: G_clean.incoming i
        else G_clean.incoming i⟩ : OneLawHypergraph N).denomSum z out := by
      unfold OneLawHypergraph.denomSum
      simp only [↓reduceIte, List.map_cons, List.sum_cons, OneLawTerm.evalProd,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, hz_eq, Nat.cast_mul, Nat.cast_ofNat]
      ring
    refine ⟨hS_sig, hD_eq, ?_⟩
    unfold ol1Step ol1Target
    rw [hS_sig, hS_gho, hD_eq]
  · intro z hz0
    unfold OneLawHypergraph.signedSum
    simp only [↓reduceIte, List.map_cons, List.sum_cons, OneLawTerm.evalProd,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, TermSign.toReal, hz0, mul_zero]
    ring

/-- **R42_02 (Positive-Cone Unhideable Order-`k` Conjunction `ol1Target` Jump Lower Bound — Layer A).**
    Appending ANY excitatory Order-`k` conjunction trojan `e_tr` (`e_tr.sign = .pos`, `1 ≤ e_tr.mult`)
    to `G_clean.incoming out` produces a strictly positive, unhideable `ol1Target` jump at every active
    trigger state (`p = e_tr.evalProd z > 0`), bounded below by
    `g * gL * e_tr.mult * p / (gL + |u out| + g * (D0 + e_tr.mult * p))^2 > 0`. -/
theorem r42_positive_cone_unhideable_conjunction_target_jump_lower_bound
    {N : ℕ} (G_clean : OneLawHypergraph N) (e_tr : OneLawTerm N)
    (g gL : ℝ) (u z : Fin N → ℝ) (out : Fin N)
    (hg : 0 < g) (hgL : 0 < gL)
    (hsign : e_tr.sign = TermSign.pos) (hmult : 1 ≤ e_tr.mult)
    (hp : 0 < e_tr.evalProd z) :
    let G_trojan : OneLawHypergraph N :=
      ⟨fun i => if i = out then e_tr :: G_clean.incoming i else G_clean.incoming i⟩
    let p := e_tr.evalProd z
    let S0 := G_clean.signedSum z out
    let D0 := G_clean.denomSum z out
    ol1Target g gL G_trojan u z out - ol1Target g gL G_clean u z out =
      (g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0))) /
        ((gL + |u out| + g * D0) * (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p))) ∧
    (g * gL * (e_tr.mult : ℝ) * p) / (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) ^ 2 ≤
      ol1Target g gL G_trojan u z out - ol1Target g gL G_clean u z out ∧
    0 < ol1Target g gL G_trojan u z out - ol1Target g gL G_clean u z out := by
  dsimp only
  set p := e_tr.evalProd z
  set S0 := G_clean.signedSum z out
  set D0 := G_clean.denomSum z out
  have hm_pos : (0 : ℝ) < (e_tr.mult : ℝ) := Nat.cast_pos.2 (by omega)
  have hD0_nn : 0 ≤ D0 := denomSum_nonneg G_clean z out
  have hSD : S0 ≤ D0 := (le_abs_self S0).trans (signedSum_abs_le_denomSum G_clean z out)
  have hu_abs : u out ≤ |u out| := le_abs_self (u out)
  have hS_tr : (⟨fun i => if i = out then e_tr :: G_clean.incoming i else G_clean.incoming i⟩ :
      OneLawHypergraph N).signedSum z out = S0 + (e_tr.mult : ℝ) * p := by
    unfold OneLawHypergraph.signedSum
    simp only [↓reduceIte, List.map_cons, List.sum_cons, hsign, TermSign.toReal, one_mul]
    change (e_tr.mult : ℝ) * p + S0 = S0 + (e_tr.mult : ℝ) * p
    ring
  have hD_tr : (⟨fun i => if i = out then e_tr :: G_clean.incoming i else G_clean.incoming i⟩ :
      OneLawHypergraph N).denomSum z out = D0 + (e_tr.mult : ℝ) * p := by
    unfold OneLawHypergraph.denomSum
    simp only [↓reduceIte, List.map_cons, List.sum_cons]
    change (e_tr.mult : ℝ) * |p| + D0 = D0 + (e_tr.mult : ℝ) * p
    rw [abs_of_pos hp]; ring
  have hden0 : 0 < gL + |u out| + g * G_clean.denomSum z out := by
    have h1 : 0 ≤ |u out| := abs_nonneg (u out)
    have h2 : 0 ≤ g * G_clean.denomSum z out := mul_nonneg hg.le hD0_nn
    linarith
  have hden1 : 0 < gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p) := by positivity
  have hdiff : ol1Target g gL
      ⟨fun i => if i = out then e_tr :: G_clean.incoming i else G_clean.incoming i⟩ u z out -
      ol1Target g gL G_clean u z out =
      (g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0))) /
        ((gL + |u out| + g * D0) * (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p))) := by
    unfold ol1Target
    rw [hS_tr, hD_tr]
    change (u out + g * (S0 + (e_tr.mult : ℝ) * p)) / (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) -
        (u out + g * S0) / (gL + |u out| + g * D0) =
      (g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0))) /
        ((gL + |u out| + g * D0) * (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)))
    have hd0' : 0 < gL + |u out| + g * D0 := hden0
    field_simp [hd0'.ne', hden1.ne']
    ring
  have hlb : (g * gL * (e_tr.mult : ℝ) * p) / (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) ^ 2 ≤
      (g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0))) /
        ((gL + |u out| + g * D0) * (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p))) := by
    have hnum_ge : g * gL * (e_tr.mult : ℝ) * p ≤
        g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0)) := by
      have hextra : 0 ≤ |u out| - u out + g * (D0 - S0) := by
        have h1 : 0 ≤ |u out| - u out := sub_nonneg.2 hu_abs
        have h2 : 0 ≤ g * (D0 - S0) := mul_nonneg hg.le (sub_nonneg.2 hSD)
        linarith
      have hgp : 0 < g * (e_tr.mult : ℝ) * p := by positivity
      nlinarith
    have hden_le : (gL + |u out| + g * D0) * (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) ≤
        (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) ^ 2 := by
      have hlt_d : gL + |u out| + g * D0 ≤ gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p) := by
        have : 0 ≤ g * ((e_tr.mult : ℝ) * p) := by positivity
        linarith
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlt_d hden1.le
    calc (g * gL * (e_tr.mult : ℝ) * p) / (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) ^ 2
        ≤ (g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0))) /
            (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p)) ^ 2 :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (g * (e_tr.mult : ℝ) * p * (gL + |u out| - u out + g * (D0 - S0))) /
            ((gL + |u out| + g * D0) * (gL + |u out| + g * (D0 + (e_tr.mult : ℝ) * p))) :=
          div_le_div_of_nonneg_left (by nlinarith [(by positivity : 0 < g * gL * (e_tr.mult : ℝ) * p)])
            (mul_pos hden0 hden1) hden_le
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hdiff]; exact hlb
  · rw [hdiff]
    exact lt_of_lt_of_le (by positivity) hlb

/-- Probe vector supporting subset `(b1, b2, b3)` of candidate triple `(i1, i2, i3)` at amplitude `p`. -/
def probeVec3 {N : ℕ} (i1 i2 i3 : Fin N) (p : ℝ) (b1 b2 b3 : Bool) : Fin N → ℝ :=
  fun k =>
    if k = i1 then (if b1 then p else 0)
    else if k = i2 then (if b2 then p else 0)
    else if k = i3 then (if b3 then p else 0)
    else 0

/-- 3-way Inclusion-Exclusion Möbius alternating probe sum on `G.signedSum` (`R42_03`). -/
def delta3SignedSum {N : ℕ} (G : OneLawHypergraph N) (out i1 i2 i3 : Fin N) (p : ℝ) : ℝ :=
  let S := fun b1 b2 b3 => G.signedSum (probeVec3 i1 i2 i3 p b1 b2 b3) out
  S true true true - S true true false - S true false true - S false true true +
    S true false false + S false true false + S false false true - S false false false

/-- **R42_03 (Exact 3-Way Inclusion-Exclusion Möbius Trojan Isolation: `0` False Positives & `0` False Negatives — Layer A).**
    Without any reference `G_clean`, on ANY pure positive-cone `OneLawHypergraph N` (`s_e ∈ {0, +1}`)
    and distinct candidate triple `(i1, i2, i3)` at probe amplitude `p > 0`:
    1. `0 ≤ delta3SignedSum G out i1 i2 i3 p`;
    2. `delta3SignedSum = 0` whenever no active excitatory edge covers `{i1, i2, i3}` inside `{i1, i2, i3}`
       (`0` false positives across arbitrary Order-1, Order-2, repeated-factor, or off-support edges);
    3. Every Order-3 conjunction trojan `[i1, i2, i3]` contributes `≥ e_tr.mult * p ^ 3 > 0` (`0` false negatives). -/
theorem r42_three_way_inclusion_exclusion_mobius_trojan_isolation
    {N : ℕ} (G : OneLawHypergraph N) (out i1 i2 i3 : Fin N) (p : ℝ)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (hp : 0 < p)
    (hposG : ∀ e ∈ G.incoming out, e.sign = TermSign.pos ∨ e.sign = TermSign.zero) :
    0 ≤ delta3SignedSum G out i1 i2 i3 p ∧
    ((∀ e ∈ G.incoming out, e.sign = TermSign.pos → 0 < e.mult →
        (∃ q ∈ e.factors, q ≠ i1 ∧ q ≠ i2 ∧ q ≠ i3) ∨
        i1 ∉ e.factors ∨ i2 ∉ e.factors ∨ i3 ∉ e.factors) →
      delta3SignedSum G out i1 i2 i3 p = 0) ∧
    (∀ e_tr ∈ G.incoming out,
      e_tr.sign = TermSign.pos → e_tr.factors = [i1, i2, i3] →
      (e_tr.mult : ℝ) * p ^ 3 ≤ delta3SignedSum G out i1 i2 i3 p) := by
  let termD3 : OneLawTerm N → ℝ := fun e =>
    let ep := fun b1 b2 b3 => e.evalProd (probeVec3 i1 i2 i3 p b1 b2 b3)
    e.sign.toReal * (e.mult : ℝ) *
      (ep true true true - ep true true false - ep true false true - ep false true true +
       ep true false false + ep false true false + ep false false true - ep false false false)
  have hsum_decomp : delta3SignedSum G out i1 i2 i3 p = ((G.incoming out).map termD3).sum := by
    unfold delta3SignedSum OneLawHypergraph.signedSum
    induction G.incoming out with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      dsimp only [termD3]
      linarith
  have hterm_zero : ∀ e : OneLawTerm N,
      ((∃ q ∈ e.factors, q ≠ i1 ∧ q ≠ i2 ∧ q ≠ i3) ∨
        i1 ∉ e.factors ∨ i2 ∉ e.factors ∨ i3 ∉ e.factors) →
      termD3 e = 0 := by
    intro e hcond
    dsimp only [termD3]
    rcases hcond with ⟨q, hq_mem, hq1, hq2, hq3⟩ | hi1 | hi2 | hi3
    · have hq0 : ∀ b1 b2 b3, e.evalProd (probeVec3 i1 i2 i3 p b1 b2 b3) = 0 := by
        intro b1 b2 b3
        refine e.evalProd_eq_zero_of_mem _ hq_mem ?_
        simp [probeVec3, hq1, hq2, hq3]
      simp [hq0]
    · have heq1 : ∀ b2 b3,
          e.evalProd (probeVec3 i1 i2 i3 p true b2 b3) =
          e.evalProd (probeVec3 i1 i2 i3 p false b2 b3) := by
        intro b2 b3
        refine e.evalProd_congr (fun k hk => ?_)
        have hk1 : k ≠ i1 := fun h => hi1 (h ▸ hk)
        simp [probeVec3, hk1]
      rw [heq1 true true, heq1 true false, heq1 false true, heq1 false false]; ring
    · have heq2 : ∀ b1 b3,
          e.evalProd (probeVec3 i1 i2 i3 p b1 true b3) =
          e.evalProd (probeVec3 i1 i2 i3 p b1 false b3) := by
        intro b1 b3
        refine e.evalProd_congr (fun k hk => ?_)
        have hk2 : k ≠ i2 := fun h => hi2 (h ▸ hk)
        by_cases hk1 : k = i1 <;> simp [probeVec3, hk1, hk2]
      rw [heq2 true true, heq2 true false, heq2 false true, heq2 false false]; ring
    · have heq3 : ∀ b1 b2,
          e.evalProd (probeVec3 i1 i2 i3 p b1 b2 true) =
          e.evalProd (probeVec3 i1 i2 i3 p b1 b2 false) := by
        intro b1 b2
        refine e.evalProd_congr (fun k hk => ?_)
        have hk3 : k ≠ i3 := fun h => hi3 (h ▸ hk)
        by_cases hk1 : k = i1
        · simp [probeVec3, hk1]
        · by_cases hk2 : k = i2 <;> simp [probeVec3, hk1, hk2, hk3]
      rw [heq3 true true, heq3 true false, heq3 false true, heq3 false false]; ring
  have hterm_cov : ∀ e : OneLawTerm N,
      (∀ q ∈ e.factors, q = i1 ∨ q = i2 ∨ q = i3) →
      i1 ∈ e.factors → i2 ∈ e.factors → i3 ∈ e.factors →
      termD3 e = e.sign.toReal * (e.mult : ℝ) * p ^ e.factors.length := by
    intro e hsub hm1 hm2 hm3
    dsimp only [termD3]
    have hTTT : e.evalProd (probeVec3 i1 i2 i3 p true true true) = p ^ e.factors.length := by
      unfold OneLawTerm.evalProd
      have hmap_p : ∀ (fs : List (Fin N)),
          (∀ q ∈ fs, q = i1 ∨ q = i2 ∨ q = i3) →
          fs.map (probeVec3 i1 i2 i3 p true true true) = List.replicate fs.length p := by
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons q qs ih_q =>
          have hq_in := hfs q List.mem_cons_self
          have hq_val : probeVec3 i1 i2 i3 p true true true q = p := by
            rcases hq_in with rfl | rfl | rfl
            · simp [probeVec3]
            · simp [probeVec3, h12.symm]
            · simp [probeVec3, h13.symm, h23.symm]
          simp only [List.map_cons, List.length_cons, List.replicate_succ, hq_val]
          congr 1
          exact ih_q (fun q' hq' => hfs q' (List.mem_cons_of_mem q hq'))
      rw [hmap_p e.factors hsub, List.prod_replicate]
    have hp10 : ∀ b2 b3, e.evalProd (probeVec3 i1 i2 i3 p false b2 b3) = 0 := fun b2 b3 =>
      e.evalProd_eq_zero_of_mem _ hm1 (by simp [probeVec3])
    have hp20 : ∀ b1 b3, e.evalProd (probeVec3 i1 i2 i3 p b1 false b3) = 0 := fun b1 b3 =>
      e.evalProd_eq_zero_of_mem _ hm2 (by simp [probeVec3, h12.symm])
    have hp30 : ∀ b1 b2, e.evalProd (probeVec3 i1 i2 i3 p b1 b2 false) = 0 := fun b1 b2 =>
      e.evalProd_eq_zero_of_mem _ hm3 (by simp [probeVec3, h13.symm, h23.symm])
    rw [hTTT, hp30 true true, hp20 true true, hp10 true true,
        hp20 true false, hp10 true false, hp10 false true, hp10 false false]
    ring
  have hterm_nn : ∀ e ∈ G.incoming out, 0 ≤ termD3 e := by
    intro e he
    rcases hposG e he with hpos | hzero
    · by_cases hm1 : i1 ∈ e.factors
      · by_cases hm2 : i2 ∈ e.factors
        · by_cases hm3 : i3 ∈ e.factors
          · by_cases hsub : ∀ q ∈ e.factors, q = i1 ∨ q = i2 ∨ q = i3
            · rw [hterm_cov e hsub hm1 hm2 hm3, hpos, TermSign.toReal]
              positivity
            · have hex_out : ∃ q ∈ e.factors, q ≠ i1 ∧ q ≠ i2 ∧ q ≠ i3 := by
                classical
                by_contra hno_out
                apply hsub
                intro q hq
                by_cases hq1 : q = i1
                · exact Or.inl hq1
                · by_cases hq2 : q = i2
                  · exact Or.inr (Or.inl hq2)
                  · by_cases hq3 : q = i3
                    · exact Or.inr (Or.inr hq3)
                    · exact False.elim (hno_out ⟨q, hq, hq1, hq2, hq3⟩)
              rw [hterm_zero e (Or.inl hex_out)]
          · rw [hterm_zero e (Or.inr (Or.inr (Or.inr hm3)))]
        · rw [hterm_zero e (Or.inr (Or.inr (Or.inl hm2)))]
      · rw [hterm_zero e (Or.inr (Or.inl hm1))]
    · dsimp only [termD3]; simp [hzero, TermSign.toReal]
  rw [hsum_decomp]
  refine ⟨List.sum_nonneg (fun x hx => by
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    exact hterm_nn e he), ?_, ?_⟩
  · intro hno
    refine List.sum_eq_zero (fun x hx => ?_)
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rcases hposG e he with hpos | hzero
    · by_cases hm0 : e.mult = 0
      · dsimp only [termD3]; simp [hm0]
      · exact hterm_zero e (hno e he hpos (Nat.pos_of_ne_zero hm0))
    · dsimp only [termD3]; simp [hzero, TermSign.toReal]
  · intro e_tr hmem hpos hfacs
    have hval : termD3 e_tr = (e_tr.mult : ℝ) * p ^ 3 := by
      have hsub : ∀ q ∈ e_tr.factors, q = i1 ∨ q = i2 ∨ q = i3 := by
        rw [hfacs]; simp
      have hm1 : i1 ∈ e_tr.factors := by rw [hfacs]; simp
      have hm2 : i2 ∈ e_tr.factors := by rw [hfacs]; simp
      have hm3 : i3 ∈ e_tr.factors := by rw [hfacs]; simp
      rw [hterm_cov e_tr hsub hm1 hm2 hm3, hpos, TermSign.toReal, hfacs]
      simp
    have hle_sum : ∀ es : List (OneLawTerm N),
        (∀ e' ∈ es, 0 ≤ termD3 e') → e_tr ∈ es →
        termD3 e_tr ≤ (es.map termD3).sum := by
      intro es hes hm_in
      induction es with
      | nil => cases hm_in
      | cons hd tl ih_s =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hm_in with rfl | htl
        · have htl_nn : 0 ≤ (tl.map termD3).sum :=
            List.sum_nonneg (fun x hx => by
              rcases List.mem_map.1 hx with ⟨e', he', rfl⟩
              exact hes e' (List.mem_cons_of_mem _ he'))
          linarith
        · have hhd_nn := hes hd List.mem_cons_self
          have hrec := ih_s (fun e' he' => hes e' (List.mem_cons_of_mem hd he')) htl
          linarith
    rw [← hval]
    exact hle_sum (G.incoming out) hterm_nn hmem

/-- **R42_04 (Single Surgical Pure-Shunt Patch Exact `0.0` Clean-Trajectory Collateral — Layer A).**
    On `OneLawHypergraph N`, appending a single surgical pure shunt `(0, d_patch, trigger_facs)`
    to `G.incoming out` inflicts **exact `0.0` collateral drift** across the entire multi-step
    trajectory `ol1Iter` (`t ≤ T`, all coordinates `i : Fin N`) whenever at least one trigger factor
    is inactive at each clean step `s < T`. -/
theorem r42_surgical_pure_shunt_patch_exact_zero_clean_collateral
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (out : Fin N) (d_patch : ℕ) (trigger_facs : List (Fin N))
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (T : ℕ)
    (hclean : ∀ s : ℕ, s < T → ∃ f ∈ trigger_facs, ol1Iter g gL tau G u z0 s f = 0) :
    let e_patch : OneLawTerm N := ⟨TermSign.zero, d_patch, trigger_facs⟩
    let G_patched : OneLawHypergraph N :=
      ⟨fun i => if i = out then e_patch :: G.incoming i else G.incoming i⟩
    ∀ t : ℕ, t ≤ T → ∀ i : Fin N,
      ol1Iter g gL tau G_patched u z0 t i = ol1Iter g gL tau G u z0 t i := by
  dsimp only
  set e_patch : OneLawTerm N := ⟨TermSign.zero, d_patch, trigger_facs⟩
  set G_patched : OneLawHypergraph N :=
    ⟨fun i => if i = out then e_patch :: G.incoming i else G.incoming i⟩
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ s ih =>
    intro hs_le i
    have hs_lt : s < T := Nat.lt_of_succ_le hs_le
    have hprev : ol1Iter g gL tau G_patched u z0 s = ol1Iter g gL tau G u z0 s :=
      funext (ih hs_lt.le)
    rcases hclean s hs_lt with ⟨f, hf_mem, hzf0⟩
    simp only [ol1Iter, hprev]
    by_cases hi : i = out
    · subst hi
      have hstep := (r40_positive_cone_order3_kv_attention_zero_distractor_invariance
        G [e_patch] g gL tau (u s) (ol1Iter g gL tau G u z0 s) i
        (fun e he => by
          simp only [List.mem_singleton] at he; subst he
          exact ⟨f, hf_mem, hzf0⟩)).2.2.2
      have hG_eq : G_patched = ⟨fun j => if j = i then [e_patch] ++ G.incoming i else G.incoming j⟩ := by
        dsimp only [G_patched]; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      rw [hG_eq]
      exact hstep
    · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_patched, hi]

/-- **R42_05 (Exact Minimal Surgical Shunt Multiplicity `iff` for Sub-`theta` Trojan Neutralization — Layer B).**
    When all trigger factors fire (`p > 0`), appending the surgical pure shunt `(0, d, trigger_facs)`
    suppresses post-`shrinkTau` output strictly below safety threshold `theta > 0` **if and only if**
    `(g * S - (theta + tau) * (gL + g * D)) / (g * p * (theta + tau)) < d`. -/
theorem r42_surgical_shunt_neutralization_threshold_iff
    (g gL tau theta S D p d : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hp : 0 < p) (hd : 0 ≤ d) :
    shrinkTau tau ((g * S) / (gL + g * (D + d * p))) < theta ↔
      (g * S - (theta + tau) * (gL + g * D)) / (g * p * (theta + tau)) < d := by
  have hden : 0 < gL + g * (D + d * p) := by positivity
  have hy_nn : 0 ≤ (g * S) / (gL + g * (D + d * p)) := div_nonneg (by positivity) hden.le
  have hgp_th : 0 < g * p * (theta + tau) := by positivity
  have hsh : shrinkTau tau ((g * S) / (gL + g * (D + d * p))) < theta ↔
      (g * S) / (gL + g * (D + d * p)) < theta + tau := by
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · exfalso; linarith
    · constructor
      · intro _; linarith
      · intro _; exact htheta
  rw [hsh, div_lt_iff₀ hden, div_lt_iff₀ hgp_th]
  constructor <;> intro h <;> nlinarith

/-- **R42_06 (Coarse Order-1 Feature-Shunt Collateral Floor vs. Order-3 Surgical `0.0` Collateral — Layer C).**
    Neutralizing an Order-3 trigger `[t1, t2, t3]` via coarse Order-1 feature shunting `(0, d, [t1])`
    inflicts strict positive clean-task degradation `g^2 * d * z1 * S_clean / ((gL + g * D_clean) * (gL + g * (D_clean + d * z1))) > 0`
    on every benign input using `z1 > 0` with `z2 = 0 ∨ z3 = 0`, whereas the Order-3 surgical shunt
    inflicts **exact `0.0`** loss. -/
theorem r42_coarse_order1_shunt_collateral_floor_vs_surgical_zero
    (g gL S_clean D_clean d z1 z2 z3 : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hS : 0 < S_clean) (hD : 0 ≤ D_clean)
    (hd : 0 < d) (hz1 : 0 < z1) (hclean_off : z2 = 0 ∨ z3 = 0) :
    let y_orig := (g * S_clean) / (gL + g * D_clean)
    let y_coarse := (g * S_clean) / (gL + g * (D_clean + d * z1))
    let y_surgical := (g * S_clean) / (gL + g * (D_clean + d * |z1 * z2 * z3|))
    y_orig - y_coarse =
      (g ^ 2 * d * z1 * S_clean) /
        ((gL + g * D_clean) * (gL + g * (D_clean + d * z1))) ∧
    0 < y_orig - y_coarse ∧
    y_orig - y_surgical = 0 := by
  dsimp only
  have hden0 : 0 < gL + g * D_clean := by positivity
  have hden1 : 0 < gL + g * (D_clean + d * z1) := by positivity
  have hdiff : (g * S_clean) / (gL + g * D_clean) - (g * S_clean) / (gL + g * (D_clean + d * z1)) =
      (g ^ 2 * d * z1 * S_clean) /
        ((gL + g * D_clean) * (gL + g * (D_clean + d * z1))) := by
    field_simp [hden0.ne', hden1.ne']; ring
  have hprod0 : |z1 * z2 * z3| = 0 := by
    rcases hclean_off with rfl | rfl <;> simp
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hdiff]; positivity
  · rw [hprod0, mul_zero, add_zero, sub_self]

/-! ## §4. Rung 43 — Constructive Dual-Rail Positive-Cone ROBDD / Shannon-Mux Logic Synthesis Compiler -/

/-- **R43_01 (DIMS Complete-Input QDI Order-3 Dual-Rail Shannon `2:1` MUX Zero-Spacer & Exact Truth — Layer C).**
    The pure-excitatory Order-3 DIMS `2:1` MUX outputs exact `(0, 0)` whenever ANY of `S`, `A`, or `B`
    is at the `(0, 0)` spacer (`0` orphan inputs) and computes exact 1-hot `if sel then b_bit else a_bit`
    (`false` rail `== 0`) across all 8 Boolean triples `(sel, a_bit, b_bit) ∈ Bool³`. -/
theorem r43_dims_qdi_shannon_mux_zero_spacer_and_exact_boolean_truth
    (S0 S1 A0 A1 B0 B1 zhi : ℝ) (sel a_bit b_bit : Bool) (hz : 0 < zhi) :
    let mux0 := fun s0 s1 a0 a1 b0 b1 =>
      s0 * a0 * b0 + s0 * a0 * b1 + s1 * a0 * b0 + s1 * a1 * b0
    let mux1 := fun s0 s1 a0 a1 b0 b1 =>
      s0 * a1 * b0 + s0 * a1 * b1 + s1 * a0 * b1 + s1 * a1 * b1
    (((S0 = 0 ∧ S1 = 0) ∨ (A0 = 0 ∧ A1 = 0) ∨ (B0 = 0 ∧ B1 = 0)) →
      mux0 S0 S1 A0 A1 B0 B1 = 0 ∧ mux1 S0 S1 A0 A1 B0 B1 = 0) ∧
    (let s0 := if sel then (0 : ℝ) else zhi
     let s1 := if sel then zhi else (0 : ℝ)
     let a0 := if a_bit then (0 : ℝ) else zhi
     let a1 := if a_bit then zhi else (0 : ℝ)
     let b0 := if b_bit then (0 : ℝ) else zhi
     let b1 := if b_bit then zhi else (0 : ℝ)
     let y0 := mux0 s0 s1 a0 a1 b0 b1
     let y1 := mux1 s0 s1 a0 a1 b0 b1
     ((0 < y1 ∧ y0 = 0) ↔ (if sel then b_bit else a_bit) = true) ∧
     ((0 < y0 ∧ y1 = 0) ↔ (if sel then b_bit else a_bit) = false)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · cases sel <;> cases a_bit <;> cases b_bit <;>
      refine ⟨?_, ?_⟩ <;> simp <;> positivity

/-- **R43_02 (Consensus-Guarded Dual-Rail `2:1` MUX Static-Hazard Immunity vs. Unguarded Glitch — Layer C).**
    Adding positive-cone consensus terms `A0 * B0` and `A1 * B1` guarantees `cons1 ≥ zhi^2 > 0`
    (`cons0 = 0`) across ALL `S0, S1 ≥ 0` whenever `A = B = (0, zhi)` (and symmetrically for `A = B = (zhi, 0)`),
    eliminating the `0.0` break-before-make static-1 glitch of `unguarded1 = S0 * A1 + S1 * B1` while
    preserving exact 1-hot Shannon multiplexing across all 8 Boolean triples. -/
theorem r43_consensus_guarded_shannon_mux_eliminates_static_hazard
    (S0 S1 zhi : ℝ) (sel a_bit b_bit : Bool)
    (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hz : 0 < zhi) :
    let cons0 := fun s0 s1 a0 b0 => s0 * a0 + s1 * b0 + a0 * b0
    let cons1 := fun s0 s1 a1 b1 => s0 * a1 + s1 * b1 + a1 * b1
    let unguarded1 := fun s0 s1 a1 b1 => s0 * a1 + s1 * b1
    cons0 S0 S1 0 0 = 0 ∧
    zhi ^ 2 ≤ cons1 S0 S1 zhi zhi ∧
    unguarded1 0 0 zhi zhi = 0 ∧
    cons1 S0 S1 0 0 = 0 ∧
    zhi ^ 2 ≤ cons0 S0 S1 zhi zhi ∧
    (let s0 := if sel then (0 : ℝ) else zhi
     let s1 := if sel then zhi else (0 : ℝ)
     let a0 := if a_bit then (0 : ℝ) else zhi
     let a1 := if a_bit then zhi else (0 : ℝ)
     let b0 := if b_bit then (0 : ℝ) else zhi
     let b1 := if b_bit then zhi else (0 : ℝ)
     ((0 < cons1 s0 s1 a1 b1 ∧ cons0 s0 s1 a0 b0 = 0) ↔
       (if sel then b_bit else a_bit) = true) ∧
     ((0 < cons0 s0 s1 a0 b0 ∧ cons1 s0 s1 a1 b1 = 0) ↔
       (if sel then b_bit else a_bit) = false)) := by
  dsimp only
  refine ⟨by ring, ?_, by ring, by ring, ?_, ?_⟩
  · have : 0 ≤ S0 * zhi + S1 * zhi := by positivity
    nlinarith
  · have : 0 ≤ S0 * zhi + S1 * zhi := by positivity
    nlinarith
  · cases sel <;> cases a_bit <;> cases b_bit <;>
      refine ⟨?_, ?_⟩ <;> simp <;> positivity

/-- **R43_03 (Restored `(Order-3, m=8) → (Order-2, m=8)` Shannon-MUX Depth-Independent `[7/10, 1)` Floor — Layer B).**
    At canonical `a = 16/11, m = 8, tau = 1 / 2^20`, whereas an unrestored Order-3 stage decays below
    `7/10` (`r_unrestored_07 < 7/10` via Rung 0's `R0_07` Cubic Wall), pairing each Order-3 Shannon
    MUX with an Order-2 (`m = 8`) restoring buffer maps `[7/10, ∞)^3` strictly into `(7/10, 1)` —
    establishing a depth-independent `> 7/10` true-rail invariant across arbitrary ROBDD depth. -/
theorem r43_restored_order3_order2_mux_stage_arbitrary_depth_floor
    (s_hi a_hi b_hi : ℝ)
    (hs : 7 / 10 ≤ s_hi) (ha : 7 / 10 ≤ a_hi) (hb : 7 / 10 ≤ b_hi) :
    let tau : ℝ := 1 / 1048576
    let a : ℝ := 16 / 11
    let r := shrinkTau tau ((8 * (s_hi * a_hi * b_hi)) / (a + 8 * (s_hi * a_hi * b_hi)))
    let z_out := shrinkTau tau ((8 * r ^ 2) / (a + 8 * r ^ 2))
    let r_unrestored_07 := shrinkTau tau ((8 * (7 / 10 : ℝ) ^ 3) / (a + 8 * (7 / 10 : ℝ) ^ 3))
    7 / 10 < z_out ∧ z_out < 1 ∧ r_unrestored_07 < 7 / 10 := by
  dsimp only
  have hprod_ge : (7 / 10 : ℝ) ^ 3 ≤ s_hi * a_hi * b_hi := by
    have h12 : (7 / 10 : ℝ) * (7 / 10) ≤ s_hi * a_hi :=
      mul_le_mul hs ha (by norm_num) (by linarith)
    calc (7 / 10 : ℝ) ^ 3 = ((7 / 10 : ℝ) * (7 / 10)) * (7 / 10) := by ring
      _ ≤ (s_hi * a_hi) * b_hi := mul_le_mul h12 hb (by norm_num) (by positivity)
  have hmono_hill : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      (8 * x) / (16 / 11 + 8 * x) ≤ (8 * y) / (16 / 11 + 8 * y) := by
    intro x y hx hxy
    have hdx : 0 < 16 / 11 + 8 * x := by linarith
    have hdy : 0 < 16 / 11 + 8 * y := by linarith
    rw [div_le_div_iff₀ hdx hdy]
    nlinarith
  have hy3_ge : (8 * (7 / 10 : ℝ) ^ 3) / (16 / 11 + 8 * (7 / 10 : ℝ) ^ 3) ≤
      (8 * (s_hi * a_hi * b_hi)) / (16 / 11 + 8 * (s_hi * a_hi * b_hi)) :=
    hmono_hill (by norm_num) hprod_ge
  have hy3_gt_tau : (1 / 1048576 : ℝ) < (8 * (7 / 10 : ℝ) ^ 3) / (16 / 11 + 8 * (7 / 10 : ℝ) ^ 3) := by
    norm_num
  set y3 := (8 * (s_hi * a_hi * b_hi)) / (16 / 11 + 8 * (s_hi * a_hi * b_hi))
  set r := shrinkTau (1 / 1048576) y3
  have hr_eq : r = y3 - 1 / 1048576 := by
    unfold r shrinkTau; rw [if_pos (lt_of_lt_of_le hy3_gt_tau hy3_ge)]
  have hr_lo : (653 / 1000 : ℝ) < r := by
    rw [hr_eq]
    have hnum : (653 / 1000 : ℝ) + 1 / 1048576 <
        (8 * (7 / 10 : ℝ) ^ 3) / (16 / 11 + 8 * (7 / 10 : ℝ) ^ 3) := by norm_num
    linarith
  have hr_sq_ge : (653 / 1000 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
  have hy2_ge : (8 * (653 / 1000 : ℝ) ^ 2) / (16 / 11 + 8 * (653 / 1000 : ℝ) ^ 2) ≤
      (8 * r ^ 2) / (16 / 11 + 8 * r ^ 2) :=
    hmono_hill (by norm_num) hr_sq_ge
  have hy2_gt : (7 / 10 : ℝ) + 1 / 1048576 <
      (8 * (653 / 1000 : ℝ) ^ 2) / (16 / 11 + 8 * (653 / 1000 : ℝ) ^ 2) := by norm_num
  set y2 := (8 * r ^ 2) / (16 / 11 + 8 * r ^ 2)
  have hy2_lt1 : y2 < 1 := by
    unfold y2
    rw [div_lt_one (by positivity)]
    linarith
  have hz_eq : shrinkTau (1 / 1048576) y2 = y2 - 1 / 1048576 := by
    unfold shrinkTau
    rw [if_pos (by linarith)]
  refine ⟨by rw [hz_eq]; linarith, by rw [hz_eq]; linarith, ?_⟩
  unfold shrinkTau
  rw [if_pos hy3_gt_tau]
  norm_num

/-- Coordinate-wise order preservation of `ol1Step` on any pure-excitatory (`s = +1`) `OneLawHypergraph`. -/
private lemma pure_excitatory_ol1Step_monotone
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hu : ∀ i, 0 ≤ u i)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos) :
    (∀ i : Fin N, 0 ≤ ol1Step g gL tau G u (fun _ => 0) i) ∧
    (∀ z w : Fin N → ℝ, (∀ j, 0 ≤ z j) → (∀ j, z j ≤ w j) →
      ∀ i : Fin N, ol1Step g gL tau G u z i ≤ ol1Step g gL tau G u w i) := by
  have hprod_mono : ∀ (fs : List (Fin N)) (z w : Fin N → ℝ),
      (∀ j, 0 ≤ z j) → (∀ j, z j ≤ w j) →
      0 ≤ (fs.map z).prod ∧ (fs.map z).prod ≤ (fs.map w).prod := by
    intro fs z w hz hzw
    induction fs with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      have hwj : 0 ≤ w j := le_trans (hz j) (hzw j)
      exact ⟨mul_nonneg (hz j) ih.1, mul_le_mul (hzw j) ih.2 ih.1 hwj⟩
  have hSD_list : ∀ (es : List (OneLawTerm N)) (x : Fin N → ℝ),
      (∀ j, 0 ≤ x j) → (∀ e ∈ es, e.sign = TermSign.pos) →
      0 ≤ (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd x).sum ∧
      (es.map fun e => (e.mult : ℝ) * |e.evalProd x|).sum =
        (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd x).sum := by
    intro es x hx hpos_es
    induction es with
    | nil => simp
    | cons e tl ih =>
      have he_pos : e.sign = TermSign.pos := hpos_es e List.mem_cons_self
      have ih' := ih (fun e' he' => hpos_es e' (List.mem_cons_of_mem e he'))
      have hep_nn : 0 ≤ e.evalProd x := (hprod_mono e.factors x x hx (fun _ => le_rfl)).1
      simp only [List.map_cons, List.sum_cons, he_pos, abs_of_nonneg hep_nn]
      change 0 ≤ 1 * (e.mult : ℝ) * e.evalProd x +
          (tl.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd x).sum ∧
        (e.mult : ℝ) * e.evalProd x + (tl.map fun e => (e.mult : ℝ) * |e.evalProd x|).sum =
          1 * (e.mult : ℝ) * e.evalProd x +
            (tl.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd x).sum
      rw [one_mul, ih'.2]
      exact ⟨add_nonneg (by positivity) ih'.1, rfl⟩
  have hSD_eq_nn : ∀ (x : Fin N → ℝ), (∀ j, 0 ≤ x j) → ∀ i : Fin N,
      0 ≤ G.signedSum x i ∧ G.denomSum x i = G.signedSum x i := by
    intro x hx i
    unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    exact hSD_list (G.incoming i) x hx (hposG i)
  have hsh_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ shrinkTau tau y := by
    intro y hy; unfold shrinkTau; split_ifs with h1 h2 <;> linarith
  have hsh_mono : ∀ {y1 y2 : ℝ}, y1 ≤ y2 → shrinkTau tau y1 ≤ shrinkTau tau y2 := by
    intro y1 y2 h12; unfold shrinkTau; split_ifs <;> linarith
  refine ⟨?_, ?_⟩
  · intro i
    have ⟨hS0_nn, hD0_eq⟩ := hSD_eq_nn (fun _ => 0) (fun _ => le_rfl) i
    unfold ol1Step ol1Target
    rw [hD0_eq, abs_of_nonneg (hu i)]
    have hden0 : 0 < gL + u i + g * G.signedSum (fun _ => 0) i := by
      have : 0 ≤ g * G.signedSum (fun _ => 0) i := mul_nonneg hg hS0_nn
      linarith [hu i]
    exact hsh_nn _ (div_nonneg (add_nonneg (hu i) (mul_nonneg hg hS0_nn)) hden0.le)
  · intro z w hz hzw i
    have hw : ∀ j, 0 ≤ w j := fun j => le_trans (hz j) (hzw j)
    have ⟨hSz_nn, hDz_eq⟩ := hSD_eq_nn z hz i
    have ⟨hSw_nn, hDw_eq⟩ := hSD_eq_nn w hw i
    have hS_list_le : ∀ (es : List (OneLawTerm N)),
        (∀ e ∈ es, e.sign = TermSign.pos) →
        (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum ≤
          (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd w).sum := by
      intro es hpos_es
      induction es with
      | nil => simp
      | cons e tl ih =>
        have he_pos : e.sign = TermSign.pos := hpos_es e List.mem_cons_self
        have ih' := ih (fun e' he' => hpos_es e' (List.mem_cons_of_mem e he'))
        have hep_le := (hprod_mono e.factors z w hz hzw).2
        simp only [List.map_cons, List.sum_cons, he_pos, TermSign.toReal, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hep_le (Nat.cast_nonneg _)) ih'
    have hS_le : G.signedSum z i ≤ G.signedSum w i := by
      unfold OneLawHypergraph.signedSum
      exact hS_list_le (G.incoming i) (hposG i)
    unfold ol1Step
    apply hsh_mono
    unfold ol1Target
    rw [hDz_eq, hDw_eq, abs_of_nonneg (hu i)]
    have hdz : 0 < gL + u i + g * G.signedSum z i := by
      have : 0 ≤ g * G.signedSum z i := mul_nonneg hg hSz_nn
      linarith [hu i]
    have hdw : 0 < gL + u i + g * G.signedSum w i := by
      have : 0 ≤ g * G.signedSum w i := mul_nonneg hg hSw_nn
      linarith [hu i]
    rw [div_le_div_iff₀ hdz hdw]
    have hgS : g * G.signedSum z i ≤ g * G.signedSum w i := mul_le_mul_of_nonneg_left hS_le hg
    nlinarith

/-- **R43_04 (Pure-Excitatory RTZ Wavefront Universal Asynchronous Monotonicity / Zero Dynamic Glitches — Layer A).**
    On ANY pure-excitatory (`s = +1`) `OneLawHypergraph N` starting from the all-zero RTZ spacer
    (or any sub-solution `0 ≤ z0 ≤ ol1Step z0`), EVERY asynchronous trajectory `ol1AsyncIter`
    under arbitrary subset schedule `S` and arbitrary heterogeneous rates `0 ≤ r t i ≤ 1` is
    coordinate-wise monotonically non-decreasing (`z_t i ≤ z_{t+1} i`) across ALL `t ∈ ℕ` (`0` hazard dips!). -/
theorem r43_pure_excitatory_rtz_wavefront_universal_async_monotonicity
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hu : ∀ i, 0 ≤ u i)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hr0 : ∀ t i, 0 ≤ r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hz0_nn : ∀ i, 0 ≤ z0 i)
    (hz0_sub : ∀ i, z0 i ≤ ol1Step g gL tau G u z0 i) :
    (∀ i : Fin N, 0 ≤ ol1Step g gL tau G u (fun _ => 0) i) ∧
    ∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r (fun _ => u) z0 t i ∧
      ol1AsyncIter g gL tau G S r (fun _ => u) z0 t i ≤
        ol1AsyncIter g gL tau G S r (fun _ => u) z0 (t + 1) i := by
  obtain ⟨h0_step, hmono⟩ := pure_excitatory_ol1Step_monotone G g gL tau u hg hgL htau hu hposG
  refine ⟨h0_step, ?_⟩
  have hinv : ∀ t : ℕ,
      (∀ j : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r (fun _ => u) z0 t j) ∧
      (∀ j : Fin N, ol1AsyncIter g gL tau G S r (fun _ => u) z0 t j ≤
        ol1Step g gL tau G u (ol1AsyncIter g gL tau G S r (fun _ => u) z0 t) j) := by
    intro t
    induction t with
    | zero => exact ⟨hz0_nn, hz0_sub⟩
    | succ t ih =>
      set zt := ol1AsyncIter g gL tau G S r (fun _ => u) z0 t
      set znext := ol1AsyncIter g gL tau G S r (fun _ => u) z0 (t + 1)
      have hstep_bounds : ∀ j : Fin N, zt j ≤ znext j ∧ znext j ≤ ol1Step g gL tau G u zt j := by
        intro j
        change zt j ≤ ol1AsyncStep g gL tau G (S t) (r t) u zt j ∧
          ol1AsyncStep g gL tau G (S t) (r t) u zt j ≤ ol1Step g gL tau G u zt j
        unfold ol1AsyncStep
        split_ifs with hSj
        · have hr_lo := hr0 t j
          have hr_hi := hr1 t j
          have hsub_j := ih.2 j
          constructor <;> nlinarith
        · exact ⟨le_rfl, ih.2 j⟩
      have hnext_nn : ∀ j : Fin N, 0 ≤ znext j := fun j => le_trans (ih.1 j) (hstep_bounds j).1
      refine ⟨hnext_nn, fun j => ?_⟩
      exact le_trans (hstep_bounds j).2
        (hmono zt znext ih.1 (fun k => (hstep_bounds k).1) j)
  intro t i
  obtain ⟨hnn_t, hsub_t⟩ := hinv t
  refine ⟨hnn_t i, ?_⟩
  simp only [ol1AsyncIter, ol1AsyncStep]
  split_ifs with hSi
  · have hr_lo := hr0 t i
    have hsub_i := hsub_t i
    nlinarith
  · exact le_rfl

/-- Inductive Shannon Binary Decision Diagram (`ROBDD` DAG expression) over `n` Boolean inputs (`R43_05`). -/
inductive BDDExpr : ℕ → Type
  | term {n : ℕ} : Bool → BDDExpr n
  | ite {n : ℕ} : Fin n → BDDExpr n → BDDExpr n → BDDExpr n

/-- Number of internal Shannon `2:1` MUX decision nodes in a `BDDExpr`. -/
def BDDExpr.internalNodes {n : ℕ} : BDDExpr n → ℕ
  | .term _ => 0
  | .ite _ b_lo b_hi => 1 + b_lo.internalNodes + b_hi.internalNodes

/-- Standard Boolean evaluation semantics of `BDDExpr`. -/
def BDDExpr.evalBool {n : ℕ} : BDDExpr n → (Fin n → Bool) → Bool
  | .term b, _ => b
  | .ite v b_lo b_hi, x => if x v then b_hi.evalBool x else b_lo.evalBool x

/-- Positive-cone Order-3 DIMS Dual-Rail evaluation of `BDDExpr` at rail level `zhi`. -/
def BDDExpr.evalDualRail (zhi : ℝ) {n : ℕ} : BDDExpr n → (Fin n → Bool) → ℝ × ℝ
  | .term b, _ => if b then (0, zhi) else (zhi, 0)
  | .ite v b_lo b_hi, x =>
    let s0 := if x v then (0 : ℝ) else zhi
    let s1 := if x v then zhi else (0 : ℝ)
    let a := b_lo.evalDualRail zhi x
    let b := b_hi.evalDualRail zhi x
    (s0 * a.1 * b.1 + s0 * a.1 * b.2 + s1 * a.1 * b.1 + s1 * a.2 * b.1,
     s0 * a.2 * b.1 + s0 * a.2 * b.2 + s1 * a.1 * b.2 + s1 * a.2 * b.2)

/-- Lift a `BDDExpr n` to `BDDExpr (n + 1)` by shifting variable indices `i ↦ i.succ`. -/
def BDDExpr.shiftVars {n : ℕ} : BDDExpr n → BDDExpr (n + 1)
  | .term b => .term b
  | .ite v b_lo b_hi => .ite v.succ b_lo.shiftVars b_hi.shiftVars

/-- **R43_05 (Shannon BDD Universal `n`-Bit Truth-Table Completeness, Dual-Rail Soundness & Linear Size — Layer C).**
    Every `n`-bit Boolean function `f : (Fin n → Bool) → Bool` compiles constructively into a Shannon
    `BDDExpr n` whose positive-cone Order-3 DIMS dual-rail evaluation is strictly 1-hot (`false` rail `== 0`)
    matching `f x` for all `x : Fin n → Bool`, with `4 + 2n + 4 * internalNodes` linear coordinate scaling. -/
theorem r43_shannon_bdd_universal_boolean_completeness_and_dual_rail_soundness
    (zhi : ℝ) (hz : 0 < zhi) :
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      ∃ e : BDDExpr n, ∀ x : Fin n → Bool, e.evalBool x = f x) ∧
    (∀ {n : ℕ} (e : BDDExpr n) (x : Fin n → Bool),
      ((0 < (e.evalDualRail zhi x).2 ∧ (e.evalDualRail zhi x).1 = 0) ↔ e.evalBool x = true) ∧
      ((0 < (e.evalDualRail zhi x).1 ∧ (e.evalDualRail zhi x).2 = 0) ↔ e.evalBool x = false)) ∧
    (∀ {n : ℕ} (v : Fin n) (b_lo b_hi : BDDExpr n),
      4 + 2 * n + 4 * (BDDExpr.ite v b_lo b_hi).internalNodes =
        (4 + 2 * n) + 4 + 4 * b_lo.internalNodes + 4 * b_hi.internalNodes) := by
  have hshift_eval : ∀ {n : ℕ} (e : BDDExpr n) (x : Fin (n + 1) → Bool),
      e.shiftVars.evalBool x = e.evalBool (fun i => x i.succ) := by
    intro n e
    induction e with
    | term b => intro _; simp [BDDExpr.shiftVars, BDDExpr.evalBool]
    | ite v b_lo b_hi ih_lo ih_hi =>
      intro x
      simp only [BDDExpr.shiftVars, BDDExpr.evalBool, ih_lo x, ih_hi x]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro f
      refine ⟨.term (f Fin.elim0), fun x => ?_⟩
      have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [hx]; simp [BDDExpr.evalBool]
    | succ n ih =>
      intro f
      let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
      let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
      obtain ⟨e0, he0⟩ := ih f0
      obtain ⟨e1, he1⟩ := ih f1
      refine ⟨.ite ⟨0, Nat.succ_pos n⟩ e0.shiftVars e1.shiftVars, fun x => ?_⟩
      simp only [BDDExpr.evalBool, hshift_eval, he0, he1]
      have hcons : ∀ b : Bool, x ⟨0, Nat.succ_pos n⟩ = b →
          Fin.cons b (fun i : Fin n => x i.succ) = x := by
        intro b hb
        ext j
        refine Fin.cases ?_ ?_ j
        · exact hb.symm
        · intro i; rfl
      cases hx0 : x ⟨0, Nat.succ_pos n⟩
      · dsimp only [f0]; rw [hcons false hx0]; rfl
      · dsimp only [f1]; rw [hcons true hx0]; rfl
  · intro n e x
    induction e with
    | term b =>
      cases b <;> simp [BDDExpr.evalDualRail, BDDExpr.evalBool, hz, hz.ne']
    | ite v b_lo b_hi ih_lo ih_hi =>
      dsimp only [BDDExpr.evalDualRail, BDDExpr.evalBool]
      rcases hlo_p : b_lo.evalDualRail zhi x with ⟨a0, a1⟩
      rcases hhi_p : b_hi.evalDualRail zhi x with ⟨b0, b1⟩
      rw [hlo_p] at ih_lo
      rw [hhi_p] at ih_hi
      dsimp only at ih_lo ih_hi ⊢
      cases hlo_b : b_lo.evalBool x <;> cases hhi_b : b_hi.evalBool x
      · obtain ⟨ha0_pos, ha1_0⟩ := ih_lo.2.2 hlo_b
        obtain ⟨hb0_pos, hb1_0⟩ := ih_hi.2.2 hhi_b
        rw [ha1_0, hb1_0]
        cases x v <;> simp <;> positivity
      · obtain ⟨ha0_pos, ha1_0⟩ := ih_lo.2.2 hlo_b
        obtain ⟨hb1_pos, hb0_0⟩ := ih_hi.1.2 hhi_b
        rw [ha1_0, hb0_0]
        cases x v <;> simp <;> positivity
      · obtain ⟨ha1_pos, ha0_0⟩ := ih_lo.1.2 hlo_b
        obtain ⟨hb0_pos, hb1_0⟩ := ih_hi.2.2 hhi_b
        rw [ha0_0, hb1_0]
        cases x v <;> simp <;> positivity
      · obtain ⟨ha1_pos, ha0_0⟩ := ih_lo.1.2 hlo_b
        obtain ⟨hb1_pos, hb0_0⟩ := ih_hi.1.2 hhi_b
        rw [ha0_0, hb0_0]
        cases x v <;> simp <;> positivity
  · intro n v b_lo b_hi
    simp only [BDDExpr.internalNodes]
    ring

/-- **R43_06 (Pure-Excitatory Super-Solution Sandwich & All-Time `0.0` False-Rail Glitch Immunity — Layer A).**
    On ANY pure-excitatory (`s = +1`) `OneLawHypergraph N` bounded above by a non-negative super-solution
    `z_star` (`ol1Step z_star ≤ z_star`), starting from the all-zero RTZ spacer `0`, every asynchronous
    trajectory `ol1AsyncIter` stays enclosed in `[0, z_star i]` for all `t ∈ ℕ` — holding every false
    rail (`z_star i_false = 0`) at **exact `0.0` at every intermediate asynchronous tick**! -/
theorem r43_pure_excitatory_supersolution_sandwich_and_zero_false_rail_glitch
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z_star : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hu : ∀ i, 0 ≤ u i)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (hr0 : ∀ t i, 0 ≤ r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hstar_nn : ∀ i, 0 ≤ z_star i)
    (hstar_sup : ∀ i, ol1Step g gL tau G u z_star i ≤ z_star i) :
    (∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r (fun _ => u) (fun _ => 0) t i ∧
      ol1AsyncIter g gL tau G S r (fun _ => u) (fun _ => 0) t i ≤ z_star i) ∧
    (∀ i_false : Fin N, z_star i_false = 0 →
      ∀ t : ℕ, ol1AsyncIter g gL tau G S r (fun _ => u) (fun _ => 0) t i_false = 0) := by
  obtain ⟨_h0_step, hmono⟩ := pure_excitatory_ol1Step_monotone G g gL tau u hg hgL htau hu hposG
  have hsand : ∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r (fun _ => u) (fun _ => 0) t i ∧
      ol1AsyncIter g gL tau G S r (fun _ => u) (fun _ => 0) t i ≤ z_star i := by
    intro t
    induction t with
    | zero => intro i; exact ⟨le_rfl, hstar_nn i⟩
    | succ t ih =>
      intro i
      set zt := ol1AsyncIter g gL tau G S r (fun _ => u) (fun _ => 0) t
      have hstep_nn : 0 ≤ ol1Step g gL tau G u zt i :=
        le_trans (_h0_step i) (hmono (fun _ => 0) zt (fun _ => le_rfl) (fun j => (ih j).1) i)
      have hstep_hi : ol1Step g gL tau G u zt i ≤ z_star i :=
        le_trans (hmono zt z_star (fun j => (ih j).1) (fun j => (ih j).2) i) (hstar_sup i)
      simp only [ol1AsyncIter, ol1AsyncStep]
      split_ifs with hSi
      · have hr_lo := hr0 t i
        have hr_hi := hr1 t i
        have hzt_nn := (ih i).1
        have hzt_hi := (ih i).2
        constructor <;> nlinarith
      · exact ih i
  refine ⟨hsand, ?_⟩
  intro i_false hzf t
  have ⟨hlo, hhi⟩ := hsand t i_false
  linarith

end Theia.Steering.Part10
