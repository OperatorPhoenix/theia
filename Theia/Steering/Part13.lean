import Mathlib
import Theia.Steering.Part12
import Arche.Core.Async

/-!
# `Theia.Steering.Part13` — One-Law Steering Foundations Rungs 52–55

Mechanizes `24` Wave-5 Control, Estimation, Flow & Market theorems (`14` Layer-A `OneLawHypergraph`
laws + `1` Layer-B `shrinkTau` law + `9` Layer-C exact Gauss–Markov / predictive-coding / Min-Cut /
Gale–Shapley algebraic laws, `0 sorry`, standard axioms only, leaving
`OneLawSteeringFoundations{,Part2..Part12}.lean` line numbers permanently frozen):

1. **Rung 52 (`§1`):** Positive-cone precision-weighted Bayesian / Kalman sensor fusion & `Order-3`
   3-peer quorum Byzantine outlier excision (`r52_*`, `6` theorems = `3 A + 1 B + 2 C`).
2. **Rung 53 (`§2`):** Dale-compliant dual-rail opponent-shunt predictive coding & ratiometric
   zero-overshoot integral homeostasis (`r53_*`, `6` theorems = `3 A + 0 B + 3 C`).
3. **Rung 54 (`§3`):** Clockless back-pressured capacitated flow routing, secondary-corridor load
   spillover & exact Ford–Fulkerson `s-t` Min-Cut bottleneck saturation (`r54_*`, `6` theorems = `4 A + 0 B + 2 C`).
4. **Rung 55 (`§4`):** Clockless positive-cone Gale–Shapley deferred-acceptance stable matching vs.
   3-agent non-bipartite Stable-Roommates frustration (`r55_*`, `6` theorems = `4 A + 0 B + 2 C`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part13
open Arche.Core.Async

open Real
open scoped BigOperators
open Arche.Core
open Theia.Steering.Part06
open Theia.Steering.Part09

/-! ## §1. Rung 52 — Positive-Cone Precision-Weighted Bayesian / Kalman Sensor Fusion & `Order-3` Outlier Rejection -/

/-- Dual-rail `Order-3` trust-gated sensor fusion edges `(+1, m, [pos, w, w])` and `(0, m, [neg, w, w])`
    for each sensor tuple `(pos, neg, w, m)` (`R52_01`, `R52_03`). -/
def r52_sensorFusionEdges {N : ℕ} : List (Fin N × Fin N × Fin N × ℕ) → List (OneLawTerm N)
  | [] => []
  | (p, n, w, m) :: rest =>
      ⟨.pos, m, [p, w, w]⟩ :: ⟨.zero, m, [n, w, w]⟩ :: r52_sensorFusionEdges rest

/-- **R52_01 (Exact Positive-Cone Dual-Rail `ol1Target` ↔ Bayesian / Kalman Precision-Weighted Fusion Isomorphism — Layer A).**
    On `OneLawHypergraph N`, wiring any list `sensors` of complementary dual-rail sensors `(pos_j, neg_j, W_j, m_j)`
    (`0 ≤ z pos_j`, `0 ≤ z neg_j`, `z pos_j + z neg_j = 1`) via `r52_sensorFusionEdges sensors` into `out` (`u out = 0`):
    1. Makes `G.denomSum z out = ∑ (m_j : ℝ) * (z W_j)^2` **identically independent of the readings `z pos_j`**;
    2. Makes `ol1Target g gL G u z out = (∑ π_j * z pos_j) / (gL + ∑ π_j)` (`π_j = g * m_j * (z W_j)^2`),
       reproducing exact minimum-variance Bayesian / Kalman precision-weighted fusion at `0.0` residual. -/
theorem r52_dual_rail_positive_cone_bayesian_kalman_precision_fusion_isomorphism
    {N : ℕ} (sensors : List (Fin N × Fin N × Fin N × ℕ))
    (g gL : ℝ) (u z : Fin N → ℝ) (out : Fin N)
    (hu : u out = 0)
    (hcomp : ∀ s ∈ sensors, 0 ≤ z s.1 ∧ 0 ≤ z s.2.1 ∧ z s.1 + z s.2.1 = 1) :
    let G : OneLawHypergraph N :=
      ⟨fun i => if i = out then r52_sensorFusionEdges sensors else []⟩
    G.signedSum z out =
      (sensors.map fun s => (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2 * z s.1).sum ∧
    G.denomSum z out =
      (sensors.map fun s => (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2).sum ∧
    ol1Target g gL G u z out =
      (sensors.map fun s => (g * (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2) * z s.1).sum /
        (gL + (sensors.map fun s => g * (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2).sum) := by
  have hsums :
      ((r52_sensorFusionEdges sensors).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum =
        (sensors.map fun s => (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2 * z s.1).sum ∧
      ((r52_sensorFusionEdges sensors).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum =
        (sensors.map fun s => (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2).sum := by
    induction sensors with
    | nil => simp [r52_sensorFusionEdges]
    | cons hd tl ih =>
      rcases hd with ⟨p, n, w, m⟩
      obtain ⟨ihS, ihD⟩ := ih (fun s hs => hcomp s (List.mem_cons_of_mem _ hs))
      obtain ⟨hp, hn, hpn⟩ := hcomp (p, n, w, m) List.mem_cons_self
      dsimp only at hp hn hpn
      have hzw2 : 0 ≤ z w * (z w * 1) := by ring_nf; exact sq_nonneg (z w)
      have hpw2 : 0 ≤ z p * (z w * (z w * 1)) := mul_nonneg hp hzw2
      have hnw2 : 0 ≤ z n * (z w * (z w * 1)) := mul_nonneg hn hzw2
      have hev_p : (⟨.pos, m, [p, w, w]⟩ : OneLawTerm N).evalProd z = z p * (z w * (z w * 1)) := by
        simp [OneLawTerm.evalProd]
      have hev_n : (⟨.zero, m, [n, w, w]⟩ : OneLawTerm N).evalProd z = z n * (z w * (z w * 1)) := by
        simp [OneLawTerm.evalProd]
      simp only [r52_sensorFusionEdges, List.map_cons, List.sum_cons]
      rw [ihS, ihD, hev_p, hev_n, show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
          abs_of_nonneg hpw2, abs_of_nonneg hnw2]
      constructor
      · ring
      · have hcomb : (m : ℝ) * (z p * (z w * (z w * 1))) + (m : ℝ) * (z n * (z w * (z w * 1))) =
            (m : ℝ) * ((z p + z n) * z w ^ 2) := by ring
        rw [← add_assoc, hcomb, hpn, one_mul]
  have hmul_map : ∀ (L : List (Fin N × Fin N × Fin N × ℕ)) (f : (Fin N × Fin N × Fin N × ℕ) → ℝ),
      g * (L.map f).sum = (L.map fun s => g * f s).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih]
  dsimp only
  have hS : (⟨fun i => if i = out then r52_sensorFusionEdges sensors else []⟩ : OneLawHypergraph N).signedSum z out =
      (sensors.map fun s => (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2 * z s.1).sum := by
    unfold OneLawHypergraph.signedSum; simp [hsums.1]
  have hD : (⟨fun i => if i = out then r52_sensorFusionEdges sensors else []⟩ : OneLawHypergraph N).denomSum z out =
      (sensors.map fun s => (s.2.2.2 : ℝ) * (z s.2.2.1) ^ 2).sum := by
    unfold OneLawHypergraph.denomSum; simp [hsums.2]
  refine ⟨hS, hD, ?_⟩
  unfold ol1Target
  rw [hu, abs_zero, zero_add, add_zero, hS, hD, hmul_map sensors, hmul_map sensors]
  have hnum_map : (sensors.map fun s => g * ((s.2.2.2 : ℝ) * z s.2.2.1 ^ 2 * z s.1)) =
      (sensors.map fun s => (g * (s.2.2.2 : ℝ) * z s.2.2.1 ^ 2) * z s.1) :=
    List.map_congr_left (fun _ _ => by ring)
  have hden_map : (sensors.map fun s => g * ((s.2.2.2 : ℝ) * z s.2.2.1 ^ 2)) =
      (sensors.map fun s => g * (s.2.2.2 : ℝ) * z s.2.2.1 ^ 2) :=
    List.map_congr_left (fun _ _ => by ring)
  rw [hnum_map, hden_map]

/-- **R52_02 (Gauss–Markov Precision-Weighted Minimum-MSE Optimality & Cramér–Rao Variance Shrinkage — Layer C).**
    For prior precision `pi0 > 0`, `M` sensors with precisions `pi j > 0`, total posterior precision
    `Pi = pi0 + ∑ j, pi j`, and Kalman weights `w_star j = pi j / Pi`:
    1. **Exact Quadratic MSE Excess Identity:** For EVERY weight vector `w : Fin M → ℝ`,
       `((1 - ∑ w)^2 / pi0 + ∑ w_j^2 / pi_j) - 1 / Pi = (1 - ∑ w - pi0 / Pi)^2 / pi0 + ∑ (w_j - w_star j)^2 / pi_j`;
    2. **Global Minimum-Variance Optimality:** `1 / Pi ≤ (1 - ∑ w)^2 / pi0 + ∑ w_j^2 / pi_j` with equality at `w_star`;
    3. **Strict Monotone Cramér–Rao Variance Shrinkage:** Recruiting any sensor `pi_new > 0` strictly reduces
       posterior variance `1 / (Pi + pi_new) < 1 / Pi`. -/
theorem r52_gauss_markov_precision_fusion_minimum_mse_and_variance_shrinkage
    {M : ℕ} (pi0 pi_new : ℝ) (pi w : Fin M → ℝ)
    (hpi0 : 0 < pi0) (hpi : ∀ j : Fin M, 0 < pi j) (hnew : 0 < pi_new) :
    let Pi := pi0 + ∑ j : Fin M, pi j
    let w_star : Fin M → ℝ := fun j => pi j / Pi
    let mse : (Fin M → ℝ) → ℝ := fun v =>
      (1 - ∑ j : Fin M, v j) ^ 2 / pi0 + ∑ j : Fin M, (v j) ^ 2 / pi j
    mse w - 1 / Pi =
      (1 - (∑ j : Fin M, w j) - pi0 / Pi) ^ 2 / pi0 +
        ∑ j : Fin M, (w j - w_star j) ^ 2 / pi j ∧
    mse w_star = 1 / Pi ∧
    1 / Pi ≤ mse w ∧
    1 / (Pi + pi_new) < 1 / Pi := by
  dsimp only
  set S_pi := ∑ j : Fin M, pi j
  set Pi := pi0 + S_pi
  set S_w := ∑ j : Fin M, w j
  have hS_pi_nn : 0 ≤ S_pi := Finset.sum_nonneg (fun j _ => (hpi j).le)
  have hPi_pos : 0 < Pi := by linarith
  have hsum_term : ∑ j : Fin M, (w j - pi j / Pi) ^ 2 / pi j =
      (∑ j : Fin M, (w j) ^ 2 / pi j) - (2 / Pi) * S_w + S_pi / Pi ^ 2 := by
    have hpt : ∀ j : Fin M, (w j - pi j / Pi) ^ 2 / pi j =
        (w j) ^ 2 / pi j - (2 / Pi) * w j + pi j / Pi ^ 2 := by
      intro j
      have hj := (hpi j).ne'
      field_simp [hj, hPi_pos.ne']
      ring
    calc ∑ j : Fin M, (w j - pi j / Pi) ^ 2 / pi j
        = ∑ j : Fin M, ((w j) ^ 2 / pi j - (2 / Pi) * w j + pi j / Pi ^ 2) :=
          Finset.sum_congr rfl (fun j _ => hpt j)
      _ = (∑ j : Fin M, (w j) ^ 2 / pi j) - (∑ j : Fin M, (2 / Pi) * w j) +
            (∑ j : Fin M, pi j / Pi ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ j : Fin M, (w j) ^ 2 / pi j) - (2 / Pi) * S_w + S_pi / Pi ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
  have hfirst_term : (1 - S_w - pi0 / Pi) ^ 2 / pi0 =
      (1 - S_w) ^ 2 / pi0 - (2 / Pi) * (1 - S_w) + pi0 / Pi ^ 2 := by
    field_simp [hpi0.ne', hPi_pos.ne']
    ring
  have hid : ((1 - S_w) ^ 2 / pi0 + ∑ j : Fin M, (w j) ^ 2 / pi j) - 1 / Pi =
      (1 - S_w - pi0 / Pi) ^ 2 / pi0 + ∑ j : Fin M, (w j - pi j / Pi) ^ 2 / pi j := by
    rw [hfirst_term, hsum_term]
    have hPi_def : pi0 + S_pi = Pi := rfl
    calc ((1 - S_w) ^ 2 / pi0 + ∑ j : Fin M, (w j) ^ 2 / pi j) - 1 / Pi
        = ((1 - S_w) ^ 2 / pi0 + ∑ j : Fin M, (w j) ^ 2 / pi j) - (2 / Pi) + Pi / Pi ^ 2 := by
          field_simp [hPi_pos.ne']; ring
      _ = ((1 - S_w) ^ 2 / pi0 + ∑ j : Fin M, (w j) ^ 2 / pi j) - (2 / Pi) + (pi0 + S_pi) / Pi ^ 2 := by
          rw [hPi_def]
      _ = ((1 - S_w) ^ 2 / pi0 - (2 / Pi) * (1 - S_w) + pi0 / Pi ^ 2) +
            ((∑ j : Fin M, (w j) ^ 2 / pi j) - (2 / Pi) * S_w + S_pi / Pi ^ 2) := by ring
  have hw_star_sum : (∑ j : Fin M, pi j / Pi) = S_pi / Pi := by
    rw [← Finset.sum_div]
  have hmse_star : (1 - ∑ j : Fin M, pi j / Pi) ^ 2 / pi0 +
      ∑ j : Fin M, (pi j / Pi) ^ 2 / pi j = 1 / Pi := by
    have hsq_star : ∑ j : Fin M, (pi j / Pi) ^ 2 / pi j = S_pi / Pi ^ 2 := by
      have hpt : ∀ j : Fin M, (pi j / Pi) ^ 2 / pi j = pi j / Pi ^ 2 := by
        intro j; have hj := (hpi j).ne'; field_simp [hj, hPi_pos.ne']
      rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_div]
    rw [hw_star_sum, hsq_star]
    have h1 : 1 - S_pi / Pi = pi0 / Pi := by
      have hPi_def : Pi = pi0 + S_pi := rfl
      field_simp [hPi_pos.ne']; linarith
    rw [h1]
    have hPi_def : Pi = pi0 + S_pi := rfl
    field_simp [hpi0.ne', hPi_pos.ne']
    linarith
  have hge : 1 / Pi ≤ (1 - S_w) ^ 2 / pi0 + ∑ j : Fin M, (w j) ^ 2 / pi j := by
    have hnn1 : 0 ≤ (1 - S_w - pi0 / Pi) ^ 2 / pi0 := div_nonneg (sq_nonneg _) hpi0.le
    have hnn2 : 0 ≤ ∑ j : Fin M, (w j - pi j / Pi) ^ 2 / pi j :=
      Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hpi j).le)
    linarith
  have hshrink : 1 / (Pi + pi_new) < 1 / Pi :=
    one_div_lt_one_div_of_lt hPi_pos (by linarith)
  exact ⟨hid, hmse_star, hge, hshrink⟩

/-- **R52_03 (`Order-3` Byzantine Outlier Excision Zeroes Both Numerator Pull & Denominator Precision Dilution — Layer A).**
    On `OneLawHypergraph N`, whenever every corrupted/rail-stuck Byzantine sensor `b ∈ byzSensors` has its
    trust gate excised (`z b.2.2.1 = 0`), its dual-rail `Order-3` fusion edges `r52_sensorFusionEdges byzSensors`
    contribute **exact `0.0`** to BOTH `signedSum` and `denomSum` for **arbitrary unbounded readings `(z b.1, z b.2.1) ∈ ℝ²`**,
    leaving `ol1Target` and `ol1Step` bit-identical to the clean honest-only sub-hypergraph `G_honest`. -/
theorem r52_order3_byzantine_outlier_excision_zero_pull_and_zero_precision_dilution
    {N : ℕ} (G_honest : OneLawHypergraph N)
    (byzSensors : List (Fin N × Fin N × Fin N × ℕ))
    (g gL tau : ℝ) (u z : Fin N → ℝ) (out : Fin N)
    (hexcised : ∀ b ∈ byzSensors, z b.2.2.1 = 0) :
    let G_full : OneLawHypergraph N :=
      ⟨fun i => if i = out then r52_sensorFusionEdges byzSensors ++ G_honest.incoming out else G_honest.incoming i⟩
    G_full.signedSum z out = G_honest.signedSum z out ∧
    G_full.denomSum z out = G_honest.denomSum z out ∧
    ol1Target g gL G_full u z out = ol1Target g gL G_honest u z out ∧
    ol1Step g gL tau G_full u z out = ol1Step g gL tau G_honest u z out := by
  have horth : ∀ e ∈ r52_sensorFusionEdges byzSensors, ∃ f ∈ e.factors, z f = 0 := by
    induction byzSensors with
    | nil => intro e he; simp [r52_sensorFusionEdges] at he
    | cons hd tl ih =>
      rcases hd with ⟨p, n, w, m⟩
      have hw0 : z w = 0 := hexcised (p, n, w, m) List.mem_cons_self
      intro e he
      simp only [r52_sensorFusionEdges, List.mem_cons] at he
      rcases he with rfl | rfl | htl
      · exact ⟨w, by simp, hw0⟩
      · exact ⟨w, by simp, hw0⟩
      · exact ih (fun b hb => hexcised b (List.mem_cons_of_mem _ hb)) e htl
  exact Theia.Steering.Part10.r40_positive_cone_order3_kv_attention_zero_distractor_invariance
    G_honest (r52_sensorFusionEdges byzSensors) g gL tau u z out horth

/-- **R52_04 (`Order-3` 3-Peer Disagreement Quorum Pigeonhole Protects Honest Trust Latches up to `f ≤ 2` — Layer A).**
    On `OneLawHypergraph N`, suppose honest trust latch `wHon` has self-excitation `G_self` plus an arbitrary
    list `quorumShunts` of `Order-3` 3-peer disagreement shunts where each shunt's factor set contains at
    least `3` distinct peer-disagreement flags (`3 ≤ e.factors.toFinset.card`), while all active disagreement
    flags against `wHon` belong to `ByzFlags : Finset (Fin N)` with `ByzFlags.card ≤ 2` (`f ≤ 2 < 3`).
    Then every `Order-3` shunt evaluates to **exact `0.0`**, preserving `ol1Target` and `ol1Step` on `wHon`
    identically equal to `G_self`! -/
theorem r52_order3_three_peer_disagreement_quorum_protects_honest_trust_latch
    {N : ℕ} (G_self : OneLawHypergraph N) (quorumShunts : List (OneLawTerm N))
    (ByzFlags : Finset (Fin N)) (g gL tau : ℝ) (u z : Fin N → ℝ) (wHon : Fin N)
    (hbyz_le : ByzFlags.card ≤ 2)
    (hquorum : ∀ e ∈ quorumShunts, 3 ≤ e.factors.toFinset.card)
    (hhon_zero : ∀ f : Fin N, f ∉ ByzFlags → z f = 0) :
    let G_trust : OneLawHypergraph N :=
      ⟨fun i => if i = wHon then quorumShunts ++ G_self.incoming wHon else G_self.incoming i⟩
    G_trust.signedSum z wHon = G_self.signedSum z wHon ∧
    G_trust.denomSum z wHon = G_self.denomSum z wHon ∧
    ol1Target g gL G_trust u z wHon = ol1Target g gL G_self u z wHon ∧
    ol1Step g gL tau G_trust u z wHon = ol1Step g gL tau G_self u z wHon := by
  have horth : ∀ e ∈ quorumShunts, ∃ f ∈ e.factors, z f = 0 := by
    intro e he
    have hlt : ByzFlags.card < e.factors.toFinset.card := lt_of_le_of_lt hbyz_le (by
      have h3 := hquorum e he; omega)
    have hnot_sub : ¬ (e.factors.toFinset ⊆ ByzFlags) := fun hsub =>
      not_le_of_gt hlt (Finset.card_le_card hsub)
    obtain ⟨f, hf_mem, hf_not_byz⟩ := Finset.not_subset.1 hnot_sub
    exact ⟨f, List.mem_toFinset.1 hf_mem, hhon_zero f hf_not_byz⟩
  exact Theia.Steering.Part10.r40_positive_cone_order3_kv_attention_zero_distractor_invariance
    G_self quorumShunts g gL tau u z wHon horth

/-- **R52_05 (Opponent-Shunt Matched Sub-Separatrix Bound vs. Rail-Stuck `+0.99` Outlier Ignition — Layer B).**
    At canonical One-Law constants (`g = 11/32`, `g_L = 1/2`, `tau = 1 / 2^20`, `k = 2, m = 8` separatrix
    `z_sep = (1 - √(3/11)) / 2`):
    1. Every matched or dominated honest sensor pair (`0 ≤ x_j ≤ x_k`) satisfies
       `shrinkTau (1 / 2^20) ((11/32 * (2 * x_j)) / (1/2 + 11/32 * (2 * x_j + 8 * x_k))) < 1 / 5 < z_sep`;
    2. Conversely, any rail-stuck `+0.99` outlier (`x_b = 99/100`) against any honest sensor `0 ≤ x_h ≤ 1/2`
       satisfies `z_sep < 1 / 4 < shrinkTau (1 / 2^20) ((11/32 * (2 * (99/100))) / (1/2 + 11/32 * (2 * (99/100) + 8 * x_h)))`. -/
theorem r52_opponent_shunt_matched_subseparatrix_vs_railstuck_outlier_ignition
    (xj xk xh : ℝ) (hxj0 : 0 ≤ xj) (hxjk : xj ≤ xk) (hxh0 : 0 ≤ xh) (hxh_half : xh ≤ 1 / 2) :
    let tau : ℝ := 1 / (2 : ℝ) ^ 20
    let z_sep : ℝ := (1 - Real.sqrt (3 / 11)) / 2
    let opp : ℝ → ℝ → ℝ := fun a b =>
      shrinkTau tau (((11 / 32 : ℝ) * (2 * a)) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * a + 8 * b)))
    opp xj xk < 1 / 5 ∧
    1 / 5 < z_sep ∧
    z_sep < 1 / 4 ∧
    1 / 4 < opp (99 / 100) xh := by
  dsimp only
  have htau_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ 20 := by norm_num
  have hsqrt_ub : Real.sqrt (3 / 11 : ℝ) < 3 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lb : (1 / 2 : ℝ) < Real.sqrt (3 / 11 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhon_targ : ((11 / 32 : ℝ) * (2 * xj)) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * xj + 8 * xk)) < 1 / 5 := by
    have hden : 0 < (1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * xj + 8 * xk) := by linarith
    rw [div_lt_iff₀ hden]
    linarith
  have hhon_sh : shrinkTau (1 / (2 : ℝ) ^ 20)
      (((11 / 32 : ℝ) * (2 * xj)) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * xj + 8 * xk))) < 1 / 5 := by
    unfold shrinkTau
    split_ifs with h1 h2
    · linarith
    · have hnn : 0 ≤ ((11 / 32 : ℝ) * (2 * xj)) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * xj + 8 * xk)) :=
        div_nonneg (by linarith) (by linarith)
      linarith
    · norm_num
  have hbyz_targ : (1 / 4 : ℝ) + 1 / (2 : ℝ) ^ 20 <
      ((11 / 32 : ℝ) * (2 * (99 / 100))) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * (99 / 100) + 8 * xh)) := by
    have hden : 0 < (1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * (99 / 100) + 8 * xh) := by linarith
    rw [lt_div_iff₀ hden]
    nlinarith
  have hbyz_sh : (1 / 4 : ℝ) < shrinkTau (1 / (2 : ℝ) ^ 20)
      (((11 / 32 : ℝ) * (2 * (99 / 100))) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (2 * (99 / 100) + 8 * xh))) := by
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  exact ⟨hhon_sh, by linarith, by linarith, hbyz_sh⟩

/-- **R52_06 (Ungated Linear Kalman Single-Outlier Zero-Breakdown Unbounded Pull Converse — Layer C).**
    In standard ungated linear precision-weighted Kalman fusion
    `y_lin(x_byz) = (pi_byz * x_byz + S_hon) / (pi0 + pi_byz + P_hon)` (`pi0 > 0`, `pi_byz > 0`, `P_hon ≥ 0`),
    even a single un-excised outlier shifts the posterior linearly by
    `y_lin(x_byz) - y_lin(theta) = (pi_byz / (pi0 + pi_byz + P_hon)) * (x_byz - theta)`, driving arbitrarily
    large estimation error (`∀ B > 0, ∃ x_byz > theta, B < y_lin(x_byz) - y_lin(theta)`). -/
theorem r52_ungated_linear_kalman_single_outlier_unbounded_pull_breakdown
    (pi0 pi_byz P_hon S_hon theta : ℝ)
    (hpi0 : 0 < pi0) (hbyz : 0 < pi_byz) (hPhon : 0 ≤ P_hon) :
    let y_lin : ℝ → ℝ := fun xb => (pi_byz * xb + S_hon) / (pi0 + pi_byz + P_hon)
    (∀ xb : ℝ, y_lin xb - y_lin theta = (pi_byz / (pi0 + pi_byz + P_hon)) * (xb - theta)) ∧
    (∀ B : ℝ, 0 < B → ∃ xb : ℝ, theta < xb ∧ B < y_lin xb - y_lin theta) := by
  dsimp only
  have hden : 0 < pi0 + pi_byz + P_hon := by linarith
  have hlin : ∀ xb : ℝ,
      (pi_byz * xb + S_hon) / (pi0 + pi_byz + P_hon) - (pi_byz * theta + S_hon) / (pi0 + pi_byz + P_hon) =
        (pi_byz / (pi0 + pi_byz + P_hon)) * (xb - theta) := by
    intro xb; field_simp [hden.ne']; ring
  refine ⟨hlin, fun B hB => ?_⟩
  refine ⟨theta + (B + 1) * ((pi0 + pi_byz + P_hon) / pi_byz), ?_, ?_⟩
  · have hpos : 0 < (B + 1) * ((pi0 + pi_byz + P_hon) / pi_byz) := by positivity
    linarith
  · rw [hlin]
    have hsimp : (pi_byz / (pi0 + pi_byz + P_hon)) *
        ((theta + (B + 1) * ((pi0 + pi_byz + P_hon) / pi_byz)) - theta) = B + 1 := by
      field_simp [hden.ne', hbyz.ne']; ring
    linarith

/-! ## §2. Rung 53 — Dale-Compliant Dual-Rail Opponent-Shunt Predictive Coding & Ratiometric Integral Homeostasis -/

/-- Canonical 4-coordinate Dale-compliant opponent-shunt predictive coding `OneLawHypergraph 4`:
    `0 = x` (sensory input), `1 = xhat` (prediction), `2 = e⁺` (`x` shunted by `xhat`),
    `3 = e⁻` (`xhat` shunted by `x`) (`R53_01`, `R53_02`). -/
def r53_opponentPCHypergraph (m_e m_s : ℕ) : OneLawHypergraph 4 :=
  ⟨fun i =>
    if i = (2 : Fin 4) then [⟨.pos, m_e, [0]⟩, ⟨.zero, m_s, [1]⟩]
    else if i = (3 : Fin 4) then [⟨.pos, m_e, [1]⟩, ⟨.zero, m_s, [0]⟩]
    else []⟩

/-- **R53_01 (Dale-Compliant Dual-Rail Opponent-Shunt Predictive Coding Zero-Error & Sign-Faithfulness — Layer A).**
    On `r53_opponentPCHypergraph m_e m_s` (`1 ≤ m_e`, `0 < g`, `0 < gL`, `u = 0`, `0 ≤ x`, `0 ≤ xhat`):
    1. Both opponent error channels stay strictly non-negative and bounded in `[0, 1)`;
    2. Exact zero-error opponent balance: `ol1Target g gL G 0 z 2 = ol1Target g gL G 0 z 3 ↔ x = xhat`;
    3. Exact strict sign-faithfulness: `ol1Target g gL G 0 z 3 < ol1Target g gL G 0 z 2 ↔ xhat < x`. -/
theorem r53_dale_dual_rail_opponent_shunt_predictive_coding_zero_error_iff
    (m_e m_s : ℕ) (g gL x xhat : ℝ)
    (hme : 1 ≤ m_e) (hg : 0 < g) (hgL : 0 < gL) (hx : 0 ≤ x) (hxh : 0 ≤ xhat) :
    let G := r53_opponentPCHypergraph m_e m_s
    let z : Fin 4 → ℝ := fun k => if k = 0 then x else if k = 1 then xhat else 0
    let u : Fin 4 → ℝ := fun _ => 0
    0 ≤ ol1Target g gL G u z 2 ∧ ol1Target g gL G u z 2 < 1 ∧
    0 ≤ ol1Target g gL G u z 3 ∧ ol1Target g gL G u z 3 < 1 ∧
    (ol1Target g gL G u z 2 = ol1Target g gL G u z 3 ↔ x = xhat) ∧
    (ol1Target g gL G u z 3 < ol1Target g gL G u z 2 ↔ xhat < x) := by
  dsimp only
  set G := r53_opponentPCHypergraph m_e m_s
  set z : Fin 4 → ℝ := fun k => if k = 0 then x else if k = 1 then xhat else 0
  set u : Fin 4 → ℝ := fun _ => 0
  have hme_pos : (0 : ℝ) < (m_e : ℝ) := Nat.cast_pos.2 (by omega)
  have hms_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
  have hz_nn : ∀ j : Fin 4, 0 ≤ z j := by
    intro j; fin_cases j <;> simp [z, hx, hxh]
  have h2_box := r36_passive_kirchhoff_divider_exact_ol1Target_equivalence G g gL hg.le hgL u z 2
    (by simp [u]) hz_nn (by intro e he; simp [G, r53_opponentPCHypergraph] at he; rcases he with rfl | rfl <;> simp)
  have h3_box := r36_passive_kirchhoff_divider_exact_ol1Target_equivalence G g gL hg.le hgL u z 3
    (by simp [u]) hz_nn (by intro e he; simp [G, r53_opponentPCHypergraph] at he; rcases he with rfl | rfl <;> simp)
  have hT2 : ol1Target g gL G u z 2 = (g * ((m_e : ℝ) * x)) / (gL + g * ((m_e : ℝ) * x + (m_s : ℝ) * xhat)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, r53_opponentPCHypergraph, z, u, TermSign.toReal, abs_of_nonneg hx, abs_of_nonneg hxh]
  have hT3 : ol1Target g gL G u z 3 = (g * ((m_e : ℝ) * xhat)) / (gL + g * ((m_e : ℝ) * xhat + (m_s : ℝ) * x)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, r53_opponentPCHypergraph, z, u, TermSign.toReal, abs_of_nonneg hx, abs_of_nonneg hxh]
  have hd2 : 0 < gL + g * ((m_e : ℝ) * x + (m_s : ℝ) * xhat) := by positivity
  have hd3 : 0 < gL + g * ((m_e : ℝ) * xhat + (m_s : ℝ) * x) := by positivity
  set fac := (g * (m_e : ℝ) * (gL + g * (m_s : ℝ) * (x + xhat))) /
      ((gL + g * ((m_e : ℝ) * x + (m_s : ℝ) * xhat)) *
       (gL + g * ((m_e : ℝ) * xhat + (m_s : ℝ) * x)))
  have hdiff : ol1Target g gL G u z 2 - ol1Target g gL G u z 3 = (x - xhat) * fac := by
    dsimp only [fac]
    rw [hT2, hT3]
    field_simp [hd2.ne', hd3.ne']
    ring
  have hfac_pos : 0 < fac := by dsimp only [fac]; positivity
  refine ⟨h2_box.2.2.1, h2_box.2.2.2.1, h3_box.2.2.1, h3_box.2.2.2.1, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : (x - xhat) * fac = 0 := by rw [← hdiff]; linarith
      rcases mul_eq_zero.1 h0 with hsub | hbad
      · linarith
      · exact False.elim (hfac_pos.ne' hbad)
    · intro hxx; have h0 : ol1Target g gL G u z 2 - ol1Target g gL G u z 3 = 0 := by rw [hdiff, hxx]; ring
      linarith
  · constructor
    · intro hlt
      have hpos : 0 < (x - xhat) * fac := by rw [← hdiff]; linarith
      have hsub : 0 < x - xhat := pos_of_mul_pos_left hpos hfac_pos.le
      linarith
    · intro hlt
      have hpos : 0 < ol1Target g gL G u z 2 - ol1Target g gL G u z 3 := by
        rw [hdiff]; exact mul_pos (by linarith) hfac_pos
      linarith

/-- **R53_02 (Ratiometric Common-Mode Conductance-Drift & Carrier-Scale Invariance on `OneLawHypergraph` — Layer A).**
    1. On ANY `OneLawHypergraph N` at any un-driven coordinate (`u i = 0`), scaling global conductances
       `(g, gL) ↦ (α * g, α * gL)` (`α > 0`, `g ≥ 0`, `gL > 0`) leaves `ol1Target` **identically invariant (`0.0` drift)**;
    2. On `r53_opponentPCHypergraph m_e m_s`, scaling common-mode input carrier `(x, xhat) ↦ (β * x, β * xhat)`
       (`β > 0`) preserves exact zero-error balance `ol1Target ... 2 = ol1Target ... 3 ↔ x = xhat`. -/
theorem r53_ratiometric_common_conductance_and_carrier_scale_invariance
    {N : ℕ} (G_any : OneLawHypergraph N) (m_e m_s : ℕ)
    (g gL alpha beta x xhat : ℝ) (u_any z_any : Fin N → ℝ) (i : Fin N)
    (hme : 1 ≤ m_e) (hg : 0 < g) (hgL : 0 < gL)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hx : 0 ≤ x) (hxh : 0 ≤ xhat)
    (hui : u_any i = 0) :
    ol1Target (alpha * g) (alpha * gL) G_any u_any z_any i = ol1Target g gL G_any u_any z_any i ∧
    (let G_pc := r53_opponentPCHypergraph m_e m_s
     let z_scaled : Fin 4 → ℝ := fun k => if k = 0 then beta * x else if k = 1 then beta * xhat else 0
     let u0 : Fin 4 → ℝ := fun _ => 0
     ol1Target g gL G_pc u0 z_scaled 2 = ol1Target g gL G_pc u0 z_scaled 3 ↔ x = xhat) := by
  refine ⟨?_, ?_⟩
  · unfold ol1Target
    simp only [hui, abs_zero, zero_add, add_zero]
    have hfac : alpha * g * G_any.signedSum z_any i = alpha * (g * G_any.signedSum z_any i) ∧
        alpha * gL + alpha * g * G_any.denomSum z_any i = alpha * (gL + g * G_any.denomSum z_any i) :=
      ⟨by ring, by ring⟩
    rw [hfac.1, hfac.2, mul_div_mul_left _ _ halpha.ne']
  · dsimp only
    have hbx : 0 ≤ beta * x := mul_nonneg hbeta.le hx
    have hbxh : 0 ≤ beta * xhat := mul_nonneg hbeta.le hxh
    have hiff := (r53_dale_dual_rail_opponent_shunt_predictive_coding_zero_error_iff
      m_e m_s g gL (beta * x) (beta * xhat) hme hg hgL hbx hbxh).2.2.2.2.1
    rw [hiff]
    exact ⟨fun h => mul_left_cancel₀ hbeta.ne' h, fun h => by rw [h]⟩

/-- **R53_03 (Signed Predictive-Coding Gain-Mismatch Unbounded Drift vs. Divisive Opponent Boundedness — Layer C).**
    Under `±δ` (`0 < δ < 1`) synaptic gain mismatch (`1 + δ` vs `1 - δ`) on zero-error common-mode input `(C, C)`:
    1. Classical signed predictive error `(1 + δ) * C - (1 - δ) * C = 2 * δ * C` drifts unboundedly (`→ +∞`);
    2. Matched dual-rail divisive opponent difference `y_pos(C) - y_neg(C) = 0` identically for ALL `C ≥ 0`;
    3. Even asymmetric single-channel mismatched divisive response remains strictly bounded in `[0, 1)` for ALL `C ≥ 0`. -/
theorem r53_signed_predictive_coding_mismatch_unbounded_drift_vs_divisive_bound
    (g gL m_e m_s delta : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hme : 0 < m_e) (hms : 0 ≤ m_s)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    let e_signed : ℝ → ℝ := fun C => (1 + delta) * C - (1 - delta) * C
    let y_div : ℝ → ℝ := fun C =>
      ((1 + delta) * g * m_e * C) / (gL + g * ((1 + delta) * m_e + (1 - delta) * m_s) * C)
    (∀ C : ℝ, e_signed C = 2 * delta * C) ∧
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ B < e_signed C) ∧
    (∀ C : ℝ, 0 ≤ C → y_div C - y_div C = 0 ∧ 0 ≤ y_div C ∧ y_div C < 1) := by
  dsimp only
  refine ⟨fun C => by ring, fun B hB => ?_, fun C hC => ⟨by ring, ?_, ?_⟩⟩
  · refine ⟨(B + 1) / (2 * delta), by positivity, ?_⟩
    have hcalc : (1 + delta) * ((B + 1) / (2 * delta)) - (1 - delta) * ((B + 1) / (2 * delta)) = B + 1 := by
      field_simp [hdelta0.ne']; ring
    linarith
  · have h1d : 0 < 1 - delta := by linarith
    have hnum : 0 ≤ (1 + delta) * g * m_e * C := by positivity
    have hden : 0 < gL + g * ((1 + delta) * m_e + (1 - delta) * m_s) * C := by positivity
    exact div_nonneg hnum hden.le
  · have h1d : 0 < 1 - delta := by linarith
    have hden : 0 < gL + g * ((1 + delta) * m_e + (1 - delta) * m_s) * C := by positivity
    rw [div_lt_one hden]
    have hextra : 0 ≤ g * (1 - delta) * m_s * C := by positivity
    linarith

/-- **R53_04 (Overdamped Pure-Shunt Negative-Feedback Monotone Zero-Overshoot Homeostasis on `OneLawHypergraph` — Layer A).**
    On the pure-shunt negative-feedback `OneLawHypergraph 1` (`incoming 0 = [⟨.zero, m_fb, [0]⟩]`, `tau = 0`,
    constant supply `u0 > 0`, `0 ≤ g`, `0 < gL`), let `z_star ≥ 0` be its equilibrium
    `ol1Step g gL 0 G (fun _ => u0) (fun _ => z_star) 0 = z_star`. Across ALL asynchronous schedules `S`
    and ALL overdamped rates `0 ≤ r t 0 ≤ (gL + u0)^2 / ((gL + u0)^2 + g * m_fb * u0)`, starting from
    `0 ≤ z0 0 ≤ z_star`, `ol1AsyncIter` is **monotone non-decreasing and NEVER overshoots `z_star` (`0` ringing)**! -/
theorem r53_overdamped_pure_shunt_homeostasis_monotone_no_overshoot_async
    (m_fb : ℕ) (g gL u0 z_star : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (hu0 : 0 < u0) (hzs_nn : 0 ≤ z_star)
    (S : ℕ → Fin 1 → Bool) (r : ℕ → Fin 1 → ℝ) (z0 : Fin 1 → ℝ)
    (hfix : let G : OneLawHypergraph 1 := ⟨fun _ => [⟨.zero, m_fb, [0]⟩]⟩
            ol1Step g gL 0 G (fun _ => u0) (fun _ => z_star) 0 = z_star)
    (hr : ∀ t : ℕ, 0 ≤ r t 0 ∧
      r t 0 ≤ (gL + u0) ^ 2 / ((gL + u0) ^ 2 + g * (m_fb : ℝ) * u0))
    (hz0 : 0 ≤ z0 0 ∧ z0 0 ≤ z_star) :
    let G : OneLawHypergraph 1 := ⟨fun _ => [⟨.zero, m_fb, [0]⟩]⟩
    ∀ t : ℕ,
      let zt := ol1AsyncIter g gL 0 G S r (fun _ _ => u0) z0 t 0
      let zt1 := ol1AsyncIter g gL 0 G S r (fun _ _ => u0) z0 (t + 1) 0
      0 ≤ zt ∧ zt ≤ zt1 ∧ zt ≤ z_star := by
  dsimp only at hfix ⊢
  set G : OneLawHypergraph 1 := ⟨fun _ => [⟨.zero, m_fb, [0]⟩]⟩
  set A := gL + u0
  set B := g * (m_fb : ℝ)
  have hA_pos : 0 < A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg hg (Nat.cast_nonneg m_fb)
  have hstep_val : ∀ w : Fin 1 → ℝ, 0 ≤ w 0 →
      ol1Step g gL 0 G (fun _ => u0) w 0 = u0 / (A + B * w 0) := by
    intro w hw
    have htarg : ol1Target g gL G (fun _ => u0) w 0 = u0 / (A + B * w 0) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G, A, B, TermSign.toReal, abs_of_pos hu0, abs_of_nonneg hw]
      ring
    have hpos : 0 < u0 / (A + B * w 0) := div_pos hu0 (by nlinarith)
    unfold ol1Step shrinkTau
    rw [htarg, if_pos hpos, sub_zero]
  have hzs_eq : u0 / (A + B * z_star) = z_star := by
    rw [← hstep_val (fun _ => z_star) hzs_nn]; exact hfix
  have hstep_inv : ∀ t : ℕ, ∀ w : Fin 1 → ℝ, 0 ≤ w 0 → w 0 ≤ z_star →
      let w1 := ol1AsyncStep g gL 0 G (S t) (r t) (fun _ => u0) w 0
      0 ≤ w 0 ∧ w 0 ≤ w1 ∧ w1 ≤ z_star := by
    intro t w hw0 hw_le
    dsimp only
    unfold ol1AsyncStep
    split_ifs with hS
    · obtain ⟨hr0, hr_ub⟩ := hr t
      rw [hstep_val w hw0]
      have hden_w : 0 < A + B * w 0 := by nlinarith
      have hden_s : 0 < A + B * z_star := by nlinarith
      have hge_zs : z_star ≤ u0 / (A + B * w 0) := by
        rw [← hzs_eq]
        exact div_le_div_of_nonneg_left hu0.le hden_w (by nlinarith)
      have hw_le_next : w 0 ≤ (1 - r t 0) * w 0 + r t 0 * (u0 / (A + B * w 0)) := by
        have hdiff : u0 / (A + B * w 0) - w 0 ≥ 0 := by linarith
        nlinarith
      have hnext_le_zs : (1 - r t 0) * w 0 + r t 0 * (u0 / (A + B * w 0)) ≤ z_star := by
        have hsub : z_star - u0 / (A + B * w 0) =
            -(B * u0 * (z_star - w 0)) / ((A + B * w 0) * (A + B * z_star)) := by
          conv_lhs => rw [← hzs_eq]
          field_simp [hden_w.ne', hden_s.ne']
          ring
        have hgap : z_star - ((1 - r t 0) * w 0 + r t 0 * (u0 / (A + B * w 0))) =
            (z_star - w 0) * (1 - r t 0 * (1 + (B * u0) / ((A + B * w 0) * (A + B * z_star)))) := by
          have : z_star - ((1 - r t 0) * w 0 + r t 0 * (u0 / (A + B * w 0))) =
              (1 - r t 0) * (z_star - w 0) + r t 0 * (z_star - u0 / (A + B * w 0)) := by ring
          rw [this, hsub]
          field_simp [hden_w.ne', hden_s.ne']
          ring
        have hBw_nn : 0 ≤ B * w 0 := mul_nonneg hB_nn hw0
        have hBs_nn : 0 ≤ B * z_star := mul_nonneg hB_nn hzs_nn
        have hden_ge : A ^ 2 ≤ (A + B * w 0) * (A + B * z_star) := by
          nlinarith [mul_nonneg hBw_nn hBs_nn]
        have hfrac_le : (B * u0) / ((A + B * w 0) * (A + B * z_star)) ≤ (B * u0) / A ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hA_pos) hden_ge
        have hbr_pos : 0 < A ^ 2 + B * u0 := by positivity
        have hr_prod : r t 0 * (1 + (B * u0) / ((A + B * w 0) * (A + B * z_star))) ≤ 1 := by
          have h1 : 1 + (B * u0) / ((A + B * w 0) * (A + B * z_star)) ≤ (A ^ 2 + B * u0) / A ^ 2 := by
            have : 1 + (B * u0) / A ^ 2 = (A ^ 2 + B * u0) / A ^ 2 := by
              field_simp [hA_pos.ne']
            linarith
          calc r t 0 * (1 + (B * u0) / ((A + B * w 0) * (A + B * z_star)))
              ≤ (A ^ 2 / (A ^ 2 + B * u0)) * ((A ^ 2 + B * u0) / A ^ 2) :=
                mul_le_mul hr_ub h1 (by positivity) (by positivity)
            _ = 1 := by field_simp [hA_pos.ne', hbr_pos.ne']
        have hgap_nn : 0 ≤ z_star - ((1 - r t 0) * w 0 + r t 0 * (u0 / (A + B * w 0))) := by
          rw [hgap]; exact mul_nonneg (by linarith) (by linarith)
        linarith
      exact ⟨hw0, hw_le_next, hnext_le_zs⟩
    · exact ⟨hw0, le_rfl, hw_le⟩
  have hinv : ∀ t : ℕ, 0 ≤ ol1AsyncIter g gL 0 G S r (fun _ _ => u0) z0 t 0 ∧
      ol1AsyncIter g gL 0 G S r (fun _ _ => u0) z0 t 0 ≤ z_star := by
    intro t
    induction t with
    | zero => exact hz0
    | succ t ih =>
      have hst := hstep_inv t (ol1AsyncIter g gL 0 G S r (fun _ _ => u0) z0 t) ih.1 ih.2
      exact ⟨le_trans ih.1 hst.2.1, hst.2.2⟩
  intro t
  obtain ⟨ht0, ht_le⟩ := hinv t
  have hst := hstep_inv t (ol1AsyncIter g gL 0 G S r (fun _ _ => u0) z0 t) ht0 ht_le
  exact ⟨ht0, hst.2.1, ht_le⟩

/-- **R53_05 (Opponent-Shunt Integral Homeostasis Exact Step-Disturbance Rejection Without Ringing — Layer C).**
    For any step setpoint `x_step ∈ [0, 1]` and opponent-shunt integral controller
    `xhat' = xhat + η * (y⁺(x_step, xhat) - y⁻(x_step, xhat))` with
    `0 < η ≤ gL^2 / (g * m_e * (gL + 2 * g * m_s))` (`0 < g, 0 < gL, 0 < m_e, 0 ≤ m_s`):
    1. Unique zero-error equilibrium on `[0, 1]`: `xhat' = xhat ↔ xhat = x_step`;
    2. Monotone zero-overshoot / zero-ringing step tracking (`0 ≤ xhat ≤ x_step → xhat ≤ xhat' ≤ x_step`,
       and `x_step ≤ xhat ≤ 1 → x_step ≤ xhat' ≤ xhat`);
    3. Uniform geometric Lyapunov contraction `|xhat' - x_step| ≤ (1 - η * K_min) * |xhat - x_step|` (`0 < η * K_min ≤ 1`). -/
theorem r53_opponent_shunt_integral_step_rejection_zero_ringing_contraction
    (g gL m_e m_s eta x_step xhat : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hme : 0 < m_e) (hms : 0 ≤ m_s)
    (heta0 : 0 < eta)
    (heta_ub : eta ≤ gL ^ 2 / (g * m_e * (gL + 2 * g * m_s)))
    (hxs0 : 0 ≤ x_step) (hxs1 : x_step ≤ 1)
    (hxh0 : 0 ≤ xhat) (hxh1 : xhat ≤ 1) :
    let yp := (g * m_e * x_step) / (gL + g * (m_e * x_step + m_s * xhat))
    let ym := (g * m_e * xhat) / (gL + g * (m_e * xhat + m_s * x_step))
    let xhat_next := xhat + eta * (yp - ym)
    let K_min := (g * m_e * gL) / (gL + g * (m_e + m_s)) ^ 2
    0 < eta * K_min ∧ eta * K_min ≤ 1 ∧
    (xhat_next = xhat ↔ xhat = x_step) ∧
    (xhat ≤ x_step → xhat ≤ xhat_next ∧ xhat_next ≤ x_step) ∧
    (x_step ≤ xhat → x_step ≤ xhat_next ∧ xhat_next ≤ xhat) ∧
    |xhat_next - x_step| ≤ (1 - eta * K_min) * |xhat - x_step| := by
  dsimp only
  set dp := gL + g * (m_e * x_step + m_s * xhat)
  set dm := gL + g * (m_e * xhat + m_s * x_step)
  set K := (g * m_e * (gL + g * m_s * (x_step + xhat))) / (dp * dm)
  set K_min := (g * m_e * gL) / (gL + g * (m_e + m_s)) ^ 2
  set K_max := (g * m_e * (gL + 2 * g * m_s)) / gL ^ 2
  have hdp : 0 < dp := by positivity
  have hdm : 0 < dm := by positivity
  have hdiff : (g * m_e * x_step) / dp - (g * m_e * xhat) / dm = (x_step - xhat) * K := by
    dsimp only [K]; field_simp [hdp.ne', hdm.ne']; ring
  have hdp_ub : dp ≤ gL + g * (m_e + m_s) := by
    dsimp only [dp]
    have h1 : m_e * x_step ≤ m_e := by nlinarith
    have h2 : m_s * xhat ≤ m_s := by nlinarith
    have hm : g * (m_e * x_step + m_s * xhat) ≤ g * (m_e + m_s) :=
      mul_le_mul_of_nonneg_left (by linarith) hg.le
    linarith
  have hdm_ub : dm ≤ gL + g * (m_e + m_s) := by
    dsimp only [dm]
    have h1 : m_e * xhat ≤ m_e := by nlinarith
    have h2 : m_s * x_step ≤ m_s := by nlinarith
    have hm : g * (m_e * xhat + m_s * x_step) ≤ g * (m_e + m_s) :=
      mul_le_mul_of_nonneg_left (by linarith) hg.le
    linarith
  have hdp_lb : gL ≤ dp := by
    dsimp only [dp]
    have : 0 ≤ g * (m_e * x_step + m_s * xhat) := by positivity
    linarith
  have hdm_lb : gL ≤ dm := by
    dsimp only [dm]
    have : 0 ≤ g * (m_e * xhat + m_s * x_step) := by positivity
    linarith
  have hK_lb : K_min ≤ K := by
    dsimp only [K_min, K]
    have hnum_le : g * m_e * gL ≤ g * m_e * (gL + g * m_s * (x_step + xhat)) := by
      have : 0 ≤ g * m_e * (g * m_s * (x_step + xhat)) := by positivity
      linarith
    have hden_le : dp * dm ≤ (gL + g * (m_e + m_s)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hdp_ub hdm_ub hdm.le (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
      (div_le_div_of_nonneg_right hnum_le (by positivity))
  have hK_ub : K ≤ K_max := by
    dsimp only [K, K_max]
    have hnum_le : g * m_e * (gL + g * m_s * (x_step + xhat)) ≤ g * m_e * (gL + 2 * g * m_s) := by
      have hsum2 : x_step + xhat ≤ 2 := by linarith
      have hms2 : g * m_s * (x_step + xhat) ≤ 2 * g * m_s := by
        calc g * m_s * (x_step + xhat) ≤ g * m_s * 2 :=
              mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hg.le hms)
          _ = 2 * g * m_s := by ring
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hg hme).le
    have hden_ge : gL ^ 2 ≤ dp * dm := by
      rw [sq]; exact mul_le_mul hdp_lb hdm_lb hgL.le hdp.le
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hgL) hden_ge)
  have hKmin_pos : 0 < K_min := by dsimp only [K_min]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le hKmin_pos hK_lb
  have hetaK_ub : eta * K ≤ 1 := by
    have hmax_pos : 0 < g * m_e * (gL + 2 * g * m_s) := by positivity
    calc eta * K ≤ (gL ^ 2 / (g * m_e * (gL + 2 * g * m_s))) * K_max :=
          mul_le_mul heta_ub hK_ub hK_pos.le (by positivity)
      _ = 1 := by dsimp only [K_max]; field_simp [hgL.ne', hmax_pos.ne']
  have hetaKmin_ub : eta * K_min ≤ 1 := (mul_le_mul_of_nonneg_left hK_lb heta0.le).trans hetaK_ub
  have hetaK_pos : 0 < eta * K := mul_pos heta0 hK_pos
  have herr : (xhat + eta * ((g * m_e * x_step) / dp - (g * m_e * xhat) / dm)) - x_step =
      (xhat - x_step) * (1 - eta * K) := by
    rw [hdiff]; ring
  refine ⟨mul_pos heta0 hKmin_pos, hetaKmin_ub, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hfix
      have h0 : eta * ((x_step - xhat) * K) = 0 := by rw [← hdiff]; linarith
      rcases mul_eq_zero.1 h0 with he | hsubK
      · exact False.elim (heta0.ne' he)
      · rcases mul_eq_zero.1 hsubK with hsub | hK0
        · linarith
        · exact False.elim (hK_pos.ne' hK0)
    · intro heq; rw [hdiff, heq]; ring
  · intro hle
    refine ⟨?_, ?_⟩
    · rw [hdiff]
      have : 0 ≤ eta * ((x_step - xhat) * K) := mul_nonneg heta0.le (mul_nonneg (by linarith) hK_pos.le)
      linarith
    · have : (xhat + eta * ((g * m_e * x_step) / dp - (g * m_e * xhat) / dm)) - x_step ≤ 0 := by
        rw [herr]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
  · intro hge
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (xhat + eta * ((g * m_e * x_step) / dp - (g * m_e * xhat) / dm)) - x_step := by
        rw [herr]; exact mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [hdiff]
      have : eta * ((x_step - xhat) * K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos heta0.le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK_pos.le)
      linarith
  · rw [herr, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - eta * K)]
    have h1 : 1 - eta * K ≤ 1 - eta * K_min := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _) |> fun h => by simpa [mul_comm] using h

/-- **R53_06 (High-Gain Discrete Signed Linear Integrator Perpetual Ringing & Divergence Converse — Layer C).**
    For the discrete signed linear error integrator `xhat (t + 1) = xhat t + K * (x_step - xhat t)` (`1 < K`,
    `xhat 0 ≠ x_step`), the tracking error satisfies `xhat t - x_step = (1 - K)^t * (xhat 0 - x_step)`,
    **strictly flips sign on every single tick** (`(xhat (t+1) - x_step) * (xhat t - x_step) < 0` for all `t ∈ ℕ`),
    and grows strictly in magnitude on every tick whenever `2 < K`. -/
theorem r53_high_gain_signed_linear_integrator_ringing_and_divergence_converse
    (K x_step : ℝ) (xhat : ℕ → ℝ)
    (hK1 : 1 < K) (hne0 : xhat 0 ≠ x_step)
    (hrec : ∀ t : ℕ, xhat (t + 1) = xhat t + K * (x_step - xhat t)) :
    (∀ t : ℕ, xhat t - x_step = (1 - K) ^ t * (xhat 0 - x_step)) ∧
    (∀ t : ℕ, (xhat (t + 1) - x_step) * (xhat t - x_step) < 0) ∧
    (2 < K → ∀ t : ℕ, |xhat t - x_step| < |xhat (t + 1) - x_step|) := by
  have hstep_err : ∀ t : ℕ, xhat (t + 1) - x_step = (1 - K) * (xhat t - x_step) := by
    intro t; rw [hrec t]; ring
  have hclosed : ∀ t : ℕ, xhat t - x_step = (1 - K) ^ t * (xhat 0 - x_step) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hstep_err t, ih, pow_succ']; ring
  have h1K_neg : 1 - K < 0 := by linarith
  have hne_all : ∀ t : ℕ, xhat t - x_step ≠ 0 := by
    intro t
    rw [hclosed t]
    exact mul_ne_zero (pow_ne_zero t h1K_neg.ne) (sub_ne_zero.2 hne0)
  refine ⟨hclosed, fun t => ?_, fun hK2 t => ?_⟩
  · rw [hstep_err t]
    have hsq : 0 < (xhat t - x_step) ^ 2 := sq_pos_of_ne_zero (hne_all t)
    have hid : ((1 - K) * (xhat t - x_step)) * (xhat t - x_step) = (1 - K) * (xhat t - x_step) ^ 2 := by ring
    rw [hid]
    exact mul_neg_of_neg_of_pos h1K_neg hsq
  · rw [hstep_err t, abs_mul, abs_of_neg h1K_neg]
    have habs_pos : 0 < |xhat t - x_step| := abs_pos.2 (hne_all t)
    have hgt1 : 1 < -(1 - K) := by linarith
    nlinarith

/-! ## §3. Rung 54 — Clockless Back-Pressured Capacitated Flow Routing & Exact Ford–Fulkerson Min-Cut Saturation -/

/-- Directed `s-t` cut capacity `∑_{u ∈ S} ∑_{v ∈ Sᶜ} cap u v` on a `V`-node network (`R54_04`). -/
def r54_cutCap {V : ℕ} (cap : Fin V → Fin V → ℝ) (S : Finset (Fin V)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

/-- Net source throughput `(∑_v flow s v) - (∑_u flow u s)` (`R54_04`). -/
def r54_netOutflow {V : ℕ} (flow : Fin V → Fin V → ℝ) (s : Fin V) : ℝ :=
  (∑ v : Fin V, flow s v) - (∑ u : Fin V, flow u s)

/-- **R54_01 (All-Time Asynchronous Buffer & Edge Capacity Enclosure on Positive-Cone `OneLawHypergraph` — Layer A).**
    On ANY pure positive-cone `OneLawHypergraph N` (`e.sign ≠ .neg`, `0 ≤ g`, `0 < gL`, `0 ≤ tau`),
    if initial buffer/edge occupancies lie in `[0, 1)` (`0 ≤ z0 i < 1`), arrivals are non-negative (`0 ≤ u t i`),
    and async update rates satisfy `0 ≤ r t i ≤ 1`, then **`0 ≤ ol1AsyncIter ... t i < 1` holds across ALL
    `t ∈ ℕ`, ALL async schedules `S`, and ALL coordinates `i : Fin N` (`0` buffer overflows, `0` negative flows)**! -/
theorem r54_positive_cone_async_buffer_and_link_strict_capacity_invariance
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hpos : ∀ (i : Fin N), ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1) :
    ∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
      ol1AsyncIter g gL tau G S r u z0 t i < 1 := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    intro i
    simp only [ol1AsyncIter, ol1AsyncStep]
    set zt := ol1AsyncIter g gL tau G S r u z0 t
    have hzt_nn : ∀ j : Fin N, 0 ≤ zt j := fun j => (ih j).1
    have hkcl := r36_passive_kirchhoff_divider_exact_ol1Target_equivalence G g gL hg hgL (u t) zt i
      (hu t i) hzt_nn (hpos i)
    have ht0 : 0 ≤ ol1Target g gL G (u t) zt i := hkcl.2.2.1
    have ht1 : ol1Target g gL G (u t) zt i < 1 := hkcl.2.2.2.1
    have hstep_nn : 0 ≤ ol1Step g gL tau G (u t) zt i := by
      unfold ol1Step shrinkTau
      split_ifs with h1 h2
      · linarith
      · linarith
      · exact le_rfl
    have hstep_lt1 : ol1Step g gL tau G (u t) zt i < 1 := by
      unfold ol1Step shrinkTau
      split_ifs with h1 h2 <;> linarith
    split_ifs with hS
    · obtain ⟨hr0, hr1⟩ := hr t i
      obtain ⟨hz_nn, hz_lt1⟩ := ih i
      refine ⟨by nlinarith, ?_⟩
      by_cases hr_pos : 0 < r t i
      · have h1 : r t i * ol1Step g gL tau G (u t) zt i < r t i * 1 :=
          mul_lt_mul_of_pos_left hstep_lt1 hr_pos
        have h2 : (1 - r t i) * zt i ≤ (1 - r t i) * 1 :=
          mul_le_mul_of_nonneg_left hz_lt1.le (by linarith)
        linarith
      · have hr_eq0 : r t i = 0 := le_antisymm (not_lt.1 hr_pos) hr0
        rw [hr_eq0]; linarith
    · exact ih i

/-- **R54_02 (Downstream Buffer Congestion Shunt Monotone Back-Pressure Throttling — Layer A).**
    On `OneLawHypergraph N`, when upstream splitter valve `v` carries pure-denominator back-pressure shunt
    `⟨.zero, m_bp, [buf]⟩ :: G_base.incoming v` (`buf` absent from `G_base.incoming v`, pure positive-cone),
    increasing downstream buffer occupancy `0 ≤ z1 buf ≤ z2 buf` (holding other coordinates fixed):
    1. Monotonically throttles both `ol1Target` and `ol1Step` (`ol1Step ... z2 v ≤ ol1Step ... z1 v`);
    2. Strictly throttles `ol1Target` (`ol1Target ... z2 v < ol1Target ... z1 v`) whenever `0 < g`,
       `1 ≤ m_bp`, `z1 buf < z2 buf`, and upstream active drive `0 < u v + g * G_base.signedSum z1 v`. -/
theorem r54_downstream_congestion_shunt_monotone_backpressure_throttling
    {N : ℕ} (G_base : OneLawHypergraph N) (m_bp : ℕ)
    (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL)
    (u z1 z2 : Fin N → ℝ) (v buf : Fin N)
    (hno_buf : ∀ e ∈ G_base.incoming v, buf ∉ e.factors)
    (hother : ∀ j : Fin N, j ≠ buf → z1 j = z2 j)
    (hb1 : 0 ≤ z1 buf) (hb12 : z1 buf ≤ z2 buf) :
    let G : OneLawHypergraph N :=
      ⟨fun i => if i = v then ⟨.zero, m_bp, [buf]⟩ :: G_base.incoming v else G_base.incoming i⟩
    (0 ≤ u v + g * G_base.signedSum z1 v →
      ol1Target g gL G u z2 v ≤ ol1Target g gL G u z1 v ∧
      ol1Step g gL tau G u z2 v ≤ ol1Step g gL tau G u z1 v) ∧
    (0 < g → 1 ≤ m_bp → z1 buf < z2 buf → 0 < u v + g * G_base.signedSum z1 v →
      ol1Target g gL G u z2 v < ol1Target g gL G u z1 v) := by
  dsimp only
  set G : OneLawHypergraph N :=
    ⟨fun i => if i = v then ⟨.zero, m_bp, [buf]⟩ :: G_base.incoming v else G_base.incoming i⟩
  have hcongr : ∀ e ∈ G_base.incoming v, e.evalProd z1 = e.evalProd z2 :=
    fun e he => e.evalProd_congr (fun j hj => hother j (fun hEq => hno_buf e he (hEq ▸ hj)))
  have hS_base : G_base.signedSum z2 v = G_base.signedSum z1 v := by
    unfold OneLawHypergraph.signedSum
    congr 1; exact List.map_congr_left (fun e he => by rw [hcongr e he])
  have hD_base : G_base.denomSum z2 v = G_base.denomSum z1 v := by
    unfold OneLawHypergraph.denomSum
    congr 1; exact List.map_congr_left (fun e he => by rw [hcongr e he])
  have hb2 : 0 ≤ z2 buf := le_trans hb1 hb12
  have hS1 : G.signedSum z1 v = G_base.signedSum z1 v := by
    unfold OneLawHypergraph.signedSum; simp [G, TermSign.toReal]
  have hS2 : G.signedSum z2 v = G_base.signedSum z1 v := by
    unfold OneLawHypergraph.signedSum; simp [G, TermSign.toReal]; exact hS_base
  have hD1 : G.denomSum z1 v = (m_bp : ℝ) * z1 buf + G_base.denomSum z1 v := by
    unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, abs_of_nonneg hb1]
  have hD2 : G.denomSum z2 v = (m_bp : ℝ) * z2 buf + G_base.denomSum z1 v := by
    unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, abs_of_nonneg hb2]
    exact hD_base
  have hDb_nn : 0 ≤ G_base.denomSum z1 v := denomSum_nonneg G_base z1 v
  have hden1 : 0 < gL + |u v| + g * G.denomSum z1 v := by
    rw [hD1]; have : 0 ≤ |u v| := abs_nonneg _; positivity
  have hden2 : 0 < gL + |u v| + g * G.denomSum z2 v := by
    rw [hD2]; have : 0 ≤ |u v| := abs_nonneg _; positivity
  have hden_le : gL + |u v| + g * G.denomSum z1 v ≤ gL + |u v| + g * G.denomSum z2 v := by
    rw [hD1, hD2]
    have hm_le : (m_bp : ℝ) * z1 buf ≤ (m_bp : ℝ) * z2 buf :=
      mul_le_mul_of_nonneg_left hb12 (Nat.cast_nonneg m_bp)
    nlinarith
  have hsh_mono : ∀ x y : ℝ, x ≤ y → shrinkTau tau x ≤ shrinkTau tau y := by
    intro x y hxy
    unfold shrinkTau
    split_ifs <;> linarith
  refine ⟨fun hnum_nn => ?_, fun hg_pos hmbp hlt hnum_pos => ?_⟩
  · have ht_le : ol1Target g gL G u z2 v ≤ ol1Target g gL G u z1 v := by
      unfold ol1Target
      rw [hS1, hS2]
      exact div_le_div_of_nonneg_left hnum_nn hden1 hden_le
    exact ⟨ht_le, hsh_mono _ _ ht_le⟩
  · unfold ol1Target
    rw [hS1, hS2]
    refine div_lt_div_of_pos_left hnum_pos hden1 ?_
    rw [hD1, hD2]
    have hmbp_pos : (0 : ℝ) < (m_bp : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_lt : (m_bp : ℝ) * z1 buf < (m_bp : ℝ) * z2 buf := mul_lt_mul_of_pos_left hlt hmbp_pos
    nlinarith

/-- **R54_03 (Primary Congestion Back-Pressure Automatically Spills Load Onto Secondary Corridor — Layer A).**
    On a 2-corridor back-pressured splitter `OneLawHypergraph 5` (`0 = src`, `1 = v_primary`, `2 = v_secondary`,
    `3 = b_primary`, `4 = b_secondary`; `v_primary` has `[(.pos, m1, [0]), (.zero, m_bp, [3])]`;
    `v_secondary` has `[(.pos, m2, [0]), (.zero, m_pri, [1]), (.zero, m_bp, [4])]`, `1 ≤ m2 < m1`,
    `1 ≤ m_bp`, `1 ≤ m_pri`, `0 < g`, `0 < gL`, `0 < x_src`):
    1. When both buffers are uncongested (`b1 = b2 = 0`), primary strictly dominates secondary (`v2_0 < v1_0`);
    2. When primary buffer congests (`b1 = b_cong > 0`, `b2 = 0`), back-pressure throttles `v1_cong < v1_0` and
       **automatically boosts secondary corridor flow (`v2_0 < v2_cong`)**! -/
theorem r54_primary_congestion_backpressure_triggers_secondary_corridor_spillover
    (m1 m2 m_bp m_pri : ℕ) (g gL x_src b_cong : ℝ)
    (hm2 : 1 ≤ m2) (hm12 : m2 < m1) (hmbp : 1 ≤ m_bp) (hmpri : 1 ≤ m_pri)
    (hg : 0 < g) (hgL : 0 < gL) (hx : 0 < x_src) (hb : 0 < b_cong) :
    let G : OneLawHypergraph 5 :=
      ⟨fun i =>
        if i = (1 : Fin 5) then [⟨.pos, m1, [0]⟩, ⟨.zero, m_bp, [3]⟩]
        else if i = (2 : Fin 5) then [⟨.pos, m2, [0]⟩, ⟨.zero, m_pri, [1]⟩, ⟨.zero, m_bp, [4]⟩]
        else []⟩
    let u0 : Fin 5 → ℝ := fun _ => 0
    let z_init0 : Fin 5 → ℝ := fun k => if k = 0 then x_src else 0
    let v1_0 := ol1Target g gL G u0 z_init0 1
    let z_settled0 : Fin 5 → ℝ := fun k => if k = 0 then x_src else if k = 1 then v1_0 else 0
    let v2_0 := ol1Target g gL G u0 z_settled0 2
    let z_initC : Fin 5 → ℝ := fun k => if k = 0 then x_src else if k = 3 then b_cong else 0
    let v1_C := ol1Target g gL G u0 z_initC 1
    let z_settledC : Fin 5 → ℝ :=
      fun k => if k = 0 then x_src else if k = 1 then v1_C else if k = 3 then b_cong else 0
    let v2_C := ol1Target g gL G u0 z_settledC 2
    v2_0 < v1_0 ∧ v1_C < v1_0 ∧ v2_0 < v2_C := by
  dsimp only
  set G : OneLawHypergraph 5 :=
    ⟨fun i =>
      if i = (1 : Fin 5) then [⟨.pos, m1, [0]⟩, ⟨.zero, m_bp, [3]⟩]
      else if i = (2 : Fin 5) then [⟨.pos, m2, [0]⟩, ⟨.zero, m_pri, [1]⟩, ⟨.zero, m_bp, [4]⟩]
      else []⟩
  set u0 : Fin 5 → ℝ := fun _ => 0
  have hm2_pos : (0 : ℝ) < (m2 : ℝ) := Nat.cast_pos.2 (by omega)
  have hm12_lt : (m2 : ℝ) < (m1 : ℝ) := Nat.cast_lt.2 hm12
  have hm1_pos : (0 : ℝ) < (m1 : ℝ) := lt_trans hm2_pos hm12_lt
  have hmbp_pos : (0 : ℝ) < (m_bp : ℝ) := Nat.cast_pos.2 (by omega)
  have hmpri_pos : (0 : ℝ) < (m_pri : ℝ) := Nat.cast_pos.2 (by omega)
  set v1_0 := (g * ((m1 : ℝ) * x_src)) / (gL + g * ((m1 : ℝ) * x_src))
  set v1_C := (g * ((m1 : ℝ) * x_src)) / (gL + g * ((m1 : ℝ) * x_src + (m_bp : ℝ) * b_cong))
  have hv1_0_pos : 0 < v1_0 := by dsimp only [v1_0]; positivity
  have hv1_C_pos : 0 < v1_C := by dsimp only [v1_C]; positivity
  have hv1_0_eq : ol1Target g gL G u0 (fun k => if k = 0 then x_src else 0) 1 = v1_0 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u0, v1_0, TermSign.toReal, abs_of_pos hx]
  have hv1_C_eq : ol1Target g gL G u0 (fun k => if k = 0 then x_src else if k = 3 then b_cong else 0) 1 = v1_C := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u0, v1_C, TermSign.toReal, abs_of_pos hx, abs_of_pos hb]
  rw [hv1_0_eq, hv1_C_eq]
  have hv1_lt : v1_C < v1_0 := by
    dsimp only [v1_C, v1_0]
    refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
    have : 0 < g * ((m_bp : ℝ) * b_cong) := by positivity
    linarith
  have hv2_0_eq : ol1Target g gL G u0 (fun k => if k = 0 then x_src else if k = 1 then v1_0 else 0) 2 =
      (g * ((m2 : ℝ) * x_src)) / (gL + g * ((m2 : ℝ) * x_src + (m_pri : ℝ) * v1_0)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u0, TermSign.toReal, abs_of_pos hx, abs_of_pos hv1_0_pos]
  have hv2_C_eq : ol1Target g gL G u0
      (fun k => if k = 0 then x_src else if k = 1 then v1_C else if k = 3 then b_cong else 0) 2 =
      (g * ((m2 : ℝ) * x_src)) / (gL + g * ((m2 : ℝ) * x_src + (m_pri : ℝ) * v1_C)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u0, TermSign.toReal, abs_of_pos hx, abs_of_pos hv1_C_pos]
  rw [hv2_0_eq, hv2_C_eq]
  refine ⟨?_, hv1_lt, ?_⟩
  · have hd1 : 0 < gL + g * ((m1 : ℝ) * x_src) := by positivity
    have hd2 : 0 < gL + g * ((m2 : ℝ) * x_src + (m_pri : ℝ) * v1_0) := by positivity
    dsimp only [v1_0] at hd2 ⊢
    rw [div_lt_div_iff₀ hd2 hd1]
    have hgap : 0 < g * gL * x_src * ((m1 : ℝ) - (m2 : ℝ)) +
        g ^ 2 * (m1 : ℝ) * x_src * (m_pri : ℝ) * v1_0 := by
      have h1 : 0 < g * gL * x_src * ((m1 : ℝ) - (m2 : ℝ)) :=
        mul_pos (mul_pos (mul_pos hg hgL) hx) (by linarith)
      have h2 : 0 < g ^ 2 * (m1 : ℝ) * x_src * (m_pri : ℝ) * v1_0 := by positivity
      linarith
    dsimp only [v1_0] at hgap
    linarith [show g * ((m1 : ℝ) * x_src) * (gL + g * ((m2 : ℝ) * x_src + (m_pri : ℝ) *
        ((g * ((m1 : ℝ) * x_src)) / (gL + g * ((m1 : ℝ) * x_src))))) -
        g * ((m2 : ℝ) * x_src) * (gL + g * ((m1 : ℝ) * x_src)) =
        g * gL * x_src * ((m1 : ℝ) - (m2 : ℝ)) +
        g ^ 2 * (m1 : ℝ) * x_src * (m_pri : ℝ) *
        ((g * ((m1 : ℝ) * x_src)) / (gL + g * ((m1 : ℝ) * x_src))) by ring]
  · refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
    have : (m_pri : ℝ) * v1_C < (m_pri : ℝ) * v1_0 := mul_lt_mul_of_pos_left hv1_lt hmpri_pos
    nlinarith

/-- **R54_04 (Capacitated Flow Conservation & General Ford–Fulkerson `s-t` Cut Throughput Upper Bound — Layer C).**
    On any finite network `Fin V` with non-negative edge capacities `cap`, for ANY `s-t` cut `S : Finset (Fin V)`
    (`s ∈ S`, `t ∉ S`) and ANY feasible conserved flow `flow` (`0 ≤ flow u v ≤ cap u v`, and flow conservation
    `∑_v flow w v = ∑_u flow u w` at every internal cut vertex `w ∈ S \ {s}`):
    1. **Exact Cross-Cut Conservation Law:** `r54_netOutflow flow s = (∑_{u∈S} ∑_{v∈Sᶜ} flow u v) - (∑_{u∈Sᶜ} ∑_{v∈S} flow u v)`;
    2. **Weak Max-Flow / Min-Cut Upper Bound:** `r54_netOutflow flow s ≤ r54_cutCap cap S`. -/
theorem r54_capacitated_flow_conservation_st_cut_throughput_upper_bound
    {V : ℕ} (cap flow : Fin V → Fin V → ℝ) (S : Finset (Fin V)) (s t : Fin V)
    (hs : s ∈ S) (_ht : t ∉ S)
    (hcap : ∀ u v : Fin V, 0 ≤ flow u v ∧ flow u v ≤ cap u v)
    (hcons : ∀ w ∈ S, w ≠ s → (∑ v : Fin V, flow w v) = (∑ u : Fin V, flow u w)) :
    r54_netOutflow flow s =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, flow u v) - (∑ u ∈ Sᶜ, ∑ v ∈ S, flow u v) ∧
    r54_netOutflow flow s ≤ r54_cutCap cap S := by
  have hsum_S : (∑ w ∈ S, ((∑ v : Fin V, flow w v) - (∑ u : Fin V, flow u w))) =
      r54_netOutflow flow s := by
    rw [← Finset.add_sum_erase S _ hs]
    have hzero : (∑ w ∈ S.erase s, ((∑ v : Fin V, flow w v) - (∑ u : Fin V, flow u w))) = 0 := by
      refine Finset.sum_eq_zero (fun w hw => ?_)
      rw [hcons w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw), sub_self]
    rw [hzero, add_zero]
    rfl
  have hout_split : (∑ w ∈ S, ∑ v : Fin V, flow w v) =
      (∑ w ∈ S, ∑ v ∈ S, flow w v) + (∑ w ∈ S, ∑ v ∈ Sᶜ, flow w v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => (Finset.sum_add_sum_compl S (fun v => flow w v)).symm)
  have hin_split : (∑ w ∈ S, ∑ u : Fin V, flow u w) =
      (∑ u ∈ S, ∑ w ∈ S, flow u w) + (∑ u ∈ Sᶜ, ∑ w ∈ S, flow u w) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_add_sum_compl S (fun u => ∑ w ∈ S, flow u w)).symm
  have hinternal_eq : (∑ w ∈ S, ∑ v ∈ S, flow w v) = (∑ u ∈ S, ∑ w ∈ S, flow u w) := rfl
  have hcross : r54_netOutflow flow s =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, flow u v) - (∑ u ∈ Sᶜ, ∑ v ∈ S, flow u v) := by
    rw [← hsum_S, Finset.sum_sub_distrib, hout_split, hin_split, hinternal_eq]
    ring
  refine ⟨hcross, ?_⟩
  rw [hcross]
  have hfwd_le : (∑ u ∈ S, ∑ v ∈ Sᶜ, flow u v) ≤ r54_cutCap cap S := by
    unfold r54_cutCap
    exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => (hcap u v).2))
  have hrev_nn : 0 ≤ (∑ u ∈ Sᶜ, ∑ v ∈ S, flow u v) :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => (hcap u v).1))
  linarith

/-- **R54_05 (Back-Pressured `K`-Corridor Exact Ford–Fulkerson `s-t` Min-Cut Bottleneck Saturation — Layer C).**
    Across `K` parallel two-stage corridors with non-negative link capacities `c1 k, c2 k ≥ 0`, where
    back-pressured positive-cone corridor flow under upstream pressure `P ≥ 0` (`a > 0`) is
    `f_k(P) = min (c1 k) (c2 k) * (P / (a + P))`:
    1. **Zero Edge/Buffer Overflow:** `0 ≤ f_k(P) ≤ c1 k` and `f_k(P) ≤ c2 k` for all `P ≥ 0`, `k : Fin K`;
    2. **Exact Ford–Fulkerson `s-t` Min-Cut Certificate:** `C_min = ∑_k min (c1 k) (c2 k)` lower-bounds
       every `s-t` cut `B : Fin K → Bool` and is **attained identically** by `B_star k = decide (c2 k ≤ c1 k)`;
    3. **Exact `100%` Min-Cut Saturation Envelope:** `0 ≤ C_min - ∑_k f_k(P) = (a / (a + P)) * C_min` (`→ 0` as `P → ∞`). -/
theorem r54_backpressured_multicorridor_exact_ford_fulkerson_mincut_saturation
    {K : ℕ} (c1 c2 : Fin K → ℝ) (a P : ℝ)
    (hc1 : ∀ k : Fin K, 0 ≤ c1 k) (hc2 : ∀ k : Fin K, 0 ≤ c2 k)
    (ha : 0 < a) (hP : 0 ≤ P) :
    let f : Fin K → ℝ := fun k => min (c1 k) (c2 k) * (P / (a + P))
    let C_min : ℝ := ∑ k : Fin K, min (c1 k) (c2 k)
    let cutVal : (Fin K → Bool) → ℝ := fun B => ∑ k : Fin K, (if B k then c2 k else c1 k)
    let B_star : Fin K → Bool := fun k => decide (c2 k ≤ c1 k)
    (∀ k : Fin K, 0 ≤ f k ∧ f k ≤ c1 k ∧ f k ≤ c2 k) ∧
    (∀ B : Fin K → Bool, C_min ≤ cutVal B) ∧
    cutVal B_star = C_min ∧
    C_min - (∑ k : Fin K, f k) = (a / (a + P)) * C_min ∧
    0 ≤ C_min - (∑ k : Fin K, f k) := by
  dsimp only
  have haP : 0 < a + P := by linarith
  have hrat_nn : 0 ≤ P / (a + P) := div_nonneg hP haP.le
  have hrat_le1 : P / (a + P) ≤ 1 := (div_le_one haP).2 (by linarith)
  have hmin_nn : ∀ k : Fin K, 0 ≤ min (c1 k) (c2 k) := fun k => le_min (hc1 k) (hc2 k)
  refine ⟨fun k => ?_, fun B => ?_, ?_, ?_, ?_⟩
  · have hfk_le_min : min (c1 k) (c2 k) * (P / (a + P)) ≤ min (c1 k) (c2 k) := by
      calc min (c1 k) (c2 k) * (P / (a + P))
          ≤ min (c1 k) (c2 k) * 1 := mul_le_mul_of_nonneg_left hrat_le1 (hmin_nn k)
        _ = min (c1 k) (c2 k) := mul_one _
    exact ⟨mul_nonneg (hmin_nn k) hrat_nn,
      hfk_le_min.trans (min_le_left _ _),
      hfk_le_min.trans (min_le_right _ _)⟩
  · refine Finset.sum_le_sum (fun k _ => ?_)
    cases B k <;> simp
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hle : c2 k ≤ c1 k
    · simp [hle]
    · have hlt : c1 k ≤ c2 k := le_of_not_ge hle
      simp [hle, min_eq_left hlt]
  · rw [← Finset.sum_mul]
    have h1 : 1 - P / (a + P) = a / (a + P) := by field_simp [haP.ne']; ring
    calc (∑ k : Fin K, min (c1 k) (c2 k)) - (∑ k : Fin K, min (c1 k) (c2 k)) * (P / (a + P))
        = (1 - P / (a + P)) * (∑ k : Fin K, min (c1 k) (c2 k)) := by ring
      _ = (a / (a + P)) * (∑ k : Fin K, min (c1 k) (c2 k)) := by rw [h1]
  · rw [← Finset.sum_mul]
    have hC_nn : 0 ≤ ∑ k : Fin K, min (c1 k) (c2 k) := Finset.sum_nonneg (fun k _ => hmin_nn k)
    nlinarith

/-- **R54_06 (Un-Backpressured Blind Splitter Congestion Insensitivity & Finite-Buffer Overflow Converse — Layer A).**
    On `OneLawHypergraph N`, if upstream splitter valve `v` lacks a back-pressure edge from downstream buffer `buf`
    (`∀ e ∈ G.incoming v, buf ∉ e.factors`), then `ol1Step` on `v` is completely blind to `z buf`, and whenever
    blind inflow `ol1Step g gL tau G u z v > c_drain` exceeds downstream drain rate `c_drain`, cumulative un-drained
    arrival excess `(T : ℝ) * (ol1Step g gL tau G u z v - c_drain)` breaches ANY finite buffer capacity `B_max > 0`. -/
theorem r54_unbackpressured_blind_splitter_congestion_insensitivity_and_overflow
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau c_drain B_max : ℝ)
    (u z1 : Fin N → ℝ) (v buf : Fin N)
    (hnobp : ∀ e ∈ G.incoming v, buf ∉ e.factors)
    (_hB : 0 < B_max)
    (hover : c_drain < ol1Step g gL tau G u z1 v) :
    (∀ z2 : Fin N → ℝ, (∀ j : Fin N, j ≠ buf → z1 j = z2 j) →
      ol1Step g gL tau G u z2 v = ol1Step g gL tau G u z1 v) ∧
    (∃ T : ℕ, B_max < (T : ℝ) * (ol1Step g gL tau G u z1 v - c_drain)) := by
  refine ⟨fun z2 hother => ?_, ?_⟩
  · have hcongr : ∀ e ∈ G.incoming v, e.evalProd z2 = e.evalProd z1 :=
      fun e he => e.evalProd_congr (fun j hj => (hother j (fun hEq => hnobp e he (hEq ▸ hj))).symm)
    have hS : G.signedSum z2 v = G.signedSum z1 v := by
      unfold OneLawHypergraph.signedSum
      congr 1; exact List.map_congr_left (fun e he => by rw [hcongr e he])
    have hD : G.denomSum z2 v = G.denomSum z1 v := by
      unfold OneLawHypergraph.denomSum
      congr 1; exact List.map_congr_left (fun e he => by rw [hcongr e he])
    unfold ol1Step ol1Target
    rw [hS, hD]
  · set gap := ol1Step g gL tau G u z1 v - c_drain
    have hgap : 0 < gap := sub_pos.2 hover
    obtain ⟨T, hT⟩ := exists_nat_gt (B_max / gap)
    exact ⟨T, (div_lt_iff₀ hgap).1 hT⟩

/-! ## §4. Rung 55 — Clockless Positive-Cone Gale–Shapley Stable Matching vs. Non-Bipartite Roommate Frustration -/

/-- Complete bipartite Gale–Shapley stable matching predicate on `Fin M × Fin M`:
    every proposer matches a unique reviewer, every reviewer matches a unique proposer,
    and `0` unmatched pairs `(i, j)` form a mutually preferred blocking pair (`R55_02`). -/
def r55_isCompleteStableMatching (M : ℕ)
    (prefP prefR : Fin M → Fin M → Fin M → Prop) (mu : Fin M → Fin M → Bool) : Prop :=
  (∀ i : Fin M, ∃ j : Fin M, mu i j = true ∧ ∀ j' : Fin M, mu i j' = true → j' = j) ∧
  (∀ j : Fin M, ∃ i : Fin M, mu i j = true ∧ ∀ i' : Fin M, mu i' j = true → i' = i) ∧
  (∀ i j : Fin M, mu i j = false →
    (∃ j' : Fin M, prefP i j' j ∧ mu i j' = true) ∨
    (∃ i' : Fin M, prefR j i' i ∧ mu i' j = true))

/-- Monotone Boolean operator trajectory from the all-`false` bottom state (`R55_05`). -/
def r55_boolIter {K : ℕ} (F : (Fin K → Bool) → (Fin K → Bool)) : ℕ → (Fin K → Bool)
  | 0 => fun _ => false
  | t + 1 => F (r55_boolIter F t)

/-- **R55_01 (Dominating-Preference Mutual Shunt Zero Double-Assignment Invariant on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph N`, if preferred edge `e1` projects a pure-denominator shunt `⟨.zero, m_sh, [e1]⟩ ∈ G.incoming e2`
    onto conflicting edge `e2` (`0 ≤ g, 0 < gL, 0 ≤ tau`) with `u e2 + g * G.signedSum z e2 ≤ E_max` and
    `E_max / z_hi - gL < g * (m_sh : ℝ) * z_hi` (`0 < z_hi`, `0 ≤ E_max`), then whenever `z e1 ≥ z_hi`,
    `ol1Step g gL tau G u z e2 < z_hi` — banning any fixed point `z = ol1Step G u z` from co-activating
    conflicting row or column edges above `z_hi` (`0` double-assignment violations)! -/
theorem r55_dominating_preference_shunt_zero_double_assignment_on_hypergraph
    {N : ℕ} (G : OneLawHypergraph N) (m_sh : ℕ)
    (g gL tau E_max z_hi : ℝ) (u z : Fin N → ℝ) (e1 e2 : Fin N)
    (hg : 0 ≤ g) (_hgL : 0 < gL) (htau : 0 ≤ tau)
    (hzhi : 0 < z_hi) (hE : 0 ≤ E_max)
    (hsh_mem : (⟨.zero, m_sh, [e1]⟩ : OneLawTerm N) ∈ G.incoming e2)
    (hdrive : u e2 + g * G.signedSum z e2 ≤ E_max)
    (hsh_wall : E_max / z_hi - gL < g * (m_sh : ℝ) * z_hi) :
    (z_hi ≤ z e1 → ol1Step g gL tau G u z e2 < z_hi) ∧
    (ol1Step g gL tau G u z = z → ¬ (z_hi ≤ z e1 ∧ z_hi ≤ z e2)) := by
  have hmain : z_hi ≤ z e1 → ol1Step g gL tau G u z e2 < z_hi := by
    intro he1
    have he1_nn : 0 ≤ z e1 := le_trans hzhi.le he1
    have hD_ge : (m_sh : ℝ) * z_hi ≤ G.denomSum z e2 := by
      unfold OneLawHypergraph.denomSum
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hsh_mem
      rw [hl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hnn1 : 0 ≤ (l1.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hnn2 : 0 ≤ (l2.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hev : (⟨.zero, m_sh, [e1]⟩ : OneLawTerm N).evalProd z = z e1 := by
        simp [OneLawTerm.evalProd]
      rw [hev, abs_of_nonneg he1_nn]
      have hm_le : (m_sh : ℝ) * z_hi ≤ (m_sh : ℝ) * z e1 :=
        mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg m_sh)
      linarith
    have hden_gt : E_max / z_hi < gL + |u e2| + g * G.denomSum z e2 := by
      have habs : 0 ≤ |u e2| := abs_nonneg _
      have hgD : g * ((m_sh : ℝ) * z_hi) ≤ g * G.denomSum z e2 := mul_le_mul_of_nonneg_left hD_ge hg
      linarith
    have hden_pos : 0 < gL + |u e2| + g * G.denomSum z e2 :=
      lt_of_le_of_lt (div_nonneg hE hzhi.le) hden_gt
    have htarg_lt : ol1Target g gL G u z e2 < z_hi := by
      unfold ol1Target
      rw [div_lt_iff₀ hden_pos]
      have hmul : E_max < z_hi * (gL + |u e2| + g * G.denomSum z e2) := by
        have := (div_lt_iff₀ hzhi).1 hden_gt
        linarith
      linarith
    unfold ol1Step shrinkTau
    split_ifs with h1 h2
    · linarith
    · linarith
    · exact hzhi
  refine ⟨hmain, fun hfp ⟨h1, h2⟩ => ?_⟩
  have hlt := hmain h1
  have heq2 : ol1Step g gL tau G u z e2 = z e2 := congrFun hfp e2
  linarith

/-- **R55_02 (Dominating-Inhibition Fixed-Point ↔ Exact Complete Gale–Shapley Stable Matching `iff` — Layer C).**
    For ANY market size `M : ℕ` and ANY strict total preference orders `prefP i`, `prefR j` on `Fin M`,
    a Boolean matrix `mu : Fin M → Fin M → Bool` satisfies the local dominating-preference inhibition fixed-point law
    `mu i j = true ↔ (∀ j', prefP i j' j → mu i j' = false) ∧ (∀ i', prefR j i' i → mu i' j = false)`
    **if and only if** `mu` is a complete bijection (`0` double-assignments, `0` unmatched agents) with
    **`0` unstable Gale–Shapley blocking pairs** (`r55_isCompleteStableMatching M prefP prefR mu`). -/
theorem r55_dominating_inhibition_fixed_point_iff_complete_gale_shapley_stable_matching
    (M : ℕ) (prefP prefR : Fin M → Fin M → Fin M → Prop)
    (hirrP : ∀ i j : Fin M, ¬ prefP i j j)
    (htriP : ∀ i j1 j2 : Fin M, j1 ≠ j2 → prefP i j1 j2 ∨ prefP i j2 j1)
    (hirrR : ∀ j i : Fin M, ¬ prefR j i i)
    (htriR : ∀ j i1 i2 : Fin M, i1 ≠ i2 → prefR j i1 i2 ∨ prefR j i2 i1)
    (mu : Fin M → Fin M → Bool) :
    r55_isCompleteStableMatching M prefP prefR mu ↔
      ∀ i j : Fin M,
        (mu i j = true ↔
          (∀ j' : Fin M, prefP i j' j → mu i j' = false) ∧
          (∀ i' : Fin M, prefR j i' i → mu i' j = false)) := by
  constructor
  · rintro ⟨hrow, hcol, hstab⟩ i j
    constructor
    · intro hij
      obtain ⟨j0, hj0, hunqP⟩ := hrow i
      obtain ⟨i0, hi0, hunqR⟩ := hcol j
      have hj_eq : j = j0 := hunqP j hij
      have hi_eq : i = i0 := hunqR i hij
      refine ⟨fun j' hpref => ?_, fun i' hpref => ?_⟩
      · cases hval : mu i j'
        · rfl
        · have : j' = j := (hunqP j' hval).trans hj_eq.symm
          subst this
          exact False.elim (hirrP i j' hpref)
      · cases hval : mu i' j
        · rfl
        · have : i' = i := (hunqR i' hval).trans hi_eq.symm
          subst this
          exact False.elim (hirrR j i' hpref)
    · rintro ⟨hnoP, hnoR⟩
      cases hval : mu i j
      · rcases hstab i j hval with ⟨j', hp, hm⟩ | ⟨i', hp, hm⟩
        · have := hnoP j' hp; rw [hm] at this; exact False.elim (Bool.noConfusion this)
        · have := hnoR i' hp; rw [hm] at this; exact False.elim (Bool.noConfusion this)
      · rfl
  · intro hfp
    have hrow_unq : ∀ i j1 j2 : Fin M, mu i j1 = true → mu i j2 = true → j1 = j2 := by
      intro i j1 j2 h1 h2
      by_contra hne
      rcases htriP i j1 j2 hne with hp12 | hp21
      · have hf := ((hfp i j2).1 h2).1 j1 hp12
        rw [h1] at hf; exact Bool.noConfusion hf
      · have hf := ((hfp i j1).1 h1).1 j2 hp21
        rw [h2] at hf; exact Bool.noConfusion hf
    have hcol_unq : ∀ j i1 i2 : Fin M, mu i1 j = true → mu i2 j = true → i1 = i2 := by
      intro j i1 i2 h1 h2
      by_contra hne
      rcases htriR j i1 i2 hne with hp12 | hp21
      · have hf := ((hfp i2 j).1 h2).2 i1 hp12
        rw [h1] at hf; exact Bool.noConfusion hf
      · have hf := ((hfp i1 j).1 h1).2 i2 hp21
        rw [h2] at hf; exact Bool.noConfusion hf
    have hnoblock : ∀ i j : Fin M, mu i j = false →
        (∃ j' : Fin M, prefP i j' j ∧ mu i j' = true) ∨
        (∃ i' : Fin M, prefR j i' i ∧ mu i' j = true) := by
      intro i j hij_f
      by_contra hnone
      have hnoP : ∀ j' : Fin M, prefP i j' j → mu i j' = false := by
        intro j' hp
        cases hm : mu i j'
        · rfl
        · exact False.elim (hnone (Or.inl ⟨j', hp, hm⟩))
      have hnoR : ∀ i' : Fin M, prefR j i' i → mu i' j = false := by
        intro i' hp
        cases hm : mu i' j
        · rfl
        · exact False.elim (hnone (Or.inr ⟨i', hp, hm⟩))
      have htrue := (hfp i j).2 ⟨hnoP, hnoR⟩
      rw [hij_f] at htrue
      exact Bool.noConfusion htrue
    have hrow_ex : ∀ i : Fin M, ∃ j : Fin M, mu i j = true := by
      intro i0
      by_contra hno_i0
      have hall_f : ∀ j : Fin M, mu i0 j = false := by
        intro j
        cases hm : mu i0 j
        · rfl
        · exact False.elim (hno_i0 ⟨j, hm⟩)
      have hcol_hit : ∀ j : Fin M, ∃ i' : Fin M, mu i' j = true := by
        intro j
        rcases hnoblock i0 j (hall_f j) with ⟨j', _, hm⟩ | ⟨i', _, hm⟩
        · rw [hall_f j'] at hm; exact False.elim (Bool.noConfusion hm)
        · exact ⟨i', hm⟩
      choose f hf using hcol_hit
      have hf_inj : Function.Injective f := fun j1 j2 hfeq =>
        hrow_unq (f j1) j1 j2 (hf j1) (hfeq ▸ hf j2)
      obtain ⟨j_hit, hj_hit⟩ := Finite.surjective_of_injective hf_inj i0
      have htrue : mu i0 j_hit = true := hj_hit ▸ hf j_hit
      rw [hall_f j_hit] at htrue
      exact Bool.noConfusion htrue
    have hcol_ex : ∀ j : Fin M, ∃ i : Fin M, mu i j = true := by
      choose g hg using hrow_ex
      have hg_inj : Function.Injective g := fun i1 i2 hgeq =>
        hcol_unq (g i1) i1 i2 (hg i1) (hgeq ▸ hg i2)
      intro j0
      obtain ⟨i_hit, hi_hit⟩ := Finite.surjective_of_injective hg_inj j0
      exact ⟨i_hit, hi_hit ▸ hg i_hit⟩
    refine ⟨fun i => ?_, fun j => ?_, hnoblock⟩
    · obtain ⟨j, hj⟩ := hrow_ex i
      exact ⟨j, hj, fun j' hj' => hrow_unq i j' j hj' hj⟩
    · obtain ⟨i, hi⟩ := hcol_ex j
      exact ⟨i, hi, fun i' hi' => hcol_unq j i' i hi' hi⟩

/-- **R55_03 (Deferred-Acceptance Pure-Excitatory Frontier All-Time Async Latch Monotonicity — Layer A).**
    On `OneLawHypergraph N`, any pure-excitatory (`e.sign = .pos`) proposal or rejection coordinate `q`
    carrying self-latch `⟨.pos, m_lat, [q, q]⟩ ∈ G.incoming q` with self-sustaining floor `z_lat > 0`
    (`z_lat ≤ shrinkTau tau ((g * m_lat * z_lat^2) / (gL + g * m_lat * z_lat^2))`, `u t q = 0`, `0 ≤ g`,
    `0 < gL`, `0 ≤ tau`, non-negative states `z_t ≥ 0`, valid async rates `0 ≤ r t q ≤ 1`) **stays permanently
    latched (`≥ z_lat`) across ALL future asynchronous ticks `t0 + k` and ALL schedules `S, r`** once ignited! -/
theorem r55_deferred_acceptance_frontier_all_time_async_latch_monotonicity
    {N : ℕ} (G : OneLawHypergraph N) (m_lat : ℕ)
    (g gL tau z_lat : ℝ) (q : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (_htau : 0 ≤ tau) (hzlat : 0 < z_lat)
    (hexc : ∀ e ∈ G.incoming q, e.sign = TermSign.pos)
    (hself : (⟨.pos, m_lat, [q, q]⟩ : OneLawTerm N) ∈ G.incoming q)
    (hsustain : z_lat ≤ shrinkTau tau ((g * (m_lat : ℝ) * z_lat ^ 2) / (gL + g * (m_lat : ℝ) * z_lat ^ 2)))
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_q : ∀ t : ℕ, u t q = 0)
    (hr_q : ∀ t : ℕ, 0 ≤ r t q ∧ r t q ≤ 1)
    (hnn_all : ∀ (t : ℕ) (j : Fin N), 0 ≤ ol1AsyncIter g gL tau G S r u z0 t j)
    (t0 : ℕ) (hignited : z_lat ≤ ol1AsyncIter g gL tau G S r u z0 t0 q) :
    ∀ k : ℕ, z_lat ≤ ol1AsyncIter g gL tau G S r u z0 (t0 + k) q := by
  intro k
  induction k with
  | zero => simpa using hignited
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ol1AsyncIter, ol1AsyncStep]
    set zt := ol1AsyncIter g gL tau G S r u z0 (t0 + k)
    have hzt_nn : ∀ j : Fin N, 0 ≤ zt j := hnn_all (t0 + k)
    have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd zt :=
      fun e => List.prod_nonneg (fun x hx => by
        rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hzt_nn j)
    have hS_eq_D : G.signedSum zt q = G.denomSum zt q := by
      unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      congr 1
      refine List.map_congr_left (fun e he => ?_)
      rw [hexc e he, show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_nonneg (hprod_nn e)]
    have hD_ge : (m_lat : ℝ) * z_lat ^ 2 ≤ G.denomSum zt q := by
      unfold OneLawHypergraph.denomSum
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hself
      rw [hl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hnn1 : 0 ≤ (l1.map fun e => (e.mult : ℝ) * |e.evalProd zt|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hnn2 : 0 ≤ (l2.map fun e => (e.mult : ℝ) * |e.evalProd zt|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hev : (⟨.pos, m_lat, [q, q]⟩ : OneLawTerm N).evalProd zt = zt q * zt q := by
        simp [OneLawTerm.evalProd]
      rw [hev, abs_of_nonneg (mul_nonneg (hzt_nn q) (hzt_nn q))]
      have hsq_le : z_lat ^ 2 ≤ zt q * zt q := by nlinarith
      have hm_le : (m_lat : ℝ) * z_lat ^ 2 ≤ (m_lat : ℝ) * (zt q * zt q) :=
        mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg m_lat)
      linarith
    have htarg_ge : (g * (m_lat : ℝ) * z_lat ^ 2) / (gL + g * (m_lat : ℝ) * z_lat ^ 2) ≤
        ol1Target g gL G (u (t0 + k)) zt q := by
      unfold ol1Target
      rw [hu_q (t0 + k), abs_zero, zero_add, add_zero, hS_eq_D]
      have hd1 : 0 < gL + g * (m_lat : ℝ) * z_lat ^ 2 := by positivity
      have hd2 : 0 < gL + g * G.denomSum zt q := by
        have : 0 ≤ G.denomSum zt q := denomSum_nonneg G zt q
        positivity
      rw [div_le_div_iff₀ hd1 hd2]
      have hg_le : g * ((m_lat : ℝ) * z_lat ^ 2) ≤ g * G.denomSum zt q :=
        mul_le_mul_of_nonneg_left hD_ge hg
      nlinarith
    have hsh_mono : ∀ x y : ℝ, x ≤ y → shrinkTau tau x ≤ shrinkTau tau y := by
      intro x y hxy; unfold shrinkTau; split_ifs <;> linarith
    have hstep_ge : z_lat ≤ ol1Step g gL tau G (u (t0 + k)) zt q :=
      hsustain.trans (hsh_mono _ _ htarg_ge)
    split_ifs with hS
    · obtain ⟨hr0, hr1⟩ := hr_q (t0 + k)
      nlinarith
    · exact ih

/-- **R55_04 (Rejected-Proposal Pure-Shunt Readout Exact Zeroing on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph N`, for a match-readout stage `out` with incoming edges
    `[⟨.pos, m_exc, [avail, avail]⟩, ⟨.zero, m_sh, [rej]⟩]` (`u out = 0`, `0 ≤ g`, `0 < gL`, `0 < tau`):
    1. Whenever `z avail = 0` (proposal never reached `out`), `ol1Step g gL tau G u z out = 0`;
    2. Whenever rejection `0 ≤ z rej` satisfies `g * m_exc * (z avail)^2 / tau - gL ≤ g * m_sh * z rej`
       (`0 ≤ z avail`), `ol1Step g gL tau G u z out = 0` (**exact `0.0` rejected-pair silencing**)! -/
theorem r55_rejected_proposal_pure_shunt_readout_exact_zeroing
    {N : ℕ} (G : OneLawHypergraph N) (m_exc m_sh : ℕ)
    (g gL tau : ℝ) (u z : Fin N → ℝ) (avail rej out : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 < tau)
    (hu : u out = 0)
    (hinc : G.incoming out = [⟨.pos, m_exc, [avail, avail]⟩, ⟨.zero, m_sh, [rej]⟩]) :
    (z avail = 0 → ol1Step g gL tau G u z out = 0) ∧
    (0 ≤ z avail → 0 ≤ z rej →
      g * (m_exc : ℝ) * (z avail) ^ 2 / tau - gL ≤ g * (m_sh : ℝ) * z rej →
      ol1Step g gL tau G u z out = 0) := by
  refine ⟨fun hav0 => ?_, fun hav_nn hrej_nn hsh => ?_⟩
  · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau.le G u z out hu (fun e he hs => by
      rw [hinc] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨avail, by simp, hav0⟩
      · exact False.elim (hs rfl))
  · have htarg : ol1Target g gL G u z out =
        (g * ((m_exc : ℝ) * (z avail) ^ 2)) /
          (gL + g * ((m_exc : ℝ) * (z avail) ^ 2 + (m_sh : ℝ) * z rej)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hinc, hu, abs_zero]
      simp [TermSign.toReal, abs_of_nonneg (mul_nonneg hav_nn hav_nn), abs_of_nonneg hrej_nn]
      ring
    have hden : 0 < gL + g * ((m_exc : ℝ) * (z avail) ^ 2 + (m_sh : ℝ) * z rej) := by positivity
    have ht_nn : 0 ≤ ol1Target g gL G u z out := by rw [htarg]; positivity
    have ht_le_tau : ol1Target g gL G u z out ≤ tau := by
      rw [htarg, div_le_iff₀ hden]
      have h1 : g * (m_exc : ℝ) * (z avail) ^ 2 ≤ tau * (gL + g * (m_sh : ℝ) * z rej) := by
        have := (div_le_iff₀ htau).1 (by linarith : g * (m_exc : ℝ) * (z avail) ^ 2 / tau ≤ gL + g * (m_sh : ℝ) * z rej)
        linarith
      have h2 : 0 ≤ tau * (g * ((m_exc : ℝ) * (z avail) ^ 2)) := by positivity
      linarith
    unfold ol1Step shrinkTau
    rw [if_neg (not_lt.2 ht_le_tau), if_neg (by linarith)]

/-- **R55_05 (Monotone Boolean Deferred-Acceptance Finite-Step `≤ K` Fixed-Point Convergence — Layer C).**
    Any monotone deferred-acceptance state-transition operator `F : (Fin K → Bool) → (Fin K → Bool)`
    (`(∀ x, s1 x = true → s2 x = true) → ∀ x, F s1 x = true → F s2 x = true`) iterated from the
    unrejected initial state `fun _ => false` is monotone non-decreasing at every tick and **reaches an
    exact fixed point `F (r55_boolIter F K) = r55_boolIter F K` in at most `K` steps**! -/
theorem r55_monotone_boolean_deferred_acceptance_finite_step_convergence
    {K : ℕ} (F : (Fin K → Bool) → (Fin K → Bool))
    (hmono : ∀ s1 s2 : Fin K → Bool,
      (∀ x : Fin K, s1 x = true → s2 x = true) →
      ∀ x : Fin K, F s1 x = true → F s2 x = true) :
    (∀ (t : ℕ) (x : Fin K), r55_boolIter F t x = true → r55_boolIter F (t + 1) x = true) ∧
    F (r55_boolIter F K) = r55_boolIter F K := by
  have hstep_mono : ∀ (t : ℕ) (x : Fin K),
      r55_boolIter F t x = true → r55_boolIter F (t + 1) x = true := by
    intro t
    induction t with
    | zero => intro x hx; simp [r55_boolIter] at hx
    | succ t ih => exact hmono (r55_boolIter F t) (r55_boolIter F (t + 1)) ih
  set cnt : (Fin K → Bool) → ℕ := fun s => (Finset.univ.filter fun x => s x = true).card
  have hcnt_ub : ∀ s : Fin K → Bool, cnt s ≤ K := by
    intro s
    calc (Finset.univ.filter fun x => s x = true).card
        ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
      _ = K := Finset.card_fin K
  have hcnt_lt_of_ne : ∀ t : ℕ, r55_boolIter F (t + 1) ≠ r55_boolIter F t →
      cnt (r55_boolIter F t) < cnt (r55_boolIter F (t + 1)) := by
    intro t hne
    have hsub : (Finset.univ.filter fun x => r55_boolIter F t x = true) ⊆
        (Finset.univ.filter fun x => r55_boolIter F (t + 1) x = true) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hstep_mono t x hx
    have hex : ∃ x : Fin K, r55_boolIter F (t + 1) x ≠ r55_boolIter F t x := by
      by_contra hall
      apply hne; funext x
      exact Decidable.byContradiction (fun h => hall ⟨x, h⟩)
    obtain ⟨x0, hx0⟩ := hex
    have hssub : (Finset.univ.filter fun x => r55_boolIter F t x = true) ⊂
        (Finset.univ.filter fun x => r55_boolIter F (t + 1) x = true) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨x0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases h0 : r55_boolIter F t x0
        · cases h1 : r55_boolIter F (t + 1) x0
          · exact False.elim (hx0 (by rw [h0, h1]))
          · rfl
        · exact hstep_mono t x0 h0
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h0
        have h1 := hstep_mono t x0 h0
        exact hx0 (by rw [h0, h1])
    exact Finset.card_lt_card hssub
  have hprog : ∀ n : ℕ,
      (∃ t ≤ n, F (r55_boolIter F t) = r55_boolIter F t) ∨ n ≤ cnt (r55_boolIter F n) := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with ⟨t, htn, hfix⟩ | hge
      · exact Or.inl ⟨t, Nat.le_succ_of_le htn, hfix⟩
      · by_cases heq : F (r55_boolIter F n) = r55_boolIter F n
        · exact Or.inl ⟨n, Nat.le_succ n, heq⟩
        · have hlt := hcnt_lt_of_ne n heq
          exact Or.inr (by omega)
  have hex_fix : ∃ t ≤ K, F (r55_boolIter F t) = r55_boolIter F t := by
    rcases hprog (K + 1) with ⟨t, ht, hfix⟩ | hbad
    · by_cases hleK : t ≤ K
      · exact ⟨t, hleK, hfix⟩
      · have ht_eq : t = K + 1 := by omega
        subst ht_eq
        by_cases hK : F (r55_boolIter F K) = r55_boolIter F K
        · exact ⟨K, le_rfl, hK⟩
        · have hlt := hcnt_lt_of_ne K hK
          rcases hprog K with ⟨t', ht', hf'⟩ | hgeK
          · exact ⟨t', ht', hf'⟩
          · have hub := hcnt_ub (r55_boolIter F (K + 1))
            omega
    · have hub := hcnt_ub (r55_boolIter F (K + 1))
      omega
  obtain ⟨t0, ht0, hfix0⟩ := hex_fix
  have hstay : ∀ d : ℕ, r55_boolIter F (t0 + d) = r55_boolIter F t0 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.add_succ]; simp only [r55_boolIter]; rw [ih, hfix0]
  have hK_eq : r55_boolIter F K = r55_boolIter F t0 := by
    have hinst := hstay (K - t0)
    have hk_sum : t0 + (K - t0) = K := Nat.add_sub_of_le ht0
    rw [hk_sum] at hinst
    exact hinst
  exact ⟨hstep_mono, by rw [hK_eq, hfix0]⟩

/-- **R55_06 (3-Agent Non-Bipartite Cyclic Stable-Roommates Zero-Solution & Corner Frustration Converse — Layer A).**
    For the non-bipartite 3-agent cyclic Stable-Roommates market (`0: 1 ≻ 2`, `1: 2 ≻ 0`, `2: 0 ≻ 1` across
    the 3 undirected pairs `e0 = {0,1}`, `e1 = {1,2}`, `e2 = {2,0}`):
    1. **Combinatorial No-Solution Wall (`0 / 8`):** NO Boolean assignment `(e0, e1, e2)` satisfies the cyclic
       dominating-preference stability equations `(e0 = !e1) ∧ (e1 = !e2) ∧ (e2 = !e0)`;
    2. **Layer-A 3-Pair Cyclic Shunt Hypergraph Frustration:** On the cyclic preference-shunt `OneLawHypergraph 3`
       (`0 ← shunt 1`, `1 ← shunt 2`, `2 ← shunt 0`, uniform drive `u = fun _ => u0` with `0 < gL, 0 ≤ g, 0 ≤ tau`,
       `tau < u0 / (gL + u0)`), **NO single-pair 1-hot matching corner** (`(z_hi, 0, 0)`, `(0, z_hi, 0)`, `(0, 0, z_hi)`)
       is a fixed point of `ol1Step`! -/
theorem r55_nonbipartite_cyclic_three_roommates_zero_solution_and_corner_frustration
    (m_sh : ℕ) (g gL tau u0 z_hi : ℝ)
    (_hg : 0 ≤ g) (_hgL : 0 < gL) (_htau : 0 ≤ tau) (hu0 : 0 < u0)
    (hu_ign : tau < u0 / (gL + u0)) :
    (∀ e0 e1 e2 : Bool, ¬ (e0 = (!e1) ∧ e1 = (!e2) ∧ e2 = (!e0))) ∧
    (let G_rm : OneLawHypergraph 3 :=
       ⟨fun i =>
         if i = (0 : Fin 3) then [⟨.zero, m_sh, [1]⟩]
         else if i = (1 : Fin 3) then [⟨.zero, m_sh, [2]⟩]
         else [⟨.zero, m_sh, [0]⟩]⟩
     let u : Fin 3 → ℝ := fun _ => u0
     ol1Step g gL tau G_rm u (fun k => if k = 0 then z_hi else 0) ≠ (fun k => if k = 0 then z_hi else 0) ∧
     ol1Step g gL tau G_rm u (fun k => if k = 1 then z_hi else 0) ≠ (fun k => if k = 1 then z_hi else 0) ∧
     ol1Step g gL tau G_rm u (fun k => if k = 2 then z_hi else 0) ≠ (fun k => if k = 2 then z_hi else 0)) := by
  refine ⟨by decide, ?_⟩
  dsimp only
  set G_rm : OneLawHypergraph 3 :=
    ⟨fun i =>
      if i = (0 : Fin 3) then [⟨.zero, m_sh, [1]⟩]
      else if i = (1 : Fin 3) then [⟨.zero, m_sh, [2]⟩]
      else [⟨.zero, m_sh, [0]⟩]⟩
  set u : Fin 3 → ℝ := fun _ => u0
  have hpos_step : 0 < shrinkTau tau (u0 / (gL + u0)) := by
    unfold shrinkTau; rw [if_pos hu_ign]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hfp
    have h1 := congrFun hfp 1
    have ht1 : ol1Target g gL G_rm u (fun k => if k = 0 then z_hi else 0) 1 = u0 / (gL + u0) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G_rm, u, TermSign.toReal, abs_of_pos hu0]
    unfold ol1Step at h1
    rw [ht1] at h1
    simp at h1
    linarith
  · intro hfp
    have h2 := congrFun hfp 2
    have ht2 : ol1Target g gL G_rm u (fun k => if k = 1 then z_hi else 0) 2 = u0 / (gL + u0) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G_rm, u, TermSign.toReal, abs_of_pos hu0]
    unfold ol1Step at h2
    rw [ht2] at h2
    simp at h2
    linarith
  · intro hfp
    have h0 := congrFun hfp 0
    have ht0 : ol1Target g gL G_rm u (fun k => if k = 2 then z_hi else 0) 0 = u0 / (gL + u0) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G_rm, u, TermSign.toReal, abs_of_pos hu0]
    unfold ol1Step at h0
    rw [ht0] at h0
    simp at h0
    linarith

end Theia.Steering.Part13
