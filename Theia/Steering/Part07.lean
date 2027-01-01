import Mathlib
import Theia.Steering.Part06
import Arche.Core.Async

/-!
# One-Law Steering Foundations — Part 7 (`Rungs 29–31`: Weakly-Fair Async Liveness & `k`-of-`n` Lower Bounds, Cortical `V1 ↔ PFC` Reality Firewall, and Self-Timed Clockless Shift-and-Add Multiplier)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing Parts 1–6 (`169` theorems across Rungs 0–28, leaving `Part1..Part6` line numbers
permanently frozen) into:
- **Rung 29:** Weakly-fair asynchronous Lyapunov liveness meta-theorem & positive-cone exact
  `k`-of-`n` / Majority depth lower bounds (`k ≤ r^D`)
  (`r29_weakly_fair_async_lyapunov_liveness_metatheorem` (`Layer A`),
  `r29_unfair_scheduler_starvation_blocks_liveness_while_safe` (`Layer A`),
  `r29_positive_cone_2of3_majority_exact_zero_minority_and_margin` (`Layer B`),
  `r29_positive_cone_k_of_n_exact_support_depth_lower_bound` (`Layer A`),
  `r29_order2_tree_exact_log2_depth_k_of_k_coincidence`,
  `r29_order1_linear_threshold_saturation_margin_ceiling`).
- **Rung 30:** Cortical hierarchy (`V1 ↔ PFC`) apical-basal reality firewall & top-down attention
  gain modulation (`175 / 47` and `> 5×`)
  (`r30_apical_basal_reality_firewall_all_time_arbitrary_pfc_drive` (`Layer A`),
  `r30_apical_basal_quantitative_gain_amplification_and_ceiling`,
  `r30_bidirectional_v1_pfc_post_stimulus_two_step_self_clearing` (`Layer A`),
  `r30_order1_linear_topdown_dark_hallucination_converse_wall` (`Layer B`),
  `r30_dual_communication_subspace_tiebreak_and_zero_crosstalk`,
  `r30_async_arbitrary_skew_apical_basal_reality_firewall` (`Layer A`)).
- **Rung 31:** Autonomous self-timed clockless positive-cone iterative shift-and-add multiplier /
  MAC (`N = 114, |E| = 566, u ≡ 0`, closing the control–datapath feedback loop)
  (`r31_dual_rail_partial_product_mux_zero_spacer_and_exact_truth`,
  `r31_master_slave_two_phase_nonoverlap_eliminates_feedback_race` (`Layer A`),
  `r31_multibit_dual_rail_completion_barrier_iff_all_bits_resolved`,
  `r31_schmitt_zero_spacer_detector_fires_iff_rails_drained`,
  `r31_self_terminating_halt_latch_freezes_final_mac_accumulator` (`Layer A`),
  `r31_iterative_shift_and_add_exact_integer_product_invariant`).

All `18` theorems (`187` cumulative across Parts 1–7, `26` Layer-A `OneLawHypergraph` theorems)
rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Steering.Part07
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part06

/-!
## §1. Rung 29 — Weakly-Fair Asynchronous Liveness Meta-Theorem & Positive-Cone Exact `k`-of-`n` / Majority Lower Bounds
-/

/-- **R29_01 (Weakly-Fair Asynchronous Lyapunov Potential Liveness Meta-Theorem — Layer A).**
    On `OneLawHypergraph N`, given an async-invariant predicate `Inv`, target `Goal`, non-negative
    Lyapunov potential `V` that never increases on any async step, and uniform progress quantum `δ > 0`
    such that every non-goal state `z` admits a bottleneck coordinate `i` and waiting predicate `Wait`
    preserved while `S t i = false` and dropping `V` by `≥ δ` when `S t i = true`, EVERY weakly-fair
    adversarial scheduler `WeaklyFair S` reaches `Goal` in finite steps. -/
theorem r29_weakly_fair_async_lyapunov_liveness_metatheorem
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau delta : ℝ)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (Inv Goal : (Fin N → ℝ) → Prop) (V : (Fin N → ℝ) → ℝ)
    (hWF : WeaklyFair S) (hdelta : 0 < delta)
    (hInv0 : Inv z0)
    (hInvStep : ∀ t z, Inv z → Inv (ol1AsyncStep g gL tau G (S t) (r t) (u t) z))
    (hV_nn : ∀ z, Inv z → 0 ≤ V z)
    (hV_mono : ∀ t z, Inv z → V (ol1AsyncStep g gL tau G (S t) (r t) (u t) z) ≤ V z)
    (hProgress : ∀ t0 : ℕ,
      let z := ol1AsyncIter g gL tau G S r u z0 t0
      Inv z → ¬ Goal z →
      ∃ (i : Fin N) (Wait : (Fin N → ℝ) → Prop),
        Wait z ∧
        (∀ t w, t0 ≤ t → Inv w → ¬ Goal w → Wait w → S t i = false →
          Wait (ol1AsyncStep g gL tau G (S t) (r t) (u t) w)) ∧
        (∀ t w, t0 ≤ t → Inv w → ¬ Goal w → Wait w → S t i = true →
          V (ol1AsyncStep g gL tau G (S t) (r t) (u t) w) ≤ V w - delta)) :
    ∃ T : ℕ, Goal (ol1AsyncIter g gL tau G S r u z0 T) := by
  classical
  by_contra hNoGoal
  push Not at hNoGoal
  set z : ℕ → Fin N → ℝ := ol1AsyncIter g gL tau G S r u z0
  have hInvAll : ∀ t : ℕ, Inv (z t) := by
    intro t; induction t with
    | zero => exact hInv0
    | succ t ih => exact hInvStep t (z t) ih
  have hV_antitone : ∀ {a b : ℕ}, a ≤ b → V (z b) ≤ V (z a) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hV_mono m (z m) (hInvAll m)).trans ih
  have hEpoch : ∀ t0 : ℕ, ∃ t1 : ℕ, t0 < t1 ∧ V (z t1) ≤ V (z t0) - delta := by
    intro t0
    obtain ⟨i, Wait, hW0, hWkeep, hWdrop⟩ := hProgress t0 (hInvAll t0) (hNoGoal t0)
    have hex : ∃ d : ℕ, S (t0 + d) i = true := by
      obtain ⟨t, ht, hSt⟩ := hWF t0 i
      exact ⟨t - t0, by rwa [Nat.add_sub_of_le ht]⟩
    set d := Nat.find hex
    have hd_true : S (t0 + d) i = true := Nat.find_spec hex
    have hWait_d : ∀ k : ℕ, k ≤ d → Wait (z (t0 + k)) := by
      intro k hk
      induction k with
      | zero => simpa using hW0
      | succ k ih =>
        have hk_lt : k < d := Nat.lt_of_succ_le hk
        have hfalse : S (t0 + k) i = false :=
          Bool.eq_false_iff.2 (Nat.find_min hex hk_lt)
        rw [Nat.add_succ]
        exact hWkeep (t0 + k) (z (t0 + k)) (Nat.le_add_right _ _)
          (hInvAll _) (hNoGoal _) (ih hk_lt.le) hfalse
    refine ⟨t0 + d + 1, by omega, ?_⟩
    have hstep_drop := hWdrop (t0 + d) (z (t0 + d)) (Nat.le_add_right _ _)
      (hInvAll _) (hNoGoal _) (hWait_d d le_rfl) hd_true
    have hmono_d : V (z (t0 + d)) ≤ V (z t0) := hV_antitone (Nat.le_add_right t0 d)
    change V (ol1AsyncStep g gL tau G (S (t0 + d)) (r (t0 + d)) (u (t0 + d)) (z (t0 + d))) ≤ V (z t0) - delta
    linarith
  have hKSteps : ∀ K : ℕ, ∃ T : ℕ, V (z T) ≤ V (z 0) - (K : ℝ) * delta := by
    intro K
    induction K with
    | zero => exact ⟨0, by simp⟩
    | succ K ih =>
      obtain ⟨T, hVT⟩ := ih
      obtain ⟨T', _, hVT'⟩ := hEpoch T
      refine ⟨T', ?_⟩
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (V (z 0) / delta)
  obtain ⟨T, hVT⟩ := hKSteps K
  have hKmul : V (z 0) < (K : ℝ) * delta := (div_lt_iff₀ hdelta).1 hK
  have hVneg : V (z T) < 0 := by linarith
  linarith [hV_nn (z T) (hInvAll T)]

/-- **R29_02 (Unfair Scheduler Starvation Blocks Liveness While Preserving `[0, 1)^N` Safety — Layer A).**
    Conversely, on any pure positive-cone `OneLawHypergraph N`, an unfair scheduler that starves a
    single coordinate `i_star` (`∀ t, S t i_star = false`) keeps `z_t(i_star) = z0(i_star)` for ALL
    `t ∈ ℕ` (never crossing any `theta > z0(i_star)`), while strictly preserving `[0, 1)^N` safety. -/
theorem r29_unfair_scheduler_starvation_blocks_liveness_while_safe
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau theta : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hr0 : ∀ t i, 0 < r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i) (hz0 : ∀ i, 0 ≤ z0 i) (hz1 : ∀ i, z0 i < 1)
    (i_star : Fin N) (hstarve : ∀ t : ℕ, S t i_star = false) (htheta : z0 i_star < theta) :
    ∀ t : ℕ,
      ol1AsyncIter g gL tau G S r u z0 t i_star = z0 i_star ∧
      ¬ (theta ≤ ol1AsyncIter g gL tau G S r u z0 t i_star) ∧
      (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
        ol1AsyncIter g gL tau G S r u z0 t i < 1) := by
  have hbox_freeze : ∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t i_star = z0 i_star ∧
      (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
        ol1AsyncIter g gL tau G S r u z0 t i < 1) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, fun i => ⟨hz0 i, hz1 i⟩⟩
    | succ t ih =>
      refine ⟨?_, ?_⟩
      · simp only [ol1AsyncIter, ol1AsyncStep, hstarve t, Bool.false_eq_true, ↓reduceIte, ih.1]
      · intro i
        have hstep :=
          Arche.Calculus.SteeringFoundations3.r15_arbitrary_async_subset_leaky_step_preserves_positive_cone
            N G g gL tau hg hgL htau hposG (fun j => S t j = true) (r t) (hr0 t) (hr1 t)
            (u t) (ol1AsyncIter g gL tau G S r u z0 t) (hu t)
            (fun j => (ih.2 j).1) (fun j => (ih.2 j).2) i
        simpa only [ol1AsyncIter, ol1AsyncStep] using hstep
  intro t
  rcases hbox_freeze t with ⟨hEq, hBox⟩
  exact ⟨hEq, by rw [hEq]; linarith, hBox⟩

/-- **R29_03 (Exact Positive-Cone `2`-of-`3` Majority Gate: Zero Minority Leak & Strict `> 1/2` Margin — Layer B).**
    Across all 8 Boolean input triples `(b1, b2, b3) ∈ Bool³` at high level `zhi > 0`, the single-node
    pure positive-cone Order-2 pairwise gate `S = m * (x1*x2 + x1*x3 + x2*x3)` evaluates under
    `shrinkTau tau (S / (a + S))` to **exact `0`** on all 4 minority rows (`0`-of-`3` and `1`-of-`3`)
    and strictly exceeds `1 / 2` on all 4 majority rows (`2`-of-`3` and `3`-of-`3`). -/
theorem r29_positive_cone_2of3_majority_exact_zero_minority_and_margin
    (a tau m zhi : ℝ) (b1 b2 b3 : Bool)
    (ha : 0 < a) (htau0 : 0 ≤ tau) (htau_half : tau < 1 / 2)
    (hm : 0 < m) (hzhi : 0 < zhi)
    (hmargin : (1 / 2 + tau) * a < (1 / 2 - tau) * (m * zhi ^ 2)) :
    let x1 := if b1 then zhi else (0 : ℝ)
    let x2 := if b2 then zhi else (0 : ℝ)
    let x3 := if b3 then zhi else (0 : ℝ)
    let S := m * (x1 * x2 + x1 * x3 + x2 * x3)
    let out := shrinkTau tau (S / (a + S))
    let maj := (b1 && b2) || (b1 && b3) || (b2 && b3)
    (maj = false → out = 0) ∧ (maj = true → 1 / 2 < out) := by
  have hy2 : 1 / 2 + tau < (m * zhi ^ 2) / (a + m * zhi ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hy3 : 1 / 2 + tau < (3 * m * zhi ^ 2) / (a + 3 * m * zhi ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hextra : 0 < (1 / 2 - tau) * (2 * m * zhi ^ 2) := by
      have : 0 < 1 / 2 - tau := by linarith
      positivity
    linarith
  cases b1 <;> cases b2 <;> cases b3 <;> dsimp only <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨fun _ => by simp [shrinkTau_zero htau0], fun h => by simp at h⟩
  · exact ⟨fun _ => by simp [shrinkTau_zero htau0], fun h => by simp at h⟩
  · exact ⟨fun _ => by simp [shrinkTau_zero htau0], fun h => by simp at h⟩
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have hEq : m * (0 * zhi + 0 * zhi + zhi * zhi) = m * zhi ^ 2 := by ring
    rw [hEq]; unfold shrinkTau; rw [if_pos (by linarith)]; linarith
  · exact ⟨fun _ => by simp [shrinkTau_zero htau0], fun h => by simp at h⟩
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have hEq : m * (zhi * 0 + zhi * zhi + 0 * zhi) = m * zhi ^ 2 := by ring
    rw [hEq]; unfold shrinkTau; rw [if_pos (by linarith)]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have hEq : m * (zhi * zhi + zhi * 0 + zhi * 0) = m * zhi ^ 2 := by ring
    rw [hEq]; unfold shrinkTau; rw [if_pos (by linarith)]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have hEq : m * (zhi * zhi + zhi * zhi + zhi * zhi) = 3 * m * zhi ^ 2 := by ring
    rw [hEq]; unfold shrinkTau; rw [if_pos (by linarith)]; linarith

/-- **R29_04 (Universal Positive-Cone `k`-of-`n` Zero-Subthreshold Support Depth Lower Bound `k ≤ r^D` — Layer A).**
    On ANY pure positive-cone `OneLawHypergraph N` (`s_e ∈ {0, +1}`, WITH arbitrary shunts `s_e = 0`)
    whose hyperedges have order `≤ r`, if `0 < ol1Iter g gL 0 G (fun _ => 0) z0 D out` (`z0 ≥ 0`),
    there exists a triggering support subset `A0 : Finset (Fin N)` of size `A0.card ≤ r ^ D` inside
    `{i | 0 < z0 i}` such that EVERY `w0 ≥ 0` positive on `A0` ALSO triggers `0 < ol1Iter ... D out`.
    Consequently, exact zero-subthreshold `k`-of-`n` threshold detection requires `k ≤ r ^ D`
    (`D ≥ ⌈log_2 k⌉` for binary synapses `r = 2`, `D ≥ ⌈log_3 k⌉` for triadic `OneLawTerm` `r = 3`). -/
theorem r29_positive_cone_k_of_n_exact_support_depth_lower_bound
    {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ) (r D : ℕ)
    (hg : 0 < g) (hgL : 0 < gL)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos ∨ e.sign = TermSign.zero)
    (hdeg : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.factors.length ≤ r) :
    ∀ (z0 : Fin N → ℝ), (∀ i, 0 ≤ z0 i) → ∀ (out : Fin N),
      0 < ol1Iter g gL 0 G (fun _ => 0) z0 D out →
      ∃ A0 : Finset (Fin N),
        A0.card ≤ r ^ D ∧
        (∀ i ∈ A0, 0 < z0 i) ∧
        (∀ w0 : Fin N → ℝ, (∀ i, 0 ≤ w0 i) → (∀ i ∈ A0, 0 < w0 i) →
          0 < ol1Iter g gL 0 G (fun _ => 0) w0 D out) := by
  classical
  have hnn : ∀ (d : ℕ) (w : Fin N → ℝ), (∀ i, 0 ≤ w i) → ∀ j, 0 ≤ ol1Iter g gL 0 G (fun _ => 0) w d j := by
    intro d w hw
    induction d with
    | zero => exact hw
    | succ d ih =>
      intro j
      have hpos' : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg := by
        intro i e he; rcases hposG i e he with h | h <;> simp [h]
      exact (Arche.Calculus.SteeringFoundations3.r12_compiled_positive_cone_nonneg_invariance
        G g gL 0 (fun _ => 0) (ol1Iter g gL 0 G (fun _ => 0) w d) hg.le hgL le_rfl (fun _ => le_rfl) ih hpos' j).1
  have hstep_pos_iff : ∀ (z : Fin N → ℝ), (∀ i, 0 ≤ z i) → ∀ (v : Fin N),
      0 < ol1Step g gL 0 G 0 z v ↔
        ∃ e ∈ G.incoming v, e.sign = TermSign.pos ∧ 0 < e.mult ∧ ∀ j ∈ e.factors, 0 < z j := by
    intro z hz v
    have hD : 0 ≤ G.denomSum z v := denomSum_nonneg G z v
    have hden : 0 < gL + |(0 : ℝ)| + g * G.denomSum z v := by simp only [abs_zero, add_zero]; nlinarith
    have hsh0 : ∀ y : ℝ, 0 < shrinkTau 0 y ↔ 0 < y := by
      intro y; unfold shrinkTau; split_ifs with h1 h2 <;> constructor <;> intro h <;> linarith
    rw [ol1Step, hsh0, ol1Target]
    change 0 < (0 + g * G.signedSum z v) / (gL + |(0 : ℝ)| + g * G.denomSum z v) ↔ _
    rw [zero_add, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hg]
    unfold OneLawHypergraph.signedSum
    have hterm_nn : ∀ e ∈ G.incoming v, 0 ≤ e.sign.toReal * (e.mult : ℝ) * e.evalProd z := by
      intro e he
      have hep : 0 ≤ e.evalProd z := List.prod_nonneg (by
        intro x hx; rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz j)
      rcases hposG v e he with hp | hz0_s
      · simp [hp, TermSign.toReal]; positivity
      · simp [hz0_s, TermSign.toReal]
    constructor
    · intro hsum_pos
      have hex_pos : ∃ e ∈ G.incoming v, 0 < e.sign.toReal * (e.mult : ℝ) * e.evalProd z := by
        by_contra hall; push Not at hall
        have h0 : ((G.incoming v).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 :=
          List.sum_eq_zero (by
            intro x hx; rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
            linarith [hterm_nn e he, hall e he])
        linarith
      rcases hex_pos with ⟨e, he, he_pos⟩
      have hsign : e.sign = TermSign.pos := by
        rcases hposG v e he with hp | hz_s
        · exact hp
        · simp [hz_s, TermSign.toReal] at he_pos
      have hmult : 0 < e.mult := by
        by_contra hm0; have : e.mult = 0 := by omega
        simp [this] at he_pos
      refine ⟨e, he, hsign, hmult, fun j hj => ?_⟩
      by_contra hj0
      have hzj : z j = 0 := le_antisymm (not_lt.1 hj0) (hz j)
      rw [e.evalProd_eq_zero_of_mem z hj hzj, mul_zero] at he_pos
      linarith
    · rintro ⟨e, he, hsign, hmult, hfacs⟩
      have hep_aux : ∀ fs : List (Fin N), (∀ j ∈ fs, 0 < z j) → 0 < (fs.map z).prod := by
        intro fs hfs
        induction fs with
        | nil => simp
        | cons j js ih_p =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_pos (hfs j List.mem_cons_self)
            (ih_p (fun j' hj' => hfs j' (List.mem_cons_of_mem j hj')))
      have hep_pos : 0 < e.evalProd z := hep_aux e.factors hfacs
      have he_val : 0 < e.sign.toReal * (e.mult : ℝ) * e.evalProd z := by
        rw [hsign, TermSign.toReal, one_mul]; exact mul_pos (Nat.cast_pos.2 hmult) hep_pos
      have hle_sum : ∀ es : List (OneLawTerm N),
          (∀ e' ∈ es, 0 ≤ e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z) →
          e ∈ es → e.sign.toReal * (e.mult : ℝ) * e.evalProd z ≤
            (es.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum := by
        intro es hes hmem
        induction es with
        | nil => cases hmem
        | cons hd tl ih_s =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 hmem with rfl | htl
          · have htl_nn : 0 ≤ (tl.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum :=
              List.sum_nonneg (by
                intro x hx; rcases List.mem_map.1 hx with ⟨e', he', rfl⟩
                exact hes e' (List.mem_cons_of_mem _ he'))
            linarith
          · have hhd_nn := hes hd List.mem_cons_self
            have hrec := ih_s (fun e' he' => hes e' (List.mem_cons_of_mem hd he')) htl
            linarith
      exact lt_of_lt_of_le he_val (hle_sum (G.incoming v) hterm_nn he)
  induction D with
  | zero =>
    intro z0 _ out hout
    simp only [ol1Iter] at hout
    refine ⟨{out}, by simp, ?_, ?_⟩
    · intro i hi; rw [Finset.mem_singleton.1 hi]; exact hout
    · intro w0 _ hw0; simp only [ol1Iter]; exact hw0 out (Finset.mem_singleton_self out)
  | succ D ih =>
    intro z0 hz0 out hout
    simp only [ol1Iter] at hout
    rw [hstep_pos_iff _ (hnn D z0 hz0) out] at hout
    rcases hout with ⟨e, he, hsign, hmult, hfacs⟩
    have hlist : ∀ fs : List (Fin N), (∀ j ∈ fs, 0 < ol1Iter g gL 0 G (fun _ => 0) z0 D j) →
        ∃ A0 : Finset (Fin N),
          A0.card ≤ fs.length * r ^ D ∧
          (∀ i ∈ A0, 0 < z0 i) ∧
          (∀ w0 : Fin N → ℝ, (∀ i, 0 ≤ w0 i) → (∀ i ∈ A0, 0 < w0 i) →
            ∀ j ∈ fs, 0 < ol1Iter g gL 0 G (fun _ => 0) w0 D j) := by
      intro fs hfs
      induction fs with
      | nil => exact ⟨∅, by simp, by simp, by simp⟩
      | cons j rest ih_fs =>
        obtain ⟨Aj, hAj_card, hAj_z0, hAj_w⟩ := ih z0 hz0 j (hfs j (List.mem_cons_self))
        obtain ⟨Ar, hAr_card, hAr_z0, hAr_w⟩ := ih_fs (fun j' hj' => hfs j' (List.mem_cons_of_mem j hj'))
        refine ⟨Aj ∪ Ar, ?_, ?_, ?_⟩
        · calc (Aj ∪ Ar).card ≤ Aj.card + Ar.card := Finset.card_union_le Aj Ar
            _ ≤ r ^ D + rest.length * r ^ D := Nat.add_le_add hAj_card hAr_card
            _ = (rest.length + 1) * r ^ D := by ring
        · intro i hi
          rcases Finset.mem_union.1 hi with h | h
          · exact hAj_z0 i h
          · exact hAr_z0 i h
        · intro w0 hw0 hwA j' hj'
          rcases List.mem_cons.1 hj' with rfl | hmem
          · exact hAj_w w0 hw0 (fun i hi => hwA i (Finset.mem_union_left _ hi))
          · exact hAr_w w0 hw0 (fun i hi => hwA i (Finset.mem_union_right _ hi)) j' hmem
    obtain ⟨A0, hcard, hAz0, hAw⟩ := hlist e.factors hfacs
    refine ⟨A0, ?_, hAz0, fun w0 hw0 hwA => ?_⟩
    · calc A0.card ≤ e.factors.length * r ^ D := hcard
        _ ≤ r * r ^ D := Nat.mul_le_mul_right _ (hdeg out e he)
        _ = r ^ (D + 1) := by rw [pow_succ']
    · simp only [ol1Iter]
      rw [hstep_pos_iff _ (hnn D w0 hw0) out]
      exact ⟨e, he, hsign, hmult, hAw w0 hw0 hwA⟩

/-- **R29_05 (Balanced Order-2 Tree Exact `log2 k` Depth `k`-of-`k` Coincidence Upper Bound).**
    Matching the `k ≤ 2 ^ D` lower bound of `R29_04`, `order2DivTree a m D x` (`a, m > 0`, `x ≥ 0`)
    evaluates to **exact `0`** whenever ANY of the `2 ^ D` inputs vanishes (`≤ 2^D - 1` active),
    and is strictly positive whenever ALL `2 ^ D` inputs are strictly positive. -/
theorem r29_order2_tree_exact_log2_depth_k_of_k_coincidence
    (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (D : ℕ) (x : Fin (2 ^ D) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ order2DivTree a m D x ∧
    (0 < order2DivTree a m D x ↔ ∀ i : Fin (2 ^ D), 0 < x i) ∧
    (order2DivTree a m D x = 0 ↔ ∃ i : Fin (2 ^ D), x i = 0) := by
  induction D with
  | zero =>
    dsimp only [order2DivTree]
    have hfin : ∀ i : Fin (2 ^ 0), i = ⟨0, Nat.one_pos⟩ := fun i => Fin.ext (by omega)
    refine ⟨hx _, ⟨fun h i => hfin i ▸ h, fun h => h _⟩, ⟨fun h => ⟨⟨0, Nat.one_pos⟩, h⟩, ?_⟩⟩
    rintro ⟨i, hi⟩; rw [hfin i] at hi; exact hi
  | succ D ih =>
    dsimp only [order2DivTree]
    set xL : Fin (2 ^ D) → ℝ := fun i => x ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩
    set xR : Fin (2 ^ D) → ℝ := fun i => x ⟨2 ^ D + i.1, by have := i.2; rw [pow_succ]; omega⟩
    obtain ⟨hL_nn, hL_pos, _⟩ := ih xL (fun i => hx _)
    obtain ⟨hR_nn, hR_pos, _⟩ := ih xR (fun i => hx _)
    set L := order2DivTree a m D xL
    set R := order2DivTree a m D xR
    have hden : 0 < a + m * L * R := by positivity
    have hval_nn : 0 ≤ (m * L * R) / (a + m * L * R) := div_nonneg (by positivity) hden.le
    have hpos_iff : 0 < (m * L * R) / (a + m * L * R) ↔ ∀ i : Fin (2 ^ (D + 1)), 0 < x i := by
      rw [div_pos_iff_of_pos_right hden, mul_assoc, mul_pos_iff_of_pos_left hm]
      have hLR : 0 < L * R ↔ 0 < L ∧ 0 < R :=
        ⟨fun h =>
          ⟨lt_of_le_of_ne hL_nn (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl 0 h),
           lt_of_le_of_ne hR_nn (fun h0 => by rw [← h0, mul_zero] at h; exact lt_irrefl 0 h)⟩,
         fun ⟨h1, h2⟩ => mul_pos h1 h2⟩
      rw [hLR, hL_pos, hR_pos]
      constructor
      · intro ⟨h1, h2⟩ i
        by_cases hi : i.1 < 2 ^ D
        · exact h1 ⟨i.1, hi⟩
        · have hp : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ, Nat.mul_two]
          have hi2 : i.1 < 2 ^ D + 2 ^ D := hp ▸ i.2
          have hsub : i.1 - 2 ^ D < 2 ^ D := by omega
          have hEq : (⟨2 ^ D + (i.1 - 2 ^ D), by omega⟩ : Fin (2 ^ (D + 1))) = i :=
            Fin.ext (Nat.add_sub_of_le (not_lt.1 hi))
          simpa [xR, hEq] using h2 ⟨i.1 - 2 ^ D, hsub⟩
      · intro hall
        exact ⟨fun i => hall _, fun i => hall _⟩
    refine ⟨hval_nn, hpos_iff, ?_⟩
    constructor
    · intro h0
      have hnot : ¬ ∀ i : Fin (2 ^ (D + 1)), 0 < x i := by
        rw [← hpos_iff, h0]; exact lt_irrefl 0
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      exact ⟨i, le_antisymm hi (hx i)⟩
    · rintro ⟨i, hi⟩
      by_contra hne
      have hpos : 0 < (m * L * R) / (a + m * L * R) := lt_of_le_of_ne hval_nn (Ne.symm hne)
      have := hpos_iff.1 hpos i
      linarith

/-- **R29_06 (Single-Layer Order-1 Linear `k`-of-`n` Saturation-Compression Margin Ceiling).**
    For ANY `a, m, zhi > 0` and threshold `k ≥ 2`, a 1-layer Order-1 symmetric positive-cone threshold
    sum `y(c) = (c * m * zhi) / (a + c * m * zhi)` suffers a universal saturation-compression ceiling
    `y(k) - y(k - 1) ≤ (√k - √(k - 1))^2 < 1 / (4 * (k - 1))`. -/
theorem r29_order1_linear_threshold_saturation_margin_ceiling
    (a m zhi k : ℝ) (ha : 0 < a) (hm : 0 < m) (hzhi : 0 < zhi) (hk : 2 ≤ k) :
    let y := fun c => (c * (m * zhi)) / (a + c * (m * zhi))
    y k - y (k - 1) ≤ (Real.sqrt k - Real.sqrt (k - 1)) ^ 2 ∧
    (Real.sqrt k - Real.sqrt (k - 1)) ^ 2 < 1 / (4 * (k - 1)) := by
  dsimp only
  have hkm1 : 0 < k - 1 := by linarith
  have hk_pos : 0 < k := by linarith
  have hr22 := (Theia.Steering.Part04.r22_single_neuron_optimal_probe_and_a_independent_sup_gap
    a (k - 1) k ha hkm1 (by linarith)).2
    (m * zhi) (mul_pos hm hzhi)
  dsimp only at hr22
  have hsk1 : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.2 hkm1
  have hsk : Real.sqrt (k - 1) < Real.sqrt k := Real.sqrt_lt_sqrt hkm1.le (by linarith)
  have hsum_pos : 0 < Real.sqrt k + Real.sqrt (k - 1) := by positivity
  have hsq_k : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hsq_k1 : Real.sqrt (k - 1) ^ 2 = k - 1 := Real.sq_sqrt hkm1.le
  have hrad_eq : (Real.sqrt k - Real.sqrt (k - 1)) / (Real.sqrt k + Real.sqrt (k - 1)) =
      (Real.sqrt k - Real.sqrt (k - 1)) ^ 2 := by
    rw [div_eq_iff hsum_pos.ne']
    nlinarith [hsq_k, hsq_k1]
  have hrad_inv : (Real.sqrt k - Real.sqrt (k - 1)) ^ 2 = 1 / (Real.sqrt k + Real.sqrt (k - 1)) ^ 2 := by
    rw [eq_div_iff (by positivity)]
    have : ((Real.sqrt k - Real.sqrt (k - 1)) * (Real.sqrt k + Real.sqrt (k - 1))) ^ 2 = 1 := by
      have : (Real.sqrt k - Real.sqrt (k - 1)) * (Real.sqrt k + Real.sqrt (k - 1)) = 1 := by
        nlinarith [hsq_k, hsq_k1]
      rw [this]; norm_num
    nlinarith [this]
  refine ⟨by linarith, ?_⟩
  rw [hrad_inv]
  have hsum_gt : 4 * (k - 1) < (Real.sqrt k + Real.sqrt (k - 1)) ^ 2 := by
    have : 2 * Real.sqrt (k - 1) < Real.sqrt k + Real.sqrt (k - 1) := by linarith
    nlinarith [hsq_k1, this]
  exact div_lt_div_of_pos_left one_pos (by positivity) hsum_gt

/-!
## §2. Rung 30 — Cortical Hierarchy (`V1 ↔ PFC`) Apical-Basal Reality Firewall & Top-Down Attention Gain
-/

/-- **R30_01 (Cortical `V1 ↔ PFC` Apical-Basal Reality Firewall Across All Time & Arbitrary `u_PFC → ∞` — Layer A).**
    Across any cortical area partition `V1 : Fin N → Prop`, if every active (`e.sign ≠ .zero`) incoming
    hyperedge into every `V1` neuron carries at least one `V1` basal factor (`∃ b ∈ e.factors, V1 b`),
    then in sensory darkness (`∀ t v, V1 v → u t v = 0`, `∀ v, V1 v → z0 v = 0`), EVERY `V1` neuron
    evaluates to **exact `0` for ALL `t ∈ ℕ`** regardless of arbitrarily large, time-varying top-down
    prefrontal drive `u t p` (`¬ V1 p`) and arbitrary latched PFC working memory `z0 p`. -/
theorem r30_apical_basal_reality_firewall_all_time_arbitrary_pfc_drive
    {N : ℕ} (G : OneLawHypergraph N) (V1 : Fin N → Prop) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hgated : ∀ v : Fin N, V1 v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero → ∃ b ∈ e.factors, V1 b)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_dark : ∀ (t : ℕ) (v : Fin N), V1 v → u t v = 0)
    (hz0_dark : ∀ v : Fin N, V1 v → z0 v = 0) :
    ∀ (t : ℕ) (v : Fin N), V1 v → ol1Iter g gL tau G u z0 t v = 0 := by
  intro t
  induction t with
  | zero => exact hz0_dark
  | succ t ih =>
    intro v hv
    simp only [ol1Iter]
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) v
      (hu_dark t v hv) (fun e he hs => by
        obtain ⟨b, hb_mem, hb_V1⟩ := hgated v hv e he hs
        exact ⟨b, hb_mem, ih b hb_V1⟩)

/-- **R30_02 (Exact Quantitative Top-Down Attentional Gain Ratio, `3×–5×` Canonical Witnesses & `u_PFC → ∞` Ceiling).**
    With bottom-up basal weight `m_bas > 0` and Order-2 apical-basal top-down weight `m_top > 0`:
    1. In sensory darkness (`b = 0`), attended response vanishes (`0.0`) for ALL `p ≥ 0`.
    2. For `b > 0, p > 0`, the exact attentional gain ratio equals
       `((m_bas + m_top * p) * (a + m_bas * b)) / (m_bas * (a + (m_bas + m_top * p) * b))`,
       strictly exceeding `1` and strictly bounded above by `1 + m_top / m_bas` (`p < 1`).
    3. At canonical `(a = 16/11, m_bas = 1, m_top = 8, p = 3/4)`, gain equals exact **`175 / 47`**
       at `b = 1/4` and strictly exceeds **`5×`** (`399 / 79 ≈ 5.0506 > 5`) at `b = 1/10`. -/
theorem r30_apical_basal_quantitative_gain_amplification_and_ceiling
    (a m_bas m_top b p : ℝ)
    (ha : 0 < a) (hmb : 0 < m_bas) (hmt : 0 < m_top) (hb : 0 < b) (hp0 : 0 < p) (hp1 : p < 1) :
    let y_unatt := fun x => (m_bas * x) / (a + m_bas * x)
    let y_att := fun x q => ((m_bas + m_top * q) * x) / (a + (m_bas + m_top * q) * x)
    y_att 0 p = 0 ∧
    y_att b p / y_unatt b =
      ((m_bas + m_top * p) * (a + m_bas * b)) / (m_bas * (a + (m_bas + m_top * p) * b)) ∧
    1 < y_att b p / y_unatt b ∧
    y_att b p / y_unatt b < 1 + m_top / m_bas ∧
    ((((1 : ℝ) + 8 * (3 / 4)) * (1 / 4)) / (16 / 11 + (1 + 8 * (3 / 4)) * (1 / 4))) /
      (((1 : ℝ) * (1 / 4)) / (16 / 11 + 1 * (1 / 4))) = 175 / 47 ∧
    (5 : ℝ) < ((((1 : ℝ) + 8 * (3 / 4)) * (1 / 10)) / (16 / 11 + (1 + 8 * (3 / 4)) * (1 / 10))) /
      (((1 : ℝ) * (1 / 10)) / (16 / 11 + 1 * (1 / 10))) := by
  dsimp only
  have hd_un : 0 < a + m_bas * b := by positivity
  have hd_at : 0 < a + (m_bas + m_top * p) * b := by positivity
  have hratio : (((m_bas + m_top * p) * b) / (a + (m_bas + m_top * p) * b)) / ((m_bas * b) / (a + m_bas * b)) =
      ((m_bas + m_top * p) * (a + m_bas * b)) / (m_bas * (a + (m_bas + m_top * p) * b)) := by
    field_simp [hd_un.ne', hd_at.ne', hmb.ne', hb.ne']
  refine ⟨by simp, hratio, ?_, ?_, by norm_num, by norm_num⟩
  · rw [hratio, one_lt_div (by positivity)]
    have : 0 < a * m_top * p := by positivity
    nlinarith
  · rw [hratio, div_lt_iff₀ (by positivity)]
    have h1 : (1 + m_top / m_bas) * (m_bas * (a + (m_bas + m_top * p) * b)) =
        (m_bas + m_top) * (a + (m_bas + m_top * p) * b) := by field_simp [hmb.ne']
    rw [h1]
    have hmp_lt : m_bas + m_top * p < m_bas + m_top := by nlinarith
    have hmtpb : 0 < m_top * p * b := by positivity
    have hd_lt : a + m_bas * b < a + (m_bas + m_top * p) * b := by linarith
    exact mul_lt_mul'' hmp_lt hd_lt (by positivity) (by positivity)

/-- **R30_03 (Bidirectional `L4 → L23 ↔ PFC` Post-Stimulus 2-Step Self-Clearing Without Seizure — Layer A).**
    In a bidirectional recurrent cortical hierarchy where thalamic-recipient `L4` has no internal active
    recurrence (`∀ e ∈ G.incoming b, e.sign = .zero`) and pyramidal `L23` active incoming edges are
    gated by `L4` (`∃ b ∈ e.factors, L4 b`), starting from **ANY previously active visual state `z0`**,
    once external visual drive turns off (`u t v = 0` on `L4 ∪ L23`), `L4` clears at `t = 1` and BOTH
    `L4` and `L23` clear to **exact `0.0` for ALL `t ≥ 2`** (`0` reverberatory seizure). -/
theorem r30_bidirectional_v1_pfc_post_stimulus_two_step_self_clearing
    {N : ℕ} (G : OneLawHypergraph N) (L4 L23 : Fin N → Prop) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hL4_feed : ∀ b : Fin N, L4 b → ∀ e ∈ G.incoming b, e.sign = TermSign.zero)
    (hL23_gated : ∀ v : Fin N, L23 v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero → ∃ b ∈ e.factors, L4 b)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_L4 : ∀ (t : ℕ) (b : Fin N), L4 b → u t b = 0)
    (hu_L23 : ∀ (t : ℕ) (v : Fin N), L23 v → u t v = 0) :
    (∀ (t : ℕ) (b : Fin N), 1 ≤ t → L4 b → ol1Iter g gL tau G u z0 t b = 0) ∧
    (∀ (t : ℕ) (v : Fin N), 2 ≤ t → L23 v → ol1Iter g gL tau G u z0 t v = 0) := by
  have hL4_clear : ∀ (k : ℕ) (b : Fin N), L4 b → ol1Iter g gL tau G u z0 (k + 1) b = 0 := by
    intro k b hb
    simp only [ol1Iter]
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u k) (ol1Iter g gL tau G u z0 k) b
      (hu_L4 k b hb) (fun e he hs => False.elim (hs (hL4_feed b hb e he)))
  refine ⟨?_, ?_⟩
  · intro t b ht hb
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact hL4_clear k b hb
  · intro t v ht hv
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    change ol1Step g gL tau G (u (k + 1)) (ol1Iter g gL tau G u z0 (k + 1)) v = 0
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u (k + 1)) (ol1Iter g gL tau G u z0 (k + 1)) v
      (hu_L23 (k + 1) v hv) (fun e he hs => by
        obtain ⟨b, hb_mem, hb_L4⟩ := hL23_gated v hv e he hs
        exact ⟨b, hb_mem, hL4_clear k b hb_L4⟩)

/-- **R30_04 (Order-1 Linear Top-Down Feedback Dark-Hallucination Converse Wall — Exact `iff` — Layer B).**
    Conversely, replacing Order-2 apical-basal gating with Order-1 additive top-down feedback
    `(+1, m_fb, [PFC])` in total sensory darkness (`basal = 0, u_V1 = 0`) triggers dark hallucination
    above detection threshold `theta ≥ 0` (`theta + tau < 1`) **if and only if**
    `a * (theta + tau) / (m_fb * (1 - theta - tau)) < p`. -/
theorem r30_order1_linear_topdown_dark_hallucination_converse_wall
    (a tau theta m_fb p : ℝ)
    (ha : 0 < a) (htau : 0 ≤ tau) (htheta : 0 ≤ theta) (hcap : theta + tau < 1)
    (hm : 0 < m_fb) (hp : 0 ≤ p) :
    theta < shrinkTau tau ((m_fb * p) / (a + m_fb * p)) ↔
      a * (theta + tau) / (m_fb * (1 - theta - tau)) < p := by
  have hden : 0 < a + m_fb * p := by positivity
  have h1m : 0 < m_fb * (1 - theta - tau) := mul_pos hm (by linarith)
  have hy_nn : 0 ≤ (m_fb * p) / (a + m_fb * p) := div_nonneg (by positivity) hden.le
  have hsh : theta < shrinkTau tau ((m_fb * p) / (a + m_fb * p)) ↔
      theta + tau < (m_fb * p) / (a + m_fb * p) := by
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · exfalso; linarith
    · constructor
      · intro h; exfalso; linarith
      · intro h; exfalso; linarith
  rw [hsh, lt_div_iff₀ hden, div_lt_iff₀ h1m]
  constructor <;> intro h <;> nlinarith

/-- **R30_05 (Dual Communication Subspace Ambiguous-Contrast Tie-Breaking & Exact `0.0` Unselected Crosstalk).**
    Under equal ambiguous bottom-up sensory contrast `b > 0` across two cortical columns sharing lateral
    normalization (`d_lat ≥ 0`), selective top-down attention (`p_A > 0, p_B = 0`) strictly breaks
    symmetry in favor of `V1_A` (`y_B < y_A`), while the unselected inter-areal communication subspace
    readout `(m_comm * z_B * 0) / (a + m_comm * z_B * 0)` evaluates to **exact `0.0`**. -/
theorem r30_dual_communication_subspace_tiebreak_and_zero_crosstalk
    (a m_bas m_top d_lat m_comm b p_A z_A z_B : ℝ)
    (ha : 0 < a) (hmb : 0 < m_bas) (hmt : 0 < m_top) (hdl : 0 ≤ d_lat)
    (hb : 0 < b) (hpA : 0 < p_A) (hzB_le_zA : z_B ≤ z_A) (hzB_nn : 0 ≤ z_B) :
    let y_A := ((m_bas + m_top * p_A) * b) / (a + (m_bas + m_top * p_A) * b + d_lat * z_B)
    let y_B := (m_bas * b) / (a + m_bas * b + d_lat * z_A)
    let comm_B := (m_comm * z_B * (0 : ℝ)) / (a + m_comm * z_B * (0 : ℝ))
    y_B < y_A ∧ comm_B = 0 := by
  dsimp only
  refine ⟨?_, by simp⟩
  have hzA_nn : 0 ≤ z_A := hzB_nn.trans hzB_le_zA
  have hdA : 0 < a + (m_bas + m_top * p_A) * b + d_lat * z_B := by positivity
  have hdB : 0 < a + m_bas * b + d_lat * z_A := by positivity
  rw [div_lt_div_iff₀ hdB hdA]
  have hdz : d_lat * z_B ≤ d_lat * z_A := mul_le_mul_of_nonneg_left hzB_le_zA hdl
  have hmb_dz : 0 ≤ m_bas * b * (d_lat * z_A - d_lat * z_B) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hdz)
  have hextra : 0 < m_top * p_A * b * (a + d_lat * z_A) := by positivity
  linarith

/-- **R30_06 (Asynchronous Arbitrary-Skew Apical-Basal Reality Firewall — Layer A).**
    Under ANY asynchronous subset schedule `S` and ANY heterogeneous inter-areal rate skew `r`
    (e.g. `1,000×` axonal conduction skew between `V1` and `PFC`), the `V1` Apical-Basal Reality
    Firewall (`ol1AsyncIter ... t v = 0` for all `v ∈ V1`) holds identically for all `t ∈ ℕ`. -/
theorem r30_async_arbitrary_skew_apical_basal_reality_firewall
    {N : ℕ} (G : OneLawHypergraph N) (V1 : Fin N → Prop) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hgated : ∀ v : Fin N, V1 v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero → ∃ b ∈ e.factors, V1 b)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_dark : ∀ (t : ℕ) (v : Fin N), V1 v → u t v = 0)
    (hz0_dark : ∀ v : Fin N, V1 v → z0 v = 0) :
    ∀ (t : ℕ) (v : Fin N), V1 v → ol1AsyncIter g gL tau G S r u z0 t v = 0 := by
  intro t
  induction t with
  | zero => exact hz0_dark
  | succ t ih =>
    intro v hv
    simp only [ol1AsyncIter, ol1AsyncStep]
    have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) v = 0 :=
      ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) v
        (hu_dark t v hv) (fun e he hs => by
          obtain ⟨b, hb_mem, hb_V1⟩ := hgated v hv e he hs
          exact ⟨b, hb_mem, ih b hb_V1⟩)
    rw [ih v hv, hstep0]
    split_ifs <;> ring

/-!
## §3. Rung 31 — Autonomous Self-Timed Clockless Positive-Cone Iterative Shift-and-Add Multiplier / MAC
-/

/-- **R31_01 (Order-3 Positive-Cone Dual-Rail Partial-Product Mux Zero-Spacer & Exact Boolean Truth).**
    The Order-3 positive-cone partial-product multiplexer `PP0 = req * (B0*A0 + B0*A1 + B1*A0)`,
    `PP1 = req * B1 * A1` outputs exact `(0, 0)` spacer whenever `req = 0` or `B = (0,0)` or `A = (0,0)`,
    and exact 1-hot `b_bit && a_bit` (`false` rail `== 0`) across all 4 Boolean pairs when `req, zhi > 0`. -/
theorem r31_dual_rail_partial_product_mux_zero_spacer_and_exact_truth
    (req zhi : ℝ) (b_bit a_bit : Bool) (hreq : 0 < req) (hzhi : 0 < zhi) :
    (∀ B0 B1 A0 A1 : ℝ,
      (0 : ℝ) * (B0 * A0 + B0 * A1 + B1 * A0) = 0 ∧ (0 : ℝ) * B1 * A1 = 0 ∧
      req * (0 * A0 + 0 * A1 + 0 * A0) = 0 ∧ req * 0 * A1 = 0 ∧
      req * (B0 * 0 + B0 * 0 + B1 * 0) = 0 ∧ req * B1 * 0 = 0) ∧
    (let B0 := if b_bit then (0 : ℝ) else zhi
     let B1 := if b_bit then zhi else (0 : ℝ)
     let A0 := if a_bit then (0 : ℝ) else zhi
     let A1 := if a_bit then zhi else (0 : ℝ)
     let PP0 := req * (B0 * A0 + B0 * A1 + B1 * A0)
     let PP1 := req * B1 * A1
     ((0 < PP1 ∧ PP0 = 0) ↔ (b_bit && a_bit) = true) ∧
     ((0 < PP0 ∧ PP1 = 0) ↔ (b_bit && a_bit) = false)) := by
  refine ⟨fun _ _ _ _ => ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩, ?_⟩
  cases b_bit <;> cases a_bit <;> dsimp only <;>
    refine ⟨?_, ?_⟩ <;> simp <;> try positivity

/-- **R31_02 (Master-Slave Two-Phase Non-Overlap Feedback Isolation Theorem — Layer A).**
    On `OneLawHypergraph N`, let `m : Fin N` be a Master Accumulator coordinate whose incoming edges
    partition into `G_self.incoming m` (reading only `{m, m_opp}`) plus write/erase edges in `G.incoming m`
    every additional edge of which carries a control gate `g_ctrl ∈ e.factors` currently inactive
    (`z g_ctrl = 0`). If `z` is a local fixed point of `G_self` at `m`, then `ol1Step g gL tau G u z m = z m`
    identically — freezing `Master` throughout arbitrary asynchronous `ALU` / `Slave` carry rippling. -/
theorem r31_master_slave_two_phase_nonoverlap_eliminates_feedback_race
    {N : ℕ} (G_self : OneLawHypergraph N) (extra : List (OneLawTerm N))
    (g gL tau : ℝ) (u z : Fin N → ℝ) (m : Fin N)
    (hoff : ∀ e ∈ extra, ∃ gate ∈ e.factors, z gate = 0)
    (hfix : ol1Step g gL tau G_self u z m = z m) :
    let G : OneLawHypergraph N := ⟨fun i => if i = m then extra ++ G_self.incoming m else G_self.incoming i⟩
    ol1Step g gL tau G u z m = z m := by
  dsimp only
  induction extra with
  | nil =>
    have hG0 : (⟨fun i => if i = m then [] ++ G_self.incoming m else G_self.incoming i⟩ : OneLawHypergraph N) = G_self := by
      cases G_self; congr 1; funext i; by_cases hi : i = m <;> simp [hi]
    rw [hG0]; exact hfix
  | cons e rest ih =>
    have ih' := ih (fun e' he' => hoff e' (List.mem_cons_of_mem e he'))
    rcases hoff e (List.mem_cons_self) with ⟨gate, hmem, hzero⟩
    set G_rest : OneLawHypergraph N :=
      ⟨fun i => if i = m then rest ++ G_self.incoming m else G_self.incoming i⟩
    have hstep :=
      Arche.Calculus.SteeringFoundations1.r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
        G_rest g gL tau u z m gate e hmem hzero m
    have hG_eq : (⟨fun i => if i = m then (e :: rest) ++ G_self.incoming m else G_self.incoming i⟩ : OneLawHypergraph N) =
        ⟨fun i => if i = m then e :: G_rest.incoming i else G_rest.incoming i⟩ := by
      congr 1; funext i; by_cases hi : i = m <;> simp [G_rest, hi]
    rw [hG_eq, hstep, ih']

/-- **R31_03 (Multi-Bit Dual-Rail Completion Barrier Fires `iff` Every Carry/Sum Bit Has Resolved).**
    Across any `W`-bit non-negative dual-rail output `(S0, S1 : Fin W → ℝ)` (`0 ≤ S0 i`, `0 ≤ S1 i`),
    the positive-cone completion product `∏ i : Fin W, (S0 i + S1 i)` is strictly positive **iff**
    every bit `i : Fin W` has resolved (`0 < S0 i ∨ 0 < S1 i`), and vanishes (`= 0`) whenever ANY
    single ripple-carry bit remains at the `(0, 0)` spacer. -/
theorem r31_multibit_dual_rail_completion_barrier_iff_all_bits_resolved
    {W : ℕ} (S0 S1 : Fin W → ℝ) (h0 : ∀ i, 0 ≤ S0 i) (h1 : ∀ i, 0 ≤ S1 i) :
    (0 < Finset.univ.prod (fun i : Fin W => S0 i + S1 i) ↔
      ∀ i : Fin W, 0 < S0 i ∨ 0 < S1 i) ∧
    (Finset.univ.prod (fun i : Fin W => S0 i + S1 i) = 0 ↔
      ∃ i : Fin W, S0 i = 0 ∧ S1 i = 0) := by
  have hbit_pos : ∀ i : Fin W, 0 < S0 i + S1 i ↔ 0 < S0 i ∨ 0 < S1 i := by
    intro i; constructor
    · intro h; by_contra hnot; push Not at hnot; linarith [h0 i, h1 i]
    · rintro (h | h) <;> linarith [h0 i, h1 i]
  have hbit_zero : ∀ i : Fin W, S0 i + S1 i = 0 ↔ S0 i = 0 ∧ S1 i = 0 := by
    intro i; constructor
    · intro h; exact ⟨by linarith [h0 i, h1 i], by linarith [h0 i, h1 i]⟩
    · rintro ⟨hA, hB⟩; linarith
  refine ⟨?_, ?_⟩
  · constructor
    · intro hprod i
      rw [← hbit_pos i]
      by_contra hnot
      have hi0 : S0 i + S1 i = 0 := le_antisymm (not_lt.1 hnot) (add_nonneg (h0 i) (h1 i))
      have hp0 : Finset.univ.prod (fun j : Fin W => S0 j + S1 j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi0
      linarith
    · intro hall
      exact Finset.prod_pos (fun i _ => (hbit_pos i).2 (hall i))
  · rw [Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, hbit_zero]

/-- **R31_04 (Schmitt-Trigger Return-to-Zero Spacer Detector Exact Ignition Window `iff`).**
    A positive-cone Return-to-Zero Spacer Detector `(m_trig * phi^2) / (a + m_trig * phi^2 + d_sh * r_sum)`
    remains blocked at or below separatrix `zm ∈ (0, 1)` while residual rail sum `r_sum` exceeds
    `(m_trig * phi^2 * (1 - zm) - a * zm) / (d_sh * zm)`, and ignites strictly above `zm` **iff**
    all monitored rails drain below that exact rational threshold. -/
theorem r31_schmitt_zero_spacer_detector_fires_iff_rails_drained
    (a m_trig phi d_sh r_sum zm : ℝ)
    (ha : 0 < a) (hm : 0 < m_trig) (hphi : 0 < phi) (hd : 0 < d_sh)
    (hr : 0 ≤ r_sum) (hzm0 : 0 < zm) (_hzm1 : zm < 1) :
    ((m_trig * phi ^ 2) / (a + m_trig * phi ^ 2 + d_sh * r_sum) ≤ zm ↔
      (m_trig * phi ^ 2 * (1 - zm) - a * zm) / (d_sh * zm) ≤ r_sum) ∧
    (zm < (m_trig * phi ^ 2) / (a + m_trig * phi ^ 2 + d_sh * r_sum) ↔
      r_sum < (m_trig * phi ^ 2 * (1 - zm) - a * zm) / (d_sh * zm)) := by
  have _ := hphi
  have hden : 0 < a + m_trig * phi ^ 2 + d_sh * r_sum := by positivity
  have hdzm : 0 < d_sh * zm := mul_pos hd hzm0
  constructor
  · rw [div_le_iff₀ hden, div_le_iff₀ hdzm]
    constructor <;> intro h <;> nlinarith
  · rw [lt_div_iff₀ hden, lt_div_iff₀ hdzm]
    constructor <;> intro h <;> nlinarith

/-- **R31_05 (Post-Halt Eternal Loop Quiescence & Master Accumulator Exact Retention — Layer A).**
    On `OneLawHypergraph N`, once all control-phase coordinates `Phase : Fin N → Prop` have cleared
    to `0` (`∀ p, Phase p → z0 p = 0`, every active incoming edge into `Phase` gated by `Phase`) and
    every Master Accumulator coordinate `m` (`Master m`, disjoint from `Phase`) has its non-Master
    incoming write/erase edges gated by `Phase` while `z0` is at its boolean Master self-latch fixed
    point (`∀ m, Master m → ol1Step g gL tau G 0 z0 m = z0 m`), `ol1Iter g gL tau G (fun _ => 0) z0 t`
    holds EVERY `Phase` at `0` AND EVERY `Master` coordinate at `z0 m` for **ALL `t ∈ ℕ`**. -/
theorem r31_self_terminating_halt_latch_freezes_final_mac_accumulator
    {N : ℕ} (G : OneLawHypergraph N) (Phase Master : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau) (z0 : Fin N → ℝ)
    (hPh_gated : ∀ p : Fin N, Phase p → ∀ e ∈ G.incoming p, e.sign ≠ TermSign.zero → ∃ q ∈ e.factors, Phase q)
    (hM_iso : ∀ m : Fin N, Master m → ∀ e ∈ G.incoming m,
      (∀ j ∈ e.factors, Master j) ∨ (∃ q ∈ e.factors, Phase q))
    (hz0_Ph : ∀ p : Fin N, Phase p → z0 p = 0)
    (hz0_M : ∀ m : Fin N, Master m → ol1Step g gL tau G (fun _ => 0) z0 m = z0 m) :
    ∀ t : ℕ,
      (∀ p : Fin N, Phase p → ol1Iter g gL tau G (fun _ => 0) z0 t p = 0) ∧
      (∀ m : Fin N, Master m → ol1Iter g gL tau G (fun _ => 0) z0 t m = z0 m) := by
  intro t
  induction t with
  | zero => exact ⟨hz0_Ph, fun _ _ => rfl⟩
  | succ t ih =>
    set zt := ol1Iter g gL tau G (fun _ => 0) z0 t
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ol1Iter]
      exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) zt p rfl
        (fun e he hs => by
          obtain ⟨q, hq_mem, hq_Ph⟩ := hPh_gated p hp e he hs
          exact ⟨q, hq_mem, ih.1 q hq_Ph⟩)
    · intro m hm
      simp only [ol1Iter]
      have heval_eq : ∀ e ∈ G.incoming m, e.evalProd zt = e.evalProd z0 := by
        intro e he
        rcases hM_iso m hm e he with hallM | ⟨q, hq_mem, hq_Ph⟩
        · exact e.evalProd_congr (fun j hj => ih.2 j (hallM j hj))
        · rw [e.evalProd_eq_zero_of_mem zt hq_mem (ih.1 q hq_Ph),
              e.evalProd_eq_zero_of_mem z0 hq_mem (hz0_Ph q hq_Ph)]
      have hS_eq : G.signedSum zt m = G.signedSum z0 m := by
        unfold OneLawHypergraph.signedSum; congr 1
        exact List.map_congr_left (fun e he => by rw [heval_eq e he])
      have hD_eq : G.denomSum zt m = G.denomSum z0 m := by
        unfold OneLawHypergraph.denomSum; congr 1
        exact List.map_congr_left (fun e he => by rw [heval_eq e he])
      have hstep_eq : ol1Step g gL tau G 0 zt m = ol1Step g gL tau G 0 z0 m := by
        unfold ol1Step ol1Target; rw [hS_eq, hD_eq]
      change ol1Step g gL tau G 0 zt m = z0 m
      rw [hstep_eq]; exact hz0_M m hm

/-- **R31_06 (Iterative Shift-and-Add Loop Exact Integer Multiply-Accumulate Closure).**
    Across arbitrary multiplier width `K : ℕ`, initial accumulator `C0 : ℕ`, multiplicand `A : ℕ`,
    and binary multiplier digits `bits : ℕ → Bool`, the `K`-step iterative shift-and-add loop
    computes `C0 + A * B` identically where `B = ∑ k ∈ Finset.range K, (if bits k then 2 ^ k else 0)`. -/
theorem r31_iterative_shift_and_add_exact_integer_product_invariant
    (A C0 K : ℕ) (bits : ℕ → Bool) :
    shiftAddMacIter A C0 bits K =
      C0 + A * (Finset.range K).sum (fun k => if bits k then 2 ^ k else 0) := by
  induction K with
  | zero => simp [shiftAddMacIter]
  | succ K ih =>
    rw [shiftAddMacIter, ih, Finset.sum_range_succ, Nat.mul_add, Nat.add_assoc]
    by_cases hb : bits K <;> simp [hb]

end Theia.Steering.Part07
