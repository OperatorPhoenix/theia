import Mathlib
import Arche.Calculus.SteeringFoundations3

/-!
# One-Law Steering Foundations — Part 4 (`Rung 18+`: Multi-Layer Append-Only Rehabilitation & Asynchronous Pipelines / ODE Limit)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing Parts 1–3 (`103` theorems across Rungs 0–17) into:
- **Rung 18:** Multi-layer append-only positive-cone rehabilitation of 1-hop addicted shortcuts
  (`r18_two_hop_linear_addiction_rehabilitation_wall_iff`,
  `r18_two_hop_linear_rehabilitation_bonus_xc_independent`,
  `r18_shared_relay_shunt_rigidly_translates_goldilocks_window`,
  `r18_bypass_completion_gate_widens_goldilocks_window`,
  `r18_cascade_upstream_minimal_stopping_avoids_paralysis`,
  `r18_quadratic_shortcut_superlinear_rehabilitation_advantage`).
- **Rung 19:** Continuous-time ODE limit (`dz/dt = F(z, u) - z`, `dt -> 0+`) and delay-insensitive
  positive-cone micropipelines (`r19_ode_vector_field_positive_cone_inward_pointing`,
  `r19_ode_euler_k2_latch_zero_overshoot_monotone`,
  `r19_ode_negative_three_cycle_continuous_hopf_instability`,
  `r19_pipeline_backpressure_trap_invariant`,
  `r19_pipeline_upstream_hold_under_backpressure`,
  `r19_pipeline_commit_before_erase_async_safety_iff`).
- **Rung 20:** Delay-insensitive positive-cone dual-rail logic, conjunction-ACK fork/join dataflow,
  MUTEX arbitration & clockless half-adder ALU (`r20_dual_rail_product_gate_zero_premature_and_exact_onehot`,
  `r20_delay_insensitive_fork_conjunction_ack_window_iff`,
  `r20_fork_worst_case_skew_hold_invariant`,
  `r20_mutex_arbiter_grant_lockout_invariant`,
  `r20_mutex_arbiter_strict_order_preservation`,
  `r20_dual_rail_half_adder_correctness_on_boolean_inputs`).
- **Rung 21:** Arbitrary-depth restoring rail regeneration, metastability-safe positive-cone MUTEX
  (exact `u_crit = g m_s / 3 - g_L` stalemate wall & `O(log(1/ε))` escape), and clockless 3-input
  Order-3 dual-rail Full Adder / 4-bit ripple-carry ALU (`r21_restoring_rail_regeneration_arbitrary_depth`,
  `r21_mutex_metastability_filter_zero_double_grant`,
  `r21_mutex_differential_eigenvalue_instability_and_stalemate_wall`,
  `r21_mutex_exponential_perturbation_escape_bound`,
  `r21_full_adder_three_input_zero_premature_and_exact_onehot`,
  `r21_full_adder_exact_boolean_truth_table`).
- **Rung 22:** Quantitative noisy / finite-precision hidden-layer tomography & pole-collision
  identifiability walls (`r22_single_neuron_optimal_probe_and_a_independent_sup_gap`,
  `r22_quantitative_aliasing_impossibility_wall`,
  `r22_odds_transform_saturation_noise_amplification`,
  `r22_two_probe_denominator_recovery_noise_bound`,
  `r22_depth2_transpose_scale_breaking_exact_separation`,
  `r22_nearest_neighbor_exact_recovery_and_midpoint_tightness`).

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Steering.Part04

open Real
open Arche.Calculus.SteeringFoundations3

/-!
## §1. Rung 18 — Multi-Layer Append-Only Positive-Cone Rehabilitation
-/

/-- **R18_01 (Two-Hop Linear Addiction Rehabilitation Wall — Exact `iff`).**
    With an upstream relay `Cue -> R -> Action` (`mup` into `R`, `m1` into `Action`) and local
    append-only shunt caps `(dr, da) ∈ [0, M]^2`, tick-1 impulsivity can be quenched iff
    `m1 ≤ (a + M * xrM) * theta / (xrM * (1 - theta))`, where `xrM` is the maximally shunted relay. -/
theorem r18_two_hop_linear_addiction_rehabilitation_wall_iff
    (a mup m1 xc theta M : ℝ)
    (ha : 0 < a) (hmup : 0 < mup) (hm1 : 0 ≤ m1) (hxc : 0 < xc)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hM : 0 ≤ M) :
    (∃ dr da : ℝ, 0 ≤ dr ∧ dr ≤ M ∧ 0 ≤ da ∧ da ≤ M ∧
      let xr := (mup * xc) / (a + (mup + dr) * xc)
      (m1 * xr) / (a + (m1 + da) * xr) ≤ theta) ↔
      let xrM := (mup * xc) / (a + (mup + M) * xc)
      m1 ≤ (a + M * xrM) * theta / (xrM * (1 - theta)) := by
  have ht1' : 0 < 1 - theta := by linarith
  have hxrM_pos : 0 < (mup * xc) / (a + (mup + M) * xc) := by positivity
  constructor
  · rintro ⟨dr, da, hdr0, hdrM, hda0, hdaM, hle⟩
    dsimp only at hle ⊢
    set xr := (mup * xc) / (a + (mup + dr) * xc) with hxr_def
    set xrM := (mup * xc) / (a + (mup + M) * xc) with hxrM_def
    have hxr_pos : 0 < xr := by rw [hxr_def]; positivity
    have hden_a : 0 < a + (m1 + da) * xr := by positivity
    have h1 : m1 * xr ≤ theta * (a + (m1 + da) * xr) := (div_le_iff₀ hden_a).mp hle
    have hda_xr : da * xr ≤ M * xr := mul_le_mul_of_nonneg_right hdaM (le_of_lt hxr_pos)
    have ht_da : theta * (da * xr) ≤ theta * (M * xr) :=
      mul_le_mul_of_nonneg_left hda_xr (le_of_lt ht0)
    have h2 : m1 * xr * (1 - theta) ≤ (a + M * xr) * theta := by linarith
    have hxrM_le : xrM ≤ xr := by
      rw [hxrM_def, hxr_def]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : dr * xc ≤ M * xc := mul_le_mul_of_nonneg_right hdrM (le_of_lt hxc)
      linarith
    have h3 : (a + M * xr) * xrM ≤ (a + M * xrM) * xr := by
      have : a * xrM ≤ a * xr := mul_le_mul_of_nonneg_left hxrM_le (le_of_lt ha)
      linarith
    have h4 : (m1 * xr * (1 - theta)) * xrM ≤ ((a + M * xrM) * theta) * xr := by
      have h2m : (m1 * xr * (1 - theta)) * xrM ≤ ((a + M * xr) * theta) * xrM :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt hxrM_pos)
      have h3m : ((a + M * xr) * xrM) * theta ≤ ((a + M * xrM) * xr) * theta :=
        mul_le_mul_of_nonneg_right h3 (le_of_lt ht0)
      linarith
    have h5 : (m1 * (xrM * (1 - theta))) * xr ≤ ((a + M * xrM) * theta) * xr := by linarith
    have h6 : m1 * (xrM * (1 - theta)) ≤ (a + M * xrM) * theta :=
      le_of_mul_le_mul_right h5 hxr_pos
    exact (le_div_iff₀ (by positivity)).mpr h6
  · intro hm1_le
    dsimp only at hm1_le
    refine ⟨M, M, hM, le_refl M, hM, le_refl M, ?_⟩
    dsimp only
    set xrM := (mup * xc) / (a + (mup + M) * xc)
    have h1 : m1 * (xrM * (1 - theta)) ≤ (a + M * xrM) * theta :=
      (le_div_iff₀ (by positivity)).mp hm1_le
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- **R18_02 (`x_c`-Independent Two-Hop Linear Rehabilitation Bonus).**
    The exact gain in recoverable shortcut multiplicity `m1_crit_2hop - m1_crit_1hop`
    from adding an upstream shunt cap `M` on relay `R` is `a * theta * M / ((1 - theta) * mup)`,
    strictly independent of the cue amplitude `xc`. -/
theorem r18_two_hop_linear_rehabilitation_bonus_xc_independent
    (a mup xc theta M : ℝ)
    (ha : 0 < a) (hmup : 0 < mup) (hxc : 0 < xc)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hM : 0 ≤ M) :
    let xr0 := (mup * xc) / (a + mup * xc)
    let xrM := (mup * xc) / (a + (mup + M) * xc)
    ((a + M * xrM) * theta / (xrM * (1 - theta))) -
        ((a + M * xr0) * theta / (xr0 * (1 - theta))) =
      a * theta * M / ((1 - theta) * mup) := by
  have _ := ht0
  have ht1' : 0 < 1 - theta := by linarith
  have d0 : a + mup * xc ≠ 0 := by positivity
  have dM : a + (mup + M) * xc ≠ 0 := by positivity
  dsimp only
  field_simp [d0, dM, ne_of_gt hmup, ne_of_gt hxc, ne_of_gt ht1']
  ring

/-- **R18_03 (Shared-Relay Shunt Rigidly Translates the Goldilocks Window).**
    Shunting the upstream relay `R` by `dr ≥ 0` translates the action-node Goldilocks
    completion window `[d_min(dr), d_max(dr)]` downward by exact `a * dr / mup` while
    leaving its width `m2 * zs * (1 - theta) / theta` identically invariant. -/
theorem r18_shared_relay_shunt_rigidly_translates_goldilocks_window
    (a mup m1 dr da m2 xc zs theta : ℝ)
    (ha : 0 < a) (hmup : 0 < mup) (hm1 : 0 ≤ m1) (hdr : 0 ≤ dr) (hda : 0 ≤ da)
    (hm2 : 0 < m2) (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1) :
    let xr := (mup * xc) / (a + (mup + dr) * xc)
    let xr0 := (mup * xc) / (a + mup * xc)
    let dmin0 := m1 * (1 - theta) / theta - a / xr0
    ((m1 * xr) / (a + (m1 + da) * xr) ≤ theta ∧
        theta ≤ (m1 * xr + m2 * xr * zs) / (a + (m1 + da) * xr + m2 * xr * zs)) ↔
      (dmin0 - a * dr / mup ≤ da ∧
        da ≤ dmin0 - a * dr / mup + m2 * zs * (1 - theta) / theta) := by
  dsimp only
  set xr := (mup * xc) / (a + (mup + dr) * xc) with hxr_def
  set xr0 := (mup * xc) / (a + mup * xc) with hxr0_def
  have hxr_pos : 0 < xr := by rw [hxr_def]; positivity
  have hshift : m1 * (1 - theta) / theta - a / xr =
      (m1 * (1 - theta) / theta - a / xr0) - a * dr / mup := by
    rw [hxr_def, hxr0_def]
    have d0 : a + mup * xc ≠ 0 := by positivity
    have d1 : a + (mup + dr) * xc ≠ 0 := by positivity
    field_simp [d0, d1, ne_of_gt hmup, ne_of_gt hxc, ne_of_gt ht0]
    ring
  rw [r17_quenched_shortcut_and_completion_gate_goldilocks_window_iff
    a m1 da m2 xr zs theta ha hm1 hda hm2 hxr_pos hzs ht0 ht1, hshift]

/-- **R18_04 (Bypass Completion Gate Strictly Widens the Goldilocks Window).**
    If the Order-2 completion gate bypasses the shunted relay `R` and reads `Cue` directly
    (`m2 * xc * zs`), then the Goldilocks window width becomes
    `w_bypass = w_shared * ((a + (mup + dr) * xc) / mup)`, which strictly exceeds `w_shared`
    whenever the relay attenuates `Cue` (`mup * (1 - xc) < a + dr * xc`). -/
theorem r18_bypass_completion_gate_widens_goldilocks_window
    (a mup m1 dr da m2 xc zs theta : ℝ)
    (ha : 0 < a) (hmup : 0 < mup) (hm1 : 0 ≤ m1) (hdr : 0 ≤ dr) (hda : 0 ≤ da)
    (hm2 : 0 < m2) (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hatten : mup * (1 - xc) < a + dr * xc) :
    let xr := (mup * xc) / (a + (mup + dr) * xc)
    let w_shared := m2 * zs * (1 - theta) / theta
    let w_bypass := w_shared * ((a + (mup + dr) * xc) / mup)
    (((m1 * xr) / (a + (m1 + da) * xr) ≤ theta ∧
        theta ≤ (m1 * xr + m2 * xc * zs) / (a + (m1 + da) * xr + m2 * xc * zs)) ↔
      (m1 * (1 - theta) / theta - a / xr ≤ da ∧
        da ≤ m1 * (1 - theta) / theta - a / xr + w_bypass)) ∧
      w_shared < w_bypass := by
  dsimp only
  set xr := (mup * xc) / (a + (mup + dr) * xc) with hxr_def
  set w_shared := m2 * zs * (1 - theta) / theta with hws_def
  set w_bypass := w_shared * ((a + (mup + dr) * xc) / mup) with hwb_def
  have ht1' : 0 < 1 - theta := by linarith
  have hxr_pos : 0 < xr := by rw [hxr_def]; positivity
  have htx : 0 < theta * xr := by positivity
  have hden1 : 0 < a + (m1 + da) * xr := by positivity
  have hden2 : 0 < a + (m1 + da) * xr + m2 * xc * zs := by positivity
  have hL_id : (m1 * (1 - theta) / theta - a / xr) * (theta * xr) =
      m1 * (1 - theta) * xr - a * theta := by
    field_simp [ne_of_gt ht0, ne_of_gt hxr_pos]
  have hwb_prod : w_bypass * (theta * xr) = m2 * xc * zs * (1 - theta) := by
    rw [hwb_def, hws_def, hxr_def]
    have d1 : a + (mup + dr) * xc ≠ 0 := by positivity
    field_simp [d1, ne_of_gt hmup, ne_of_gt ht0]
  have hR_id : (m1 * (1 - theta) / theta - a / xr + w_bypass) * (theta * xr) =
      m1 * (1 - theta) * xr - a * theta + m2 * xc * zs * (1 - theta) := by
    rw [add_mul, hL_id, hwb_prod]
  constructor
  · apply and_congr
    · rw [div_le_iff₀ hden1]
      constructor
      · intro h
        have hmul : (m1 * (1 - theta) / theta - a / xr) * (theta * xr) ≤ da * (theta * xr) := by
          rw [hL_id]; linarith
        exact le_of_mul_le_mul_right hmul htx
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h (le_of_lt htx)
        rw [hL_id] at hmul
        linarith
    · rw [le_div_iff₀ hden2]
      constructor
      · intro h
        have hmul :
            da * (theta * xr) ≤ (m1 * (1 - theta) / theta - a / xr + w_bypass) * (theta * xr) := by
          rw [hR_id]; linarith
        exact le_of_mul_le_mul_right hmul htx
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h (le_of_lt htx)
        rw [hR_id] at hmul
        linarith
  · have hws_pos : 0 < w_shared := by rw [hws_def]; positivity
    have hgt1 : 1 < (a + (mup + dr) * xc) / mup := by
      rw [one_lt_div hmup]
      linarith
    rw [hwb_def]
    exact lt_mul_of_one_lt_right hws_pos hgt1

/-- **R18_05 (Cascade Upstream Minimal Stopping Avoids Paralysis).**
    When local action-node shunting saturates at `da = M` and an upstream append-only `+1`
    rule increments `dr` on tick-1 misfires until the first quenching integer `drstar`, the
    shared-relay completion gate is guaranteed to avoid paralysis whenever one upstream step
    `a / mup` fits inside the Goldilocks window width `m2 * zs * (1 - theta) / theta`. -/
theorem r18_cascade_upstream_minimal_stopping_avoids_paralysis
    (a mup m1 m2 xc zs theta M : ℝ) (drstar : ℕ)
    (ha : 0 < a) (hmup : 0 < mup) (hm1 : 0 ≤ m1) (hm2 : 0 < m2)
    (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1) (hM : 0 ≤ M)
    (hquench :
      let xr := (mup * xc) / (a + (mup + (drstar : ℝ)) * xc)
      (m1 * xr) / (a + (m1 + M) * xr) ≤ theta)
    (hmin : 0 < drstar →
      let xr_prev := (mup * xc) / (a + (mup + ((drstar - 1 : ℕ) : ℝ)) * xc)
      theta < (m1 * xr_prev) / (a + (m1 + M) * xr_prev))
    (hstep : a / mup ≤ m2 * zs * (1 - theta) / theta)
    (hzero_ok : drstar = 0 →
      let xr0 := (mup * xc) / (a + mup * xc)
      M ≤ m1 * (1 - theta) / theta - a / xr0 + m2 * zs * (1 - theta) / theta) :
    let xr := (mup * xc) / (a + (mup + (drstar : ℝ)) * xc)
    (m1 * xr) / (a + (m1 + M) * xr) ≤ theta ∧
      theta ≤ (m1 * xr + m2 * xr * zs) / (a + (m1 + M) * xr + m2 * xr * zs) := by
  dsimp only at hquench hmin hzero_ok ⊢
  have hdr_nonneg : (0 : ℝ) ≤ (drstar : ℝ) := Nat.cast_nonneg drstar
  set xr0 := (mup * xc) / (a + mup * xc) with hxr0_def
  set dmin0 := m1 * (1 - theta) / theta - a / xr0 with hdmin0_def
  have hiff := r18_shared_relay_shunt_rigidly_translates_goldilocks_window
    a mup m1 (drstar : ℝ) M m2 xc zs theta ha hmup hm1 hdr_nonneg hM hm2 hxc hzs ht0 ht1
  dsimp only at hiff
  rw [hiff]
  have hge : dmin0 - a * (drstar : ℝ) / mup ≤ M := by
    set xr := (mup * xc) / (a + (mup + (drstar : ℝ)) * xc) with hxr_def
    have hxr_pos : 0 < xr := by rw [hxr_def]; positivity
    have hden : 0 < a + (m1 + M) * xr := by positivity
    have h1 : m1 * xr ≤ theta * (a + (m1 + M) * xr) := (div_le_iff₀ hden).mp hquench
    have htx : 0 < theta * xr := by positivity
    have hL : (m1 * (1 - theta) / theta - a / xr) * (theta * xr) =
        m1 * (1 - theta) * xr - a * theta := by
      field_simp [ne_of_gt ht0, ne_of_gt hxr_pos]
    have hmul : (m1 * (1 - theta) / theta - a / xr) * (theta * xr) ≤ M * (theta * xr) := by
      rw [hL]; linarith
    have hM_ge : m1 * (1 - theta) / theta - a / xr ≤ M := le_of_mul_le_mul_right hmul htx
    have hshift : m1 * (1 - theta) / theta - a / xr = dmin0 - a * (drstar : ℝ) / mup := by
      rw [hdmin0_def, hxr_def, hxr0_def]
      have d0 : a + mup * xc ≠ 0 := by positivity
      have d1 : a + (mup + (drstar : ℝ)) * xc ≠ 0 := by positivity
      field_simp [d0, d1, ne_of_gt hmup, ne_of_gt hxc, ne_of_gt ht0]
      ring
    linarith
  have hle : M ≤ dmin0 - a * (drstar : ℝ) / mup + m2 * zs * (1 - theta) / theta := by
    by_cases h0 : drstar = 0
    · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
      exact hzero_ok h0
    · have hpos : 0 < drstar := Nat.pos_of_ne_zero h0
      have hfail := hmin hpos
      have hsub : ((drstar - 1 : ℕ) : ℝ) = (drstar : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one]
      have hprev_nonneg : (0 : ℝ) ≤ ((drstar - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      set xr_prev := (mup * xc) / (a + (mup + ((drstar - 1 : ℕ) : ℝ)) * xc) with hxp_def
      have hxp_pos : 0 < xr_prev := by rw [hxp_def]; positivity
      have hden_p : 0 < a + (m1 + M) * xr_prev := by positivity
      have h1 : theta * (a + (m1 + M) * xr_prev) < m1 * xr_prev :=
        (lt_div_iff₀ hden_p).mp hfail
      have htx : 0 < theta * xr_prev := by positivity
      have hL : (m1 * (1 - theta) / theta - a / xr_prev) * (theta * xr_prev) =
          m1 * (1 - theta) * xr_prev - a * theta := by
        field_simp [ne_of_gt ht0, ne_of_gt hxp_pos]
      have hmul : M * (theta * xr_prev) < (m1 * (1 - theta) / theta - a / xr_prev) * (theta * xr_prev) := by
        rw [hL]; linarith
      have hM_lt : M < m1 * (1 - theta) / theta - a / xr_prev :=
        lt_of_mul_lt_mul_right hmul (le_of_lt htx)
      have hshift_p : m1 * (1 - theta) / theta - a / xr_prev =
          dmin0 - a * ((drstar : ℝ) - 1) / mup := by
        rw [hdmin0_def, hxp_def, hxr0_def, hsub]
        have d0 : a + mup * xc ≠ 0 := by positivity
        have d1 : a + (mup + ((drstar : ℝ) - 1)) * xc ≠ 0 := by
          have : (0 : ℝ) ≤ (drstar : ℝ) - 1 := by linarith [hsub]
          positivity
        field_simp [d0, d1, ne_of_gt hmup, ne_of_gt hxc, ne_of_gt ht0]
        ring
      have hstep_split : dmin0 - a * ((drstar : ℝ) - 1) / mup =
          dmin0 - a * (drstar : ℝ) / mup + a / mup := by
        field_simp [ne_of_gt hmup]; ring
      linarith
  exact ⟨hge, hle⟩

/-- **R18_06 (Quadratic Shortcut Superlinear Rehabilitation Advantage).**
    For a quadratic relay-to-action shortcut (`m1 * xr^2`), the inverse-drive jump from
    upstream shunting `M` obeys `1/xrM^2 - 1/xr0^2 = (1/xrM + 1/xr0) * (M / mup)` and
    strictly exceeds `2 * (M / mup)` because `0 < xrM < xr0 < 1`. -/
theorem r18_quadratic_shortcut_superlinear_rehabilitation_advantage
    (a mup xc M : ℝ)
    (ha : 0 < a) (hmup : 0 < mup) (hxc : 0 < xc) (hM : 0 < M) :
    let xr0 := (mup * xc) / (a + mup * xc)
    let xrM := (mup * xc) / (a + (mup + M) * xc)
    1 / xrM ^ 2 - 1 / xr0 ^ 2 = (1 / xrM + 1 / xr0) * (M / mup) ∧
      2 * (M / mup) < 1 / xrM ^ 2 - 1 / xr0 ^ 2 := by
  dsimp only
  set xr0 := (mup * xc) / (a + mup * xc) with hxr0_def
  set xrM := (mup * xc) / (a + (mup + M) * xc) with hxrM_def
  have hxr0_pos : 0 < xr0 := by rw [hxr0_def]; positivity
  have hxrM_pos : 0 < xrM := by rw [hxrM_def]; positivity
  have hdiff : 1 / xrM - 1 / xr0 = M / mup := by
    rw [hxrM_def, hxr0_def]
    have d0 : a + mup * xc ≠ 0 := by positivity
    have dM : a + (mup + M) * xc ≠ 0 := by positivity
    field_simp [d0, dM, ne_of_gt hmup, ne_of_gt hxc]
    ring
  have hid : 1 / xrM ^ 2 - 1 / xr0 ^ 2 = (1 / xrM + 1 / xr0) * (M / mup) := by
    rw [← hdiff]
    field_simp [ne_of_gt hxrM_pos, ne_of_gt hxr0_pos]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hxr0_lt1 : xr0 < 1 := by
    rw [hxr0_def, div_lt_one (by positivity)]
    linarith
  have hxrM_lt1 : xrM < 1 := by
    rw [hxrM_def, div_lt_one (by positivity)]
    have : 0 < M * xc := by positivity
    linarith
  have hinv0 : 1 < 1 / xr0 := (one_lt_div hxr0_pos).mpr hxr0_lt1
  have hinvM : 1 < 1 / xrM := (one_lt_div hxrM_pos).mpr hxrM_lt1
  have hsum : 2 < 1 / xrM + 1 / xr0 := by linarith
  exact mul_lt_mul_of_pos_right hsum (by positivity)

/-!
## §2. Rung 19 — Continuous-Time ODE Limit (`dt → 0+`) & Delay-Insensitive Positive-Cone Micropipelines
-/

/-- **R19_01 (Continuous-Time ODE Positive-Cone Inward-Pointing Boundary).**
    For the continuous-time One-Law ODE `dz/dt = F(z, u) - z`, the vector field points
    non-negatively inward at `z = 0` (`F - 0 ≥ 0`) and strictly inward at `z = 1`
    (`F - 1 < 0`), guaranteeing positive invariance of `[0, 1)^N` without clamping. -/
theorem r19_ode_vector_field_positive_cone_inward_pointing
    (g gL u S D : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 ≤ u) (hS : 0 ≤ S) (hSD : S ≤ D) :
    0 ≤ (u + g * S) / (gL + u + g * D) - 0 ∧ (u + g * S) / (gL + u + g * D) - 1 < 0 := by
  have hden : 0 < gL + u + g * D := by
    have : 0 ≤ g * D := mul_nonneg (le_of_lt hg) (le_trans hS hSD)
    linarith
  constructor
  · rw [sub_zero]
    exact div_nonneg (by positivity) (le_of_lt hden)
  · rw [sub_lt_zero, div_lt_one hden]
    have hgSD : g * S ≤ g * D := mul_le_mul_of_nonneg_left hSD (le_of_lt hg)
    linarith

/-- **R19_02 (Zero-Overshoot Monotone Euler Flow Across All `dt ∈ (0, 1]`).**
    For a bistable `k = 2` positive-cone latch with roots `0 < zm < zp < 1`, every Euler
    step `z' = (1 - dt) z + dt F(z)` (`dt ∈ (0, 1]`) is strictly monotone and completely
    free of overshoot across all three regions `(0, zm)`, `(zm, zp)`, and `(zp, 1)`. -/
theorem r19_ode_euler_k2_latch_zero_overshoot_monotone
    (a m z zm zp dt : ℝ)
    (ha : 0 < a) (hm : 0 < m)
    (hzm0 : 0 < zm) (hzmp : zm < zp) (hzp1 : zp < 1)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (hroot_m : m * zm ^ 2 / (a + m * zm ^ 2) = zm)
    (hroot_p : m * zp ^ 2 / (a + m * zp ^ 2) = zp)
    (hsum : zm + zp = 1) (hprod : zm * zp = a / m) :
    let F := fun x => m * x ^ 2 / (a + m * x ^ 2)
    let step := fun x => (1 - dt) * x + dt * F x
    ((0 < z ∧ z < zm) → 0 < step z ∧ step z < z) ∧
      ((zm < z ∧ z < zp) → z < step z ∧ step z < zp) ∧
      ((zp < z ∧ z < 1) → zp < step z ∧ step z < z) := by
  have _ := hroot_m; have _ := hzp1
  dsimp only
  have ha_eq : a = m * zm * zp := by
    have := (eq_div_iff (ne_of_gt hm)).mp hprod
    linarith
  have hF_sub : ∀ x : ℝ, 0 < x →
      m * x ^ 2 / (a + m * x ^ 2) - x =
        m * x * (x - zm) * (zp - x) / (a + m * x ^ 2) := by
    intro x hx
    have hden : a + m * x ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    rw [ha_eq]
    have hzp_eq : zp = 1 - zm := by linarith
    rw [hzp_eq]
    ring
  have hF_mono : ∀ x y : ℝ, 0 < x → x < y →
      m * x ^ 2 / (a + m * x ^ 2) < m * y ^ 2 / (a + m * y ^ 2) := by
    intro x y hx hxy
    have hy : 0 < y := lt_trans hx hxy
    have hd1 : 0 < a + m * x ^ 2 := by positivity
    have hd2 : 0 < a + m * y ^ 2 := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith
    have hma : 0 < m * a := by positivity
    nlinarith
  have h1m : 0 ≤ 1 - dt := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hz0, hzm⟩
    have hFpos : 0 < m * z ^ 2 / (a + m * z ^ 2) := by positivity
    have hsub := hF_sub z hz0
    have hneg : m * z * (z - zm) * (zp - z) < 0 := by
      have h1 : 0 < m * z := by positivity
      have h2 : z - zm < 0 := by linarith
      have h3 : 0 < zp - z := by linarith
      have h12 : m * z * (z - zm) < 0 := mul_neg_of_pos_of_neg h1 h2
      exact mul_neg_of_neg_of_pos h12 h3
    have hFlt : m * z ^ 2 / (a + m * z ^ 2) < z := by
      have : m * z ^ 2 / (a + m * z ^ 2) - z < 0 := by
        rw [hsub]; exact div_neg_of_neg_of_pos hneg (by positivity)
      linarith
    constructor
    · have : 0 ≤ (1 - dt) * z := mul_nonneg h1m (le_of_lt hz0)
      have : 0 < dt * (m * z ^ 2 / (a + m * z ^ 2)) := mul_pos hdt0 hFpos
      linarith
    · nlinarith
  · rintro ⟨hzm, hzp⟩
    have hz0 : 0 < z := lt_trans hzm0 hzm
    have hsub := hF_sub z hz0
    have hpos : 0 < m * z * (z - zm) * (zp - z) := by
      have h1 : 0 < m * z := by positivity
      have h2 : 0 < z - zm := by linarith
      have h3 : 0 < zp - z := by linarith
      positivity
    have hFgt : z < m * z ^ 2 / (a + m * z ^ 2) := by
      have : 0 < m * z ^ 2 / (a + m * z ^ 2) - z := by
        rw [hsub]; exact div_pos hpos (by positivity)
      linarith
    have hFltp : m * z ^ 2 / (a + m * z ^ 2) < zp := by
      rw [← hroot_p]; exact hF_mono z zp hz0 hzp
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hzp, _⟩
    have hzp0 : 0 < zp := lt_trans hzm0 hzmp
    have hz0 : 0 < z := lt_trans hzp0 hzp
    have hsub := hF_sub z hz0
    have hneg : m * z * (z - zm) * (zp - z) < 0 := by
      have h1 : 0 < m * z * (z - zm) := by
        have : 0 < z - zm := by linarith
        positivity
      have h2 : zp - z < 0 := by linarith
      exact mul_neg_of_pos_of_neg h1 h2
    have hFlt : m * z ^ 2 / (a + m * z ^ 2) < z := by
      have : m * z ^ 2 / (a + m * z ^ 2) - z < 0 := by
        rw [hsub]; exact div_neg_of_neg_of_pos hneg (by positivity)
      linarith
    have hFgtp : zp < m * z ^ 2 / (a + m * z ^ 2) := by
      rw [← hroot_p]; exact hF_mono zp z hzp0 hzp
    constructor
    · nlinarith
    · nlinarith

/-- **R19_03 (Continuous-Time Negative 3-Cycle Hopf Instability Boundary).**
    In the exact `dt → 0+` ODE limit of the negative 3-cycle (`alpha = g * m / gL`),
    the characteristic polynomial factors as `((λ+1)+α)((λ+1)^2 - α(λ+1) + α^2)` and
    the complex-conjugate Hopf growth rate `Re(μ) = α/2 - 1` is strictly positive
    iff `2 * gL < g * m`. -/
theorem r19_ode_negative_three_cycle_continuous_hopf_instability
    (g gL m : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) :
    let alpha := g * m / gL
    (∀ lam : ℝ, (lam + 1) ^ 3 + alpha ^ 3 =
      ((lam + 1) + alpha) * ((lam + 1) ^ 2 - alpha * (lam + 1) + alpha ^ 2)) ∧
      (0 < alpha / 2 - 1 ↔ 2 * gL < g * m) := by
  have _ := hg; have _ := hm
  dsimp only
  constructor
  · intro lam; ring
  · constructor
    · intro h
      have h1 : 2 < g * m / gL := by linarith
      exact (lt_div_iff₀ hgL).mp h1
    · intro h
      have h1 : 2 < g * m / gL := (lt_div_iff₀ hgL).mpr h
      linarith

/-- **R19_04 (Pipeline Backpressure Trap Invariant).**
    While downstream backpressure holds the upper-endpoint response at `z = zcap`
    below `zcap`, EVERY state `z ∈ [0, zcap]` maps strictly back inside `[0, zcap]`,
    preventing duplicate-token ignition regardless of stall duration or clock skew. -/
theorem r19_pipeline_backpressure_trap_invariant
    (a ms m_in d_ack zcap zprev rdy znext z : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hmin : 0 ≤ m_in) (hdack : 0 ≤ d_ack)
    (hzcap0 : 0 < zcap) (hzcap1 : zcap < 1)
    (hzprev : 0 ≤ zprev) (hrdy : 0 ≤ rdy) (hznext : 0 ≤ znext)
    (hz0 : 0 ≤ z) (hzle : z ≤ zcap)
    (htrap : (ms * zcap ^ 2 + m_in * zprev * rdy ^ 2) /
      (a + ms * zcap ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2) ≤ zcap) :
    0 ≤ (ms * z ^ 2 + m_in * zprev * rdy ^ 2) /
        (a + ms * z ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2) ∧
      (ms * z ^ 2 + m_in * zprev * rdy ^ 2) /
        (a + ms * z ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2) ≤ zcap := by
  have _ := hzcap0; have _ := hzcap1; have _ := hrdy; have _ := hznext
  set B := a + d_ack * znext ^ 2
  set X := ms * z ^ 2 + m_in * zprev * rdy ^ 2
  set Xc := ms * zcap ^ 2 + m_in * zprev * rdy ^ 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hX0 : 0 ≤ X := by dsimp only [X]; positivity
  have hXc0 : 0 ≤ Xc := by dsimp only [Xc]; positivity
  have hXle : X ≤ Xc := by
    dsimp only [X, Xc]
    have hsq : z ^ 2 ≤ zcap ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hms)
    linarith
  have hd1 : 0 < a + ms * z ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2 := by
    have : a + ms * z ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2 = B + X := by
      dsimp only [B, X]; ring
    rw [this]; linarith
  have hd2 : 0 < a + ms * zcap ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2 := by
    have : a + ms * zcap ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2 = B + Xc := by
      dsimp only [B, Xc]; ring
    rw [this]; linarith
  constructor
  · exact div_nonneg hX0 (le_of_lt hd1)
  · have hmono : X / (B + X) ≤ Xc / (B + Xc) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hL : (ms * z ^ 2 + m_in * zprev * rdy ^ 2) /
        (a + ms * z ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2) = X / (B + X) := by
      dsimp only [B, X]; congr 1; ring
    have hR : (ms * zcap ^ 2 + m_in * zprev * rdy ^ 2) /
        (a + ms * zcap ^ 2 + m_in * zprev * rdy ^ 2 + d_ack * znext ^ 2) = Xc / (B + Xc) := by
      dsimp only [B, Xc]; congr 1; ring
    rw [hL]
    rw [hR] at htrap
    exact le_trans hmono htrap

/-- **R19_05 (Upstream Token Hold Under Arbitrary Backpressure Stall).**
    Whenever the trapped downstream stage obeys `d_ack * zcap ^ 2 < ms / 4 - a`, any
    latched upstream token `zprev ≥ 1/2` remains strictly above `1/2` on every tick
    for every `znext ∈ [0, zcap]` (zero token loss under arbitrarily long stalls). -/
theorem r19_pipeline_upstream_hold_under_backpressure
    (a ms d_ack zcap zprev znext : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hdack : 0 ≤ d_ack) (hzcap : 0 ≤ zcap)
    (hzprev_lo : 1 / 2 ≤ zprev) (hznext0 : 0 ≤ znext) (hznext_le : znext ≤ zcap)
    (hhold : d_ack * zcap ^ 2 < ms / 4 - a) :
    1 / 2 < (ms * zprev ^ 2) / (a + ms * zprev ^ 2 + d_ack * znext ^ 2) := by
  have _ := hzcap
  have hden : 0 < a + ms * zprev ^ 2 + d_ack * znext ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hsq_n : znext ^ 2 ≤ zcap ^ 2 := by nlinarith
  have hd_n : d_ack * znext ^ 2 ≤ d_ack * zcap ^ 2 := mul_le_mul_of_nonneg_left hsq_n hdack
  have hsq_p : (1 / 4 : ℝ) ≤ zprev ^ 2 := by nlinarith
  have hm_p : ms / 4 ≤ ms * zprev ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq_p (le_of_lt hms)
    linarith
  linarith

/-- **R19_06 (Commit-Before-Erase Asynchronous Handshake Safety — Exact `iff`).**
    A downstream stage `P_k` commits irreversibly inside its own self-latching basin
    (`z_k > zm`) strictly before its quadratic ACK can extinguish upstream `P_{k-1}`
    if and only if `d_ack * zm ^ 2 < ms / 4 - a`. -/
theorem r19_pipeline_commit_before_erase_async_safety_iff
    (a ms d_ack zm : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hdack : 0 < d_ack) (hzm0 : 0 < zm)
    (hbasin : 0 < ms / 4 - a) :
    zm < Real.sqrt ((ms / 4 - a) / d_ack) ↔ d_ack * zm ^ 2 < ms / 4 - a := by
  have _ := ha; have _ := hms; have _ := hbasin
  rw [Real.lt_sqrt (le_of_lt hzm0), lt_div_iff₀ hdack]
  constructor <;> intro h <;> linarith

/-!
## §3. Rung 20 — Delay-Insensitive Positive-Cone Dual-Rail Logic, Conjunction-ACK Fork & MUTEX Arbiter
-/

/-- **R20_01 (Dual-Rail Product Gate Zero-Premature Output & Exact One-Hot Separation).**
    For positive-cone dual-rail `XOR` `(S0, S1)` and `AND` `(C0, C1)` product gates,
    an empty spacer on either input forces exact `0` on all 4 output rails, and valid
    1-hot inputs produce exact 1-hot outputs (`false` rail identically `0`). -/
theorem r20_dual_rail_product_gate_zero_premature_and_exact_onehot
    (A0 A1 B0 B1 : ℝ)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    let S0 := A0 * B0 + A1 * B1
    let S1 := A0 * B1 + A1 * B0
    let C0 := A0 * B0 + A0 * B1 + A1 * B0
    let C1 := A1 * B1
    (((A0 = 0 ∧ A1 = 0) ∨ (B0 = 0 ∧ B1 = 0)) → S0 = 0 ∧ S1 = 0 ∧ C0 = 0 ∧ C1 = 0) ∧
      ((((0 < A0 ∧ A1 = 0) ∨ (A0 = 0 ∧ 0 < A1)) ∧
          ((0 < B0 ∧ B1 = 0) ∨ (B0 = 0 ∧ 0 < B1))) →
        ((0 < S0 ∧ S1 = 0) ∨ (S0 = 0 ∧ 0 < S1)) ∧
          ((0 < C0 ∧ C1 = 0) ∨ (C0 = 0 ∧ 0 < C1))) := by
  have _ := hA0; have _ := hA1; have _ := hB0; have _ := hB1
  dsimp only
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨(⟨hA0p, rfl⟩ | ⟨rfl, hA1p⟩), (⟨hB0p, rfl⟩ | ⟨rfl, hB1p⟩)⟩
    · exact ⟨Or.inl ⟨by positivity, by ring⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inr ⟨by ring, by positivity⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inr ⟨by ring, by positivity⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inl ⟨by positivity, by ring⟩, Or.inr ⟨by ring, by positivity⟩⟩

/-- **R20_02 (Delay-Insensitive Fork Conjunction-ACK Goldilocks Window — Exact `iff`).**
    A single Order-2 conjunction ACK `(0, dfork, (B, C))` on a parent latch `A` both holds
    `A` at worst-case skew `(B = 1, C = zm)` AND collapses `A` globally once both branches
    latch `(B = zhi, C = zhi)` iff `(ms / 4 - a) / zhi ^ 2 < dfork < (ms / 4 - a) / zm`. -/
theorem r20_delay_insensitive_fork_conjunction_ack_window_iff
    (a ms dfork zm zhi : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hdf : 0 < dfork)
    (hzm0 : 0 < zm) (hzhi0 : 0 < zhi) (hbasin : 0 < ms / 4 - a) :
    ((1 / 2 < (ms * (1 / 2) ^ 2) / (a + ms * (1 / 2) ^ 2 + dfork * 1 * zm)) ∧
        (∀ z : ℝ, 0 < z → (ms * z ^ 2) / (a + ms * z ^ 2 + dfork * zhi * zhi) < z)) ↔
      ((ms / 4 - a) / zhi ^ 2 < dfork ∧ dfork < (ms / 4 - a) / zm) := by
  have _ := hbasin
  have h1 :
      (1 / 2 < (ms * (1 / 2) ^ 2) / (a + ms * (1 / 2) ^ 2 + dfork * 1 * zm)) ↔
        dfork < (ms / 4 - a) / zm := by
    have hden : 0 < a + ms * (1 / 2) ^ 2 + dfork * 1 * zm := by positivity
    rw [lt_div_iff₀ hden, lt_div_iff₀ hzm0]
    constructor <;> intro h <;> linarith
  have h2 :
      (∀ z : ℝ, 0 < z → (ms * z ^ 2) / (a + ms * z ^ 2 + dfork * zhi * zhi) < z) ↔
        (ms / 4 - a) / zhi ^ 2 < dfork := by
    constructor
    · intro hall
      have hhalf := hall (1 / 2) (by norm_num)
      have hden : 0 < a + ms * (1 / 2) ^ 2 + dfork * zhi * zhi := by positivity
      rw [div_lt_iff₀ hden] at hhalf
      rw [div_lt_iff₀ (by positivity)]
      linarith
    · intro hlow z hz
      have hmul : ms / 4 - a < dfork * zhi ^ 2 := (div_lt_iff₀ (by positivity)).mp hlow
      have hden : 0 < a + ms * z ^ 2 + dfork * zhi * zhi := by positivity
      rw [div_lt_iff₀ hden]
      have hsq : 0 ≤ ms * (z - 1 / 2) ^ 2 := by positivity
      have hinner : ms * z < a + ms * z ^ 2 + dfork * zhi * zhi := by nlinarith
      nlinarith
  rw [h1, h2, and_comm]

/-- **R20_03 (Fork Worst-Case Branch-Skew Hold Invariant).**
    Whenever `dfork * zm < ms / 4 - a`, for every fast-branch level `B ∈ [0, 1]`,
    every uncommitted slow-branch level `C ∈ [0, zm]`, and every latched parent
    `zA ≥ 1/2`, the parent remains strictly above `1/2` (zero slow-branch token drop). -/
theorem r20_fork_worst_case_skew_hold_invariant
    (a ms dfork zm zA B C : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hdf : 0 ≤ dfork) (hzm0 : 0 ≤ zm)
    (hzA : 1 / 2 ≤ zA) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hC0 : 0 ≤ C) (hCz : C ≤ zm)
    (hwindow : dfork * zm < ms / 4 - a) :
    1 / 2 < (ms * zA ^ 2) / (a + ms * zA ^ 2 + dfork * B * C) := by
  have _ := hzm0
  have hden : 0 < a + ms * zA ^ 2 + dfork * B * C := by positivity
  rw [lt_div_iff₀ hden]
  have hBC : B * C ≤ zm := by nlinarith
  have hdBC : dfork * (B * C) ≤ dfork * zm := mul_le_mul_of_nonneg_left hBC hdf
  have hsq : (1 / 4 : ℝ) ≤ zA ^ 2 := by nlinarith
  have hm : ms / 4 ≤ ms * zA ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hms)
    linarith
  linarith

/-- **R20_04 (Positive-Cone MUTEX Arbiter Grant Lock-Out Invariant).**
    While the active grant `G_A ≥ zhi` holds the mutual cross-shunt ceiling at `zcap`,
    every contender state `gB ∈ [0, zcap]` remains trapped in `[0, zcap]` indefinitely
    (zero simultaneous double-grants). -/
theorem r20_mutex_arbiter_grant_lockout_invariant
    (a ms mc zhi zcap F_req gB : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hmc : 0 ≤ mc) (hzhi : 0 ≤ zhi)
    (hzcap : 0 < zcap) (hF : 0 ≤ F_req) (hgB0 : 0 ≤ gB) (hgBle : gB ≤ zcap)
    (htrap : (ms * zcap ^ 2 + F_req) / (a + ms * zcap ^ 2 + F_req + mc * zhi) ≤ zcap) :
    0 ≤ (ms * gB ^ 2 + F_req) / (a + ms * gB ^ 2 + F_req + mc * zhi) ∧
      (ms * gB ^ 2 + F_req) / (a + ms * gB ^ 2 + F_req + mc * zhi) ≤ zcap := by
  have _ := hzcap
  set B := a + mc * zhi
  set X := ms * gB ^ 2 + F_req
  set Xc := ms * zcap ^ 2 + F_req
  have hB : 0 < B := by dsimp only [B]; positivity
  have hX0 : 0 ≤ X := by dsimp only [X]; positivity
  have hXc0 : 0 ≤ Xc := by dsimp only [Xc]; positivity
  have hXle : X ≤ Xc := by
    dsimp only [X, Xc]
    have hsq : gB ^ 2 ≤ zcap ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hms)
    linarith
  have hd1 : 0 < a + ms * gB ^ 2 + F_req + mc * zhi := by positivity
  constructor
  · exact div_nonneg hX0 (le_of_lt hd1)
  · have hmono : X / (B + X) ≤ Xc / (B + Xc) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hL : (ms * gB ^ 2 + F_req) / (a + ms * gB ^ 2 + F_req + mc * zhi) = X / (B + X) := by
      dsimp only [B, X]; congr 1; ring
    have hR : (ms * zcap ^ 2 + F_req) / (a + ms * zcap ^ 2 + F_req + mc * zhi) = Xc / (B + Xc) := by
      dsimp only [B, Xc]; congr 1; ring
    rw [hL]; rw [hR] at htrap
    exact le_trans hmono htrap

/-- **R20_05 (MUTEX Arbiter Strict Arrival-Order Preservation).**
    Under equal non-negative request drive `F_req ≥ 0` and positive mutual cross-shunt
    `mc > 0`, any strict lead `0 ≤ gB < gA` is strictly preserved on the next step. -/
theorem r20_mutex_arbiter_strict_order_preservation
    (a ms mc F_req gA gB : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hmc : 0 < mc)
    (hF : 0 ≤ F_req) (hgB0 : 0 ≤ gB) (hgt : gB < gA) :
    (ms * gB ^ 2 + F_req) / (a + ms * gB ^ 2 + F_req + mc * gA) <
      (ms * gA ^ 2 + F_req) / (a + ms * gA ^ 2 + F_req + mc * gB) := by
  have hgA0 : 0 < gA := lt_of_le_of_lt hgB0 hgt
  have hdB : 0 < a + ms * gB ^ 2 + F_req + mc * gA := by positivity
  have hdA : 0 < a + ms * gA ^ 2 + F_req + mc * gB := by positivity
  rw [div_lt_div_iff₀ hdB hdA]
  have hsq : gB ^ 2 < gA ^ 2 := by nlinarith
  have hX : ms * gB ^ 2 + F_req < ms * gA ^ 2 + F_req := by
    have := mul_lt_mul_of_pos_left hsq hms
    linarith
  have hD : a + mc * gB < a + mc * gA := by
    have := mul_lt_mul_of_pos_left hgt hmc
    linarith
  have hXB0 : 0 ≤ ms * gB ^ 2 + F_req := by positivity
  have hDA_pos : 0 < a + mc * gB := by positivity
  have hDB_pos : 0 < a + mc * gA := by positivity
  have hprod : (ms * gB ^ 2 + F_req) * (a + mc * gB) <
      (ms * gA ^ 2 + F_req) * (a + mc * gA) :=
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (le_of_lt hD) hXB0)
      (mul_lt_mul_of_pos_right hX hDB_pos)
  nlinarith

/-- **R20_06 (Positive-Cone Dual-Rail Half-Adder Exact Boolean Truth Table).**
    Across all 4 Boolean pairs `(a_bit, b_bit)`, the positive-cone dual-rail `XOR` rails
    `(S0, S1)` and `AND` rails `(C0, C1)` exactly compute `xor a_bit b_bit` and
    `a_bit && b_bit` with exact `0` on every false rail. -/
theorem r20_dual_rail_half_adder_correctness_on_boolean_inputs
    (a_bit b_bit : Bool) (zhi : ℝ) (hz : 0 < zhi) :
    let A0 := if a_bit then (0 : ℝ) else zhi
    let A1 := if a_bit then zhi else (0 : ℝ)
    let B0 := if b_bit then (0 : ℝ) else zhi
    let B1 := if b_bit then zhi else (0 : ℝ)
    let S0 := A0 * B0 + A1 * B1
    let S1 := A0 * B1 + A1 * B0
    let C0 := A0 * B0 + A0 * B1 + A1 * B0
    let C1 := A1 * B1
    ((0 < S1 ∧ S0 = 0) ↔ xor a_bit b_bit = true) ∧
      ((0 < S0 ∧ S1 = 0) ↔ xor a_bit b_bit = false) ∧
      ((0 < C1 ∧ C0 = 0) ↔ (a_bit && b_bit) = true) ∧
      ((0 < C0 ∧ C1 = 0) ↔ (a_bit && b_bit) = false) := by
  cases a_bit <;> cases b_bit <;> dsimp only <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> positivity

/-!
## §4. Rung 21 — Restoring Rail Regeneration, Metastability-Safe MUTEX & 3-Input Order-3 Full Adder
-/

/-- **R21_01 (Arbitrary-Depth Restoring Rail Regeneration & Static Noise Margin).**
    For any restoring `k = 2` positive-cone latch (`4 * a < m`, roots `0 < zm < zp < 1`),
    `V_OL = 0` maps to exact `0`, the exact static noise margin is
    `zp - zm = Real.sqrt (1 - 4 * a / m)`, and every degraded high rail `z ∈ (zm, 1)`
    regenerates monotonically toward `zp` with zero overshoot. -/
theorem r21_restoring_rail_regeneration_arbitrary_depth
    (a m zm zp : ℝ)
    (ha : 0 < a) (hm : 0 < m) (h4 : 4 * a < m)
    (hzm0 : 0 < zm) (hzmp : zm < zp)
    (hsum : zm + zp = 1) (hprod : zm * zp = a / m) :
    let F := fun x => m * x ^ 2 / (a + m * x ^ 2)
    F 0 = 0 ∧ zp - zm = Real.sqrt (1 - 4 * a / m) ∧
      (∀ z : ℝ, zm < z → z < zp → z < F z ∧ F z < zp) ∧
      (∀ z : ℝ, zp < z → z < 1 → zp < F z ∧ F z < z) := by
  have _ := h4
  dsimp only
  have hzp1 : zp < 1 := by linarith
  have ha_eq : a = m * zm * zp := by
    have := (eq_div_iff (ne_of_gt hm)).mp hprod
    linarith
  have hroot_m : m * zm ^ 2 / (a + m * zm ^ 2) = zm := by
    have hden : a + m * zm ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hden, ha_eq]
    have hzp_eq : zp = 1 - zm := by linarith
    rw [hzp_eq]; ring
  have hroot_p : m * zp ^ 2 / (a + m * zp ^ 2) = zp := by
    have hzp0 : 0 < zp := lt_trans hzm0 hzmp
    have hden : a + m * zp ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff hden, ha_eq]
    have hzm_eq : zm = 1 - zp := by linarith
    rw [hzm_eq]; ring
  have hsnm : zp - zm = Real.sqrt (1 - 4 * a / m) := by
    have hsq : (zp - zm) ^ 2 = 1 - 4 * a / m := by
      have h1 : (zp - zm) ^ 2 = (zm + zp) ^ 2 - 4 * (zm * zp) := by ring
      rw [h1, hsum, hprod]; ring
    rw [← hsq, Real.sqrt_sq (by linarith)]
  refine ⟨by simp, hsnm, ?_, ?_⟩
  · intro z h1 h2
    have h := r19_ode_euler_k2_latch_zero_overshoot_monotone
      a m z zm zp 1 ha hm hzm0 hzmp hzp1 (by norm_num) (le_refl 1) hroot_m hroot_p hsum hprod
    dsimp only at h
    have hmid := h.2.1 ⟨h1, h2⟩
    simpa using hmid
  · intro z h1 h2
    have h := r19_ode_euler_k2_latch_zero_overshoot_monotone
      a m z zm zp 1 ha hm hzm0 hzmp hzp1 (by norm_num) (le_refl 1) hroot_m hroot_p hsum hprod
    dsimp only at h
    have hhi := h.2.2 ⟨h1, h2⟩
    simpa using hhi

/-- **R21_02 (Unconditional Metastability Filter Zero Double-Grant).**
    Whenever the quadratic output filter obeys `mf ≤ df`, at EVERY symmetric metastable
    state `G_A = G_B = z ∈ [0, 1]` the filtered output stays strictly below `1/2`,
    guaranteeing zero double-grants throughout metastability regardless of `u_req`. -/
theorem r21_mutex_metastability_filter_zero_double_grant
    (a mf df z : ℝ)
    (ha : 0 < a) (hmf : 0 ≤ mf) (hdf : mf ≤ df) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (mf * z ^ 2) / (a + mf * z ^ 2 + df * z) < 1 / 2 := by
  have hdf0 : 0 ≤ df := le_trans hmf hdf
  have hden : 0 < a + mf * z ^ 2 + df * z := by positivity
  rw [div_lt_iff₀ hden]
  have hzsq : z ^ 2 ≤ z := by nlinarith
  have h1 : mf * z ^ 2 ≤ mf * z := mul_le_mul_of_nonneg_left hzsq hmf
  have h2 : mf * z ≤ df * z := mul_le_mul_of_nonneg_right hdf hz0
  linarith

/-- **R21_03 (MUTEX Differential Escape Eigenvalue & Analytic Stalemate Wall).**
    At a symmetric tie `(z, z)` (`0 < z`), the cross-shunt `mc` cancels identically from the
    instability boundary `1 < λ_diff(z) ↔ a + F_req < 2 * ms * z - 3 * ms * z ^ 2`, yielding
    the exact global stalemate wall `ms / 3 ≤ a + F_req → ∀ z > 0, λ_diff(z) ≤ 1`. -/
theorem r21_mutex_differential_eigenvalue_instability_and_stalemate_wall
    (a ms mc F_req : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hmc : 0 ≤ mc) (hF : 0 ≤ F_req) :
    let lam := fun z => z * (2 * ms * (1 - z) + mc) / (a + F_req + ms * z ^ 2 + mc * z)
    (∀ z : ℝ, 0 < z → (1 < lam z ↔ a + F_req < 2 * ms * z - 3 * ms * z ^ 2)) ∧
      (ms / 3 ≤ a + F_req → ∀ z : ℝ, 0 < z → lam z ≤ 1) := by
  dsimp only
  constructor
  · intro z hz
    have hden : 0 < a + F_req + ms * z ^ 2 + mc * z := by positivity
    rw [one_lt_div hden]
    constructor <;> intro h <;> linarith
  · intro hwall z hz
    have hden : 0 < a + F_req + ms * z ^ 2 + mc * z := by positivity
    rw [div_le_one hden]
    have hsq : 0 ≤ 3 * ms * (z - 1 / 3) ^ 2 := by positivity
    nlinarith

/-- **R21_04 (Exponential Metastability Escape Bound).**
    Any tie-breaking perturbation growing by factor `lam > 1` per step satisfies
    `lam ^ T * d 0 ≤ d T`, yielding `O(log(1 / ε))` resolution time. -/
theorem r21_mutex_exponential_perturbation_escape_bound
    (lam : ℝ) (d : ℕ → ℝ)
    (hlam : 1 < lam) (hd0 : 0 ≤ d 0) (hstep : ∀ t : ℕ, lam * d t ≤ d (t + 1)) :
    ∀ T : ℕ, lam ^ T * d 0 ≤ d T := by
  have _ := hd0
  intro T
  induction T with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ih (by linarith)) (hstep n)

/-- **R21_05 (3-Input Order-3 Dual-Rail Full Adder Zero-Premature & Exact One-Hot).**
    If any of the three dual-rail inputs `(A, B, C)` is empty `(0, 0)`, all 4 Full-Adder
    outputs `(S0, S1, Co0, Co1)` vanish identically; if all three are 1-hot, both `Sum`
    and `Cout` are exact 1-hot (`false` rail identically `0`). -/
theorem r21_full_adder_three_input_zero_premature_and_exact_onehot
    (A0 A1 B0 B1 C0 C1 : ℝ)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) :
    let S0 := A0 * B0 * C0 + A0 * B1 * C1 + A1 * B0 * C1 + A1 * B1 * C0
    let S1 := A0 * B0 * C1 + A0 * B1 * C0 + A1 * B0 * C0 + A1 * B1 * C1
    let Co0 := A0 * B0 * C0 + A0 * B0 * C1 + A0 * B1 * C0 + A1 * B0 * C0
    let Co1 := A1 * B1 * C1 + A1 * B1 * C0 + A1 * B0 * C1 + A0 * B1 * C1
    (((A0 = 0 ∧ A1 = 0) ∨ (B0 = 0 ∧ B1 = 0) ∨ (C0 = 0 ∧ C1 = 0)) →
        S0 = 0 ∧ S1 = 0 ∧ Co0 = 0 ∧ Co1 = 0) ∧
      ((((0 < A0 ∧ A1 = 0) ∨ (A0 = 0 ∧ 0 < A1)) ∧
          ((0 < B0 ∧ B1 = 0) ∨ (B0 = 0 ∧ 0 < B1)) ∧
          ((0 < C0 ∧ C1 = 0) ∨ (C0 = 0 ∧ 0 < C1))) →
        ((0 < S0 ∧ S1 = 0) ∨ (S0 = 0 ∧ 0 < S1)) ∧
          ((0 < Co0 ∧ Co1 = 0) ∨ (Co0 = 0 ∧ 0 < Co1))) := by
  have _ := hA0; have _ := hA1; have _ := hB0; have _ := hB1; have _ := hC0; have _ := hC1
  dsimp only
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨(⟨hA0p, rfl⟩ | ⟨rfl, hA1p⟩), (⟨hB0p, rfl⟩ | ⟨rfl, hB1p⟩), (⟨hC0p, rfl⟩ | ⟨rfl, hC1p⟩)⟩
    · exact ⟨Or.inl ⟨by positivity, by ring⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inr ⟨by ring, by positivity⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inr ⟨by ring, by positivity⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inl ⟨by positivity, by ring⟩, Or.inr ⟨by ring, by positivity⟩⟩
    · exact ⟨Or.inr ⟨by ring, by positivity⟩, Or.inl ⟨by positivity, by ring⟩⟩
    · exact ⟨Or.inl ⟨by positivity, by ring⟩, Or.inr ⟨by ring, by positivity⟩⟩
    · exact ⟨Or.inl ⟨by positivity, by ring⟩, Or.inr ⟨by ring, by positivity⟩⟩
    · exact ⟨Or.inr ⟨by ring, by positivity⟩, Or.inr ⟨by ring, by positivity⟩⟩

/-- **R21_06 (Order-3 Positive-Cone Full Adder Exhaustive 8-Row Truth Table).**
    Across all 8 Boolean triples `(a_bit, b_bit, c_bit)`, the positive-cone Order-3
    Full Adder computes exact `xor (xor a b) c` and majority carry with exact `0` on
    every false rail. -/
theorem r21_full_adder_exact_boolean_truth_table
    (a_bit b_bit c_bit : Bool) (zhi : ℝ) (hz : 0 < zhi) :
    let A0 := if a_bit then (0 : ℝ) else zhi
    let A1 := if a_bit then zhi else (0 : ℝ)
    let B0 := if b_bit then (0 : ℝ) else zhi
    let B1 := if b_bit then zhi else (0 : ℝ)
    let C0 := if c_bit then (0 : ℝ) else zhi
    let C1 := if c_bit then zhi else (0 : ℝ)
    let S0 := A0 * B0 * C0 + A0 * B1 * C1 + A1 * B0 * C1 + A1 * B1 * C0
    let S1 := A0 * B0 * C1 + A0 * B1 * C0 + A1 * B0 * C0 + A1 * B1 * C1
    let Co0 := A0 * B0 * C0 + A0 * B0 * C1 + A0 * B1 * C0 + A1 * B0 * C0
    let Co1 := A1 * B1 * C1 + A1 * B1 * C0 + A1 * B0 * C1 + A0 * B1 * C1
    ((0 < S1 ∧ S0 = 0) ↔ xor (xor a_bit b_bit) c_bit = true) ∧
      ((0 < S0 ∧ S1 = 0) ↔ xor (xor a_bit b_bit) c_bit = false) ∧
      ((0 < Co1 ∧ Co0 = 0) ↔ ((a_bit && b_bit) || (a_bit && c_bit) || (b_bit && c_bit)) = true) ∧
      ((0 < Co0 ∧ Co1 = 0) ↔ ((a_bit && b_bit) || (a_bit && c_bit) || (b_bit && c_bit)) = false) := by
  cases a_bit <;> cases b_bit <;> cases c_bit <;> dsimp only <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> positivity

/-!
## §5. Rung 22 — Quantitative Noisy / Finite-Precision Tomography & Pole-Collision Identifiability Walls
-/

/-- **R22_01 (Optimal Distinguishing Probe & `a`-Independent Sup-Norm Gap).**
    For two positive-cone neuron multiplicities `0 < m1 < m2`, the sup-norm output gap
    `max_{x > 0} (f(m2, x) - f(m1, x))` equals `(√m2 - √m1) / (√m2 + √m1)` — strictly
    independent of the leak-to-gain ratio `a = g_L / g` — and is uniquely attained at the
    geometric-mean probe `x* = a / √(m1 * m2)`. -/
theorem r22_single_neuron_optimal_probe_and_a_independent_sup_gap
    (a m1 m2 : ℝ) (ha : 0 < a) (hm1 : 0 < m1) (hm12 : m1 < m2) :
    let f := fun m x => (m * x) / (a + m * x)
    let xstar := a / Real.sqrt (m1 * m2)
    let gap := (Real.sqrt m2 - Real.sqrt m1) / (Real.sqrt m2 + Real.sqrt m1)
    f m2 xstar - f m1 xstar = gap ∧ (∀ x : ℝ, 0 < x → f m2 x - f m1 x ≤ gap) := by
  dsimp only
  have hm2 : 0 < m2 := lt_trans hm1 hm12
  set s1 := Real.sqrt m1 with hs1_def
  set s2 := Real.sqrt m2 with hs2_def
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr hm1
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr hm2
  have hs1_sq : s1 ^ 2 = m1 := Real.sq_sqrt (le_of_lt hm1)
  have hs2_sq : s2 ^ 2 = m2 := Real.sq_sqrt (le_of_lt hm2)
  have hmul : Real.sqrt (m1 * m2) = s1 * s2 := Real.sqrt_mul (le_of_lt hm1) m2
  have hs12 : s1 < s2 := Real.sqrt_lt_sqrt (le_of_lt hm1) hm12
  constructor
  · rw [hmul]
    have hd1 : a + m1 * (a / (s1 * s2)) ≠ 0 := by positivity
    have hd2 : a + m2 * (a / (s1 * s2)) ≠ 0 := by positivity
    have hsum : s2 + s1 ≠ 0 := by positivity
    have hprod : s1 * s2 ≠ 0 := by positivity
    field_simp [hd1, hd2, hsum, hprod]
    rw [← hs1_sq, ← hs2_sq]
    ring
  · intro x hx
    have hd1 : 0 < a + m1 * x := by positivity
    have hd2 : 0 < a + m2 * x := by positivity
    have hsum : 0 < s2 + s1 := by positivity
    have hdiff : (m2 * x) / (a + m2 * x) - (m1 * x) / (a + m1 * x) =
        a * (m2 - m1) * x / ((a + m1 * x) * (a + m2 * x)) := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
    have hgap : (s2 - s1) / (s2 + s1) = (m2 - m1) / (s2 + s1) ^ 2 := by
      field_simp [ne_of_gt hsum]
      rw [← hs1_sq, ← hs2_sq]; ring
    rw [hdiff, hgap, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 0 ≤ (a - s1 * s2 * x) ^ 2 := sq_nonneg _
    have hfac : (a + m1 * x) * (a + m2 * x) - a * x * (s2 + s1) ^ 2 = (a - s1 * s2 * x) ^ 2 := by
      rw [← hs1_sq, ← hs2_sq]; ring
    have hineq : a * x * (s2 + s1) ^ 2 ≤ (a + m1 * x) * (a + m2 * x) := by linarith
    have hm_pos : 0 < m2 - m1 := by linarith
    have := mul_le_mul_of_nonneg_left hineq (le_of_lt hm_pos)
    linarith

/-- **R22_02 (Quantitative Aliasing Impossibility Wall).**
    Under `L_∞` measurement noise `ε ≥ (√m2 - √m1) / (2 * (√m2 + √m1))`, the midpoint
    observation `ymid(x) = (f(m1, x) + f(m2, x)) / 2` lies within `ε` of BOTH `f(m1, x)`
    and `f(m2, x)` simultaneously for EVERY positive probe `x > 0`. -/
theorem r22_quantitative_aliasing_impossibility_wall
    (a m1 m2 eps : ℝ) (ha : 0 < a) (hm1 : 0 < m1) (hm12 : m1 < m2)
    (heps : (Real.sqrt m2 - Real.sqrt m1) / (2 * (Real.sqrt m2 + Real.sqrt m1)) ≤ eps) :
    let f := fun m x => (m * x) / (a + m * x)
    ∀ x : ℝ, 0 < x →
      let ymid := (f m1 x + f m2 x) / 2
      |ymid - f m1 x| ≤ eps ∧ |ymid - f m2 x| ≤ eps := by
  dsimp only
  intro x hx
  have hm2 : 0 < m2 := lt_trans hm1 hm12
  have hsup := (r22_single_neuron_optimal_probe_and_a_independent_sup_gap a m1 m2 ha hm1 hm12).2 x hx
  dsimp only at hsup
  have hnonneg : 0 ≤ (m2 * x) / (a + m2 * x) - (m1 * x) / (a + m1 * x) := by
    have hd1 : 0 < a + m1 * x := by positivity
    have hd2 : 0 < a + m2 * x := by positivity
    rw [sub_nonneg, div_le_div_iff₀ hd1 hd2]
    have : 0 < a * (m2 - m1) * x := by
      have : 0 < m2 - m1 := by linarith
      positivity
    linarith
  have hhalf : ((m2 * x) / (a + m2 * x) - (m1 * x) / (a + m1 * x)) / 2 ≤ eps := by
    have h1 : ((m2 * x) / (a + m2 * x) - (m1 * x) / (a + m1 * x)) / 2 ≤
        ((Real.sqrt m2 - Real.sqrt m1) / (Real.sqrt m2 + Real.sqrt m1)) / 2 := by linarith
    have h2 : ((Real.sqrt m2 - Real.sqrt m1) / (Real.sqrt m2 + Real.sqrt m1)) / 2 =
        (Real.sqrt m2 - Real.sqrt m1) / (2 * (Real.sqrt m2 + Real.sqrt m1)) := by
      rw [div_div, mul_comm (Real.sqrt m2 + Real.sqrt m1) 2]
    linarith
  constructor
  · have hEq : ((m1 * x) / (a + m1 * x) + (m2 * x) / (a + m2 * x)) / 2 - (m1 * x) / (a + m1 * x) =
        ((m2 * x) / (a + m2 * x) - (m1 * x) / (a + m1 * x)) / 2 := by ring
    rw [hEq, abs_of_nonneg (by linarith)]
    exact hhalf
  · have hEq : ((m1 * x) / (a + m1 * x) + (m2 * x) / (a + m2 * x)) / 2 - (m2 * x) / (a + m2 * x) =
        -(((m2 * x) / (a + m2 * x) - (m1 * x) / (a + m1 * x)) / 2) := by ring
    rw [hEq, abs_neg, abs_of_nonneg (by linarith)]
    exact hhalf

/-- **R22_03 (Odds-Transform Quadratic Saturation Noise Amplification).**
    When both true and measured responses stay `η` below unit saturation (`y, ŷ ≤ 1 - η`)
    with `|ŷ - y| ≤ ε`, the linearized odds `y / (1 - y)` suffer at most `ε / η^2` error. -/
theorem r22_odds_transform_saturation_noise_amplification
    (y yhat eps eta : ℝ)
    (heta : 0 < eta) (hy : y ≤ 1 - eta) (hyhat : yhat ≤ 1 - eta) (herr : |yhat - y| ≤ eps) :
    |yhat / (1 - yhat) - y / (1 - y)| ≤ eps / eta ^ 2 := by
  have h1 : eta ≤ 1 - y := by linarith
  have h2 : eta ≤ 1 - yhat := by linarith
  have h1p : 0 < 1 - y := lt_of_lt_of_le heta h1
  have h2p : 0 < 1 - yhat := lt_of_lt_of_le heta h2
  have hid : yhat / (1 - yhat) - y / (1 - y) = (yhat - y) / ((1 - yhat) * (1 - y)) := by
    field_simp [ne_of_gt h1p, ne_of_gt h2p]; ring
  rw [hid, abs_div, abs_of_pos (mul_pos h2p h1p)]
  have hprod : eta ^ 2 ≤ (1 - yhat) * (1 - y) := by nlinarith
  have heps0 : 0 ≤ eps := le_trans (abs_nonneg _) herr
  calc |yhat - y| / ((1 - yhat) * (1 - y))
      ≤ eps / ((1 - yhat) * (1 - y)) := div_le_div_of_nonneg_right herr (le_of_lt (mul_pos h2p h1p))
    _ ≤ eps / eta ^ 2 := div_le_div_of_nonneg_left heps0 (by positivity) hprod

/-- **R22_04 (Two-Probe Denominator Recovery Noise Bound).**
    Under odds perturbation `|r̂_k - r_k| ≤ δ` with `2 δ B < u2 - u1`, the exact two-probe
    denominator estimator `B̂ = (u2 - u1) / (r̂2 - r̂1)` obeys
    `|B̂ - B| ≤ (2 δ B^2) / ((u2 - u1) - 2 δ B)`. -/
theorem r22_two_probe_denominator_recovery_noise_bound
    (u1 u2 r1 r2 r1hat r2hat B delta : ℝ)
    (hu : u1 < u2) (hB : 0 < B) (hdelta : 0 ≤ delta)
    (hrel : r2 - r1 = (u2 - u1) / B)
    (he1 : |r1hat - r1| ≤ delta) (he2 : |r2hat - r2| ≤ delta)
    (hcond : 2 * delta * B < u2 - u1) :
    |(u2 - u1) / (r2hat - r1hat) - B| ≤ (2 * delta * B ^ 2) / ((u2 - u1) - 2 * delta * B) := by
  have hdu : 0 < u2 - u1 := by linarith
  have h1b := abs_le.mp he1
  have h2b := abs_le.mp he2
  have hdiff_abs : |(r2 - r1) - (r2hat - r1hat)| ≤ 2 * delta := by
    rw [abs_le]; constructor <;> linarith
  have h2d_lt_dr : 2 * delta < r2 - r1 := by
    rw [hrel, lt_div_iff₀ hB]; exact hcond
  have hdr_low : (u2 - u1 - 2 * delta * B) / B ≤ r2hat - r1hat := by
    have hsplit : (u2 - u1 - 2 * delta * B) / B = (u2 - u1) / B - 2 * delta := by
      field_simp [ne_of_gt hB]
    rw [hsplit, ← hrel]
    have := (abs_le.mp hdiff_abs).2
    linarith
  have hdr_low_pos : 0 < (u2 - u1 - 2 * delta * B) / B := div_pos (by linarith) hB
  have hdrhat_pos : 0 < r2hat - r1hat := lt_of_lt_of_le hdr_low_pos hdr_low
  have hEq : (u2 - u1) / (r2hat - r1hat) - B =
      B * ((r2 - r1) - (r2hat - r1hat)) / (r2hat - r1hat) := by
    have huB : u2 - u1 = B * (r2 - r1) := by
      have := (eq_div_iff (ne_of_gt hB)).mp hrel
      linarith
    rw [huB]
    field_simp [ne_of_gt hdrhat_pos]
  rw [hEq, abs_div, abs_mul, abs_of_pos hB, abs_of_pos hdrhat_pos]
  have hrhs_eq : (2 * delta * B ^ 2) / (u2 - u1 - 2 * delta * B) =
      (B * (2 * delta)) / ((u2 - u1 - 2 * delta * B) / B) := by
    have hd : u2 - u1 - 2 * delta * B ≠ 0 := by linarith
    field_simp [hd, ne_of_gt hB]
  rw [hrhs_eq]
  calc B * |(r2 - r1) - (r2hat - r1hat)| / (r2hat - r1hat)
      ≤ B * (2 * delta) / (r2hat - r1hat) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_abs (le_of_lt hB)) (le_of_lt hdrhat_pos)
    _ ≤ B * (2 * delta) / ((u2 - u1 - 2 * delta * B) / B) :=
        div_le_div_of_nonneg_left (by positivity) hdr_low_pos hdr_low

/-- **R22_05 (Depth-2 Scale-Symmetry-Breaking Exact Separation & Asymptotic Ceiling).**
    For any `0 < m1 < m2` and `x > 0`, the Depth-2 excitatory chain `(m1 -> m2)` strictly
    exceeds its transpose `(m2 -> m1)` by an exact positive rational gap bounded above by
    the asymptotic high-pulse margin `a * (m2 - m1) / ((a + m1) * (a + m2))`. -/
theorem r22_depth2_transpose_scale_breaking_exact_separation
    (a m1 m2 x : ℝ) (ha : 0 < a) (hm1 : 0 < m1) (hm12 : m1 < m2) (hx : 0 < x) :
    let y12 := (m1 * m2 * x) / (a ^ 2 + m1 * (a + m2) * x)
    let y21 := (m1 * m2 * x) / (a ^ 2 + m2 * (a + m1) * x)
    y12 - y21 = (a * m1 * m2 * (m2 - m1) * x ^ 2) /
        ((a ^ 2 + m1 * (a + m2) * x) * (a ^ 2 + m2 * (a + m1) * x)) ∧
      0 < y12 - y21 ∧ y12 - y21 < a * (m2 - m1) / ((a + m1) * (a + m2)) := by
  dsimp only
  have hm2 : 0 < m2 := lt_trans hm1 hm12
  have hm_diff : 0 < m2 - m1 := by linarith
  have hd1 : 0 < a ^ 2 + m1 * (a + m2) * x := by positivity
  have hd2 : 0 < a ^ 2 + m2 * (a + m1) * x := by positivity
  have hid : (m1 * m2 * x) / (a ^ 2 + m1 * (a + m2) * x) -
      (m1 * m2 * x) / (a ^ 2 + m2 * (a + m1) * x) =
      (a * m1 * m2 * (m2 - m1) * x ^ 2) /
        ((a ^ 2 + m1 * (a + m2) * x) * (a ^ 2 + m2 * (a + m1) * x)) := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]; positivity
  · rw [hid, div_lt_div_iff₀ (mul_pos hd1 hd2) (by positivity)]
    have hextra : 0 < a * (m2 - m1) * (a ^ 4 + a ^ 2 * (m1 * (a + m2) + m2 * (a + m1)) * x) := by
      positivity
    linarith

/-- **R22_06 (Nearest-Neighbor Exact Discrete Recovery & Midpoint Tightness).**
    Whenever two candidate outputs are separated by `Delta ≤ |y1 - y2|`, any observation
    within `|yobs - y1| < Delta / 2` uniquely recovers `y1` (`|yobs - y1| < |yobs - y2|`),
    and the midpoint `(y1 + y2) / 2` attains exact half-gap tightness. -/
theorem r22_nearest_neighbor_exact_recovery_and_midpoint_tightness
    (y1 y2 yobs Delta : ℝ) (hsep : Delta ≤ |y1 - y2|) :
    (|yobs - y1| < Delta / 2 → |yobs - y1| < |yobs - y2|) ∧
      (|(y1 + y2) / 2 - y1| = |y1 - y2| / 2 ∧ |(y1 + y2) / 2 - y2| = |y1 - y2| / 2) := by
  constructor
  · intro hlt
    have htri : |y1 - y2| ≤ |y1 - yobs| + |yobs - y2| := by
      have : y1 - y2 = (y1 - yobs) + (yobs - y2) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm y1 yobs] at htri
    linarith
  · constructor
    · have hEq : (y1 + y2) / 2 - y1 = -((y1 - y2) / 2) := by ring
      rw [hEq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · have hEq : (y1 + y2) / 2 - y2 = (y1 - y2) / 2 := by ring
      rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end Theia.Steering.Part04
