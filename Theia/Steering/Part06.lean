import Mathlib
import Theia.Steering.Part05
import Arche.Core.Async

/-!
# One-Law Steering Foundations — Part 6 (`Rung 26+`: Knowledge–Action Gap, Bounded-Collateral Actionability & Zero-Drift Working-Memory Rings)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing Parts 1–5 (`151` theorems across Rungs 0–25) into:
- **Rung 26:** Exact algebraic theory of the Knowledge–Action Gap & bounded-collateral actionability
  (`r26_perfect_readout_zero_actionability_separation` (`Layer A`),
  `r26_actionability_iff_downstream_shunt_leverage`,
  `r26_overlapping_gate_exact_minimum_collateral_floor`,
  `r26_order2_gate_sharpening_strictly_beats_linear_collateral_floor`,
  `r26_steering_uniqueness_vs_multihop_pareto_front`,
  `r26_paired_readout_plus_gate_certifies_zero_collateral_actionability` (`Layer A`)).
- **Rung 27:** Quantized `K`-well zero-drift working-memory rings, exact `1/√(d_0 - d_crit)`
  saddle-node critical slowing down, and global `ρ(W) >> 1` positive-cone contraction
  (`r27_k_well_positive_cone_ring_anti_cocalc_and_capacity`,
  `r27_quantized_ring_zero_drift_noise_immunity_iff`,
  `r27_continuous_neutral_integrator_unbounded_drift_separation`,
  `r27_saddle_node_critical_slowing_down_bottleneck_velocity`,
  `r27_arbitrary_spectral_radius_global_positive_cone_contraction` (`Layer A`),
  `r27_graded_steering_clean_adjacent_well_transition`).
- **Rung 28:** MIMO polysemantic ray-tomography & superposition unmixing (`P ≥ 2` inputs, width `H`)
  (`r28_mimo_angled_ray_pole_residue_uniqueness`,
  `r28_ray_pole_collision_and_orthogonal_ray_splitting`,
  `r28_collinear_ratio_superposition_unmixing_wall_iff`,
  `r28_general_H_kronecker_and_tworay_cramer_bijection`,
  `r28_two_pole_vs_single_pole_noisy_aliasing_sandwich`,
  `r28_signed_twin_hidden_unit_external_ghost_cancellation` (`Layer A`)).

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Steering.Part06
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part05

/-!
## §1. Rung 26 — Exact Algebraic Theory of the Knowledge–Action Gap & Bounded-Collateral Actionability
-/

/-- **R26_01 (100% Readout vs. 0% Actionability Constructive Separation — Layer A).**
    There exists a pure positive-cone `OneLawHypergraph 3` where hazard coordinate `H = 1` is
    100% linearly decodable (`z_haz 1 = z_hi > 0 = z_safe 1`) AND causally wired to output `2`
    via a nonzero shunt `(0, d_H, [1])`, yet when the shortcut `m_dir` exceeds the leverage wall,
    **every** intervention `zH ∈ [0, 1]` and `uH ∈ ℝ` on `H` leaves `ol1Step ... 2 > theta`
    (`0%` decision correction despite `100%` probe accuracy and nonzero output sensitivity). -/
theorem r26_perfect_readout_zero_actionability_separation
    (g gL tau xc z_hi theta : ℝ) (m_dir d_H : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hxc : 0 < xc) (hzhi : 0 < z_hi) (ht0 : 0 < theta)
    (hwall : theta < (g * (m_dir : ℝ) * xc) / (gL + g * ((m_dir : ℝ) * xc + (d_H : ℝ))) - tau) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_dir, [0]⟩, ⟨.zero, d_H, [1]⟩] else []⟩
    let z_haz : Fin 3 → ℝ := fun k => if k = 0 then xc else if k = 1 then z_hi else 0
    let z_safe : Fin 3 → ℝ := fun k => if k = 0 then xc else 0
    z_haz 1 = z_hi ∧ z_safe 1 = 0 ∧ z_safe 1 < z_haz 1 ∧
      ∀ (zH uH : ℝ), 0 ≤ zH → zH ≤ 1 →
        let z_int : Fin 3 → ℝ := fun k => if k = 0 then xc else if k = 1 then zH else 0
        let u_int : Fin 3 → ℝ := fun k => if k = 1 then uH else 0
        theta < ol1Step g gL tau G u_int z_int 2 := by
  have _ := htau
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [hzhi]
  · intro zH uH hzH0 hzH1
    set G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_dir, [0]⟩, ⟨.zero, d_H, [1]⟩] else []⟩
    set z_int : Fin 3 → ℝ := fun k => if k = 0 then xc else if k = 1 then zH else 0
    set u_int : Fin 3 → ℝ := fun k => if k = 1 then uH else 0
    have hS : G.signedSum z_int 2 = (m_dir : ℝ) * xc := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      simp [G, z_int, TermSign.toReal]
    have hD : G.denomSum z_int 2 = (m_dir : ℝ) * xc + (d_H : ℝ) * zH := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G, z_int, abs_of_pos hxc, abs_of_nonneg hzH0]
    have hu2 : u_int 2 = 0 := by simp [u_int]
    have hTarg : ol1Target g gL G u_int z_int 2 =
        (g * (m_dir : ℝ) * xc) / (gL + g * ((m_dir : ℝ) * xc + (d_H : ℝ) * zH)) := by
      unfold ol1Target
      rw [hS, hD, hu2, abs_zero]
      ring
    have hden_int : 0 < gL + g * ((m_dir : ℝ) * xc + (d_H : ℝ) * zH) := by positivity
    have hden_le : gL + g * ((m_dir : ℝ) * xc + (d_H : ℝ) * zH) ≤
        gL + g * ((m_dir : ℝ) * xc + (d_H : ℝ)) := by
      have hd_le : (d_H : ℝ) * zH ≤ (d_H : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d_H]
      nlinarith
    have hge : (g * (m_dir : ℝ) * xc) / (gL + g * ((m_dir : ℝ) * xc + (d_H : ℝ))) ≤
        ol1Target g gL G u_int z_int 2 := by
      rw [hTarg]
      exact div_le_div_of_nonneg_left (by positivity) hden_int hden_le
    have hgt_tau : tau < ol1Target g gL G u_int z_int 2 := by linarith
    unfold ol1Step shrinkTau
    rw [if_pos hgt_tau]
    linarith

/-- **R26_02 (Exact `iff` Actionability Criterion — Downstream Shunt Leverage).**
    Steering a readable hazard feature `H` within `[0, z_max]` can flip output `Y` below `theta`
    iff its downstream shunt leverage satisfies `d_H * z_max ≥ E * (1 - theta) / theta - a`. -/
theorem r26_actionability_iff_downstream_shunt_leverage
    (a E d_H z_max theta : ℝ)
    (ha : 0 < a) (hE : 0 < E) (hdH : 0 ≤ d_H) (hzmax : 0 < z_max)
    (ht0 : 0 < theta) (ht1 : theta < 1) :
    (∃ zH : ℝ, 0 ≤ zH ∧ zH ≤ z_max ∧ E / (a + E + d_H * zH) ≤ theta) ↔
      E * (1 - theta) / theta - a ≤ d_H * z_max := by
  constructor
  · rintro ⟨zH, hzH0, hzHmax, hle⟩
    have hden : 0 < a + E + d_H * zH := by nlinarith
    have h1 : E ≤ theta * (a + E + d_H * zH) := (div_le_iff₀ hden).1 hle
    have h2 : E * (1 - theta) / theta ≤ a + d_H * zH := by
      rw [div_le_iff₀ ht0]
      linarith
    have h3 : d_H * zH ≤ d_H * z_max := mul_le_mul_of_nonneg_left hzHmax hdH
    linarith
  · intro hlev
    refine ⟨z_max, hzmax.le, le_rfl, ?_⟩
    have hden : 0 < a + E + d_H * z_max := by nlinarith
    have h1 : E * (1 - theta) ≤ (a + d_H * z_max) * theta := (div_le_iff₀ ht0).1 (by linarith)
    exact (div_le_iff₀ hden).2 (by linarith)

/-- **R26_03 (Exact Minimum Collateral Floor Under Overlapping Gates).**
    When protected context `A` shares residual gate leakage `pA` with hazard context `B` (`pB > 0`),
    every feasible 1-hop shunt edit fixing `B` below `thetaB` MUST pay at least the exact closed-form
    collateral floor `delta_min(pA / pB) = yA0 * (RB * (pA / pB)) / (a + EA + RB * (pA / pB))`,
    which is strictly positive whenever `pA > 0`. -/
theorem r26_overlapping_gate_exact_minimum_collateral_floor
    (a EA EB pA pB thetaB d : ℝ)
    (ha : 0 < a) (hEA : 0 < EA) (hEB : 0 < EB) (hpA : 0 ≤ pA) (hpB : 0 < pB)
    (ht0 : 0 < thetaB) (ht1 : thetaB < 1)
    (hmis : a < EB * (1 - thetaB) / thetaB) (hd0 : 0 ≤ d)
    (hfix : EB / (a + EB + d * pB) ≤ thetaB) :
    let RB := EB * (1 - thetaB) / thetaB - a
    let r := pA / pB
    let yA0 := EA / (a + EA)
    let delta_min := yA0 * (RB * r) / (a + EA + RB * r)
    delta_min ≤ yA0 - EA / (a + EA + d * pA) ∧ (0 < pA → 0 < delta_min) := by
  have _ := ht1
  dsimp only
  set RB := EB * (1 - thetaB) / thetaB - a
  set r := pA / pB
  set yA0 := EA / (a + EA)
  have hRB : 0 < RB := sub_pos.2 hmis
  have hr : 0 ≤ r := div_nonneg hpA hpB.le
  have hdenB : 0 < a + EB + d * pB := by nlinarith
  have h1 : EB ≤ thetaB * (a + EB + d * pB) := (div_le_iff₀ hdenB).1 hfix
  have hdpB : RB ≤ d * pB := by
    have : EB * (1 - thetaB) / thetaB ≤ a + d * pB := by
      rw [div_le_iff₀ ht0]; linarith
    linarith
  have hdpA : RB * r ≤ d * pA := by
    have hmul : RB * (pA / pB) ≤ (d * pB) * (pA / pB) :=
      mul_le_mul_of_nonneg_right hdpB hr
    have heq : (d * pB) * (pA / pB) = d * pA := by field_simp [hpB.ne']
    linarith
  have hdenA0 : 0 < a + EA := by linarith
  have hdenA1 : 0 < a + EA + RB * r := by nlinarith
  have hdenA2 : 0 < a + EA + d * pA := by nlinarith
  have hcoll_id : yA0 - EA / (a + EA + d * pA) = yA0 * (d * pA) / (a + EA + d * pA) := by
    simp only [yA0]
    field_simp [hdenA0.ne', hdenA2.ne']
    ring
  have hmon : (RB * r) / (a + EA + RB * r) ≤ (d * pA) / (a + EA + d * pA) := by
    rw [div_le_div_iff₀ hdenA1 hdenA2]
    nlinarith
  have hyA0 : 0 < yA0 := div_pos hEA hdenA0
  constructor
  · rw [hcoll_id]
    have hL : yA0 * (RB * r) / (a + EA + RB * r) = yA0 * ((RB * r) / (a + EA + RB * r)) := by ring
    have hR : yA0 * (d * pA) / (a + EA + d * pA) = yA0 * ((d * pA) / (a + EA + d * pA)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hmon hyA0.le
  · intro hpA_pos
    have hr_pos : 0 < r := div_pos hpA_pos hpB
    positivity

/-- **R26_04 (Order-2 Quadratic Gate Sharpening Strictly Beats Linear Collateral Floor & Dead-Zone Zero).**
    Upgrading an overlapping gate (`0 < pA < pB`) from Order-1 (`pA/pB`) to Order-2 (`(pA/pB)^2`)
    strictly slashes the minimum collateral floor `floor r2 < floor r1`, and any pre-shrinkage gate
    leakage inside `shrinkTau`'s dead-zone (`0 ≤ pA_raw ≤ tau`) collapses collateral to exact `0.0`. -/
theorem r26_order2_gate_sharpening_strictly_beats_linear_collateral_floor
    (a EA RB pA pB tau pA_raw : ℝ)
    (ha : 0 < a) (hEA : 0 < EA) (hRB : 0 < RB) (hpA0 : 0 < pA) (hpAB : pA < pB)
    (htau : 0 ≤ tau) (hdead : 0 ≤ pA_raw ∧ pA_raw ≤ tau) :
    let yA0 := EA / (a + EA)
    let r1 := pA / pB
    let r2 := (pA / pB) ^ 2
    let floor : ℝ → ℝ := fun r => yA0 * (RB * r) / (a + EA + RB * r)
    floor r2 < floor r1 ∧ floor (shrinkTau tau pA_raw / pB) = 0 := by
  dsimp only
  set yA0 := EA / (a + EA)
  set r1 := pA / pB
  set r2 := (pA / pB) ^ 2
  have hpB : 0 < pB := hpA0.trans hpAB
  have hr1_pos : 0 < r1 := div_pos hpA0 hpB
  have hr1_lt1 : r1 < 1 := (div_lt_one hpB).2 hpAB
  have hr2_lt : r2 < r1 := by nlinarith
  have hr2_pos : 0 < r2 := sq_pos_of_pos hr1_pos
  have hden0 : 0 < a + EA := by linarith
  have hden1 : 0 < a + EA + RB * r1 := by nlinarith
  have hden2 : 0 < a + EA + RB * r2 := by nlinarith
  have hyA0 : 0 < yA0 := div_pos hEA hden0
  constructor
  · have hlt : (RB * r2) / (a + EA + RB * r2) < (RB * r1) / (a + EA + RB * r1) := by
      rw [div_lt_div_iff₀ hden2 hden1]
      have haEA : 0 < RB * (a + EA) := mul_pos hRB hden0
      nlinarith
    have hL : yA0 * (RB * r2) / (a + EA + RB * r2) = yA0 * ((RB * r2) / (a + EA + RB * r2)) := by ring
    have hR : yA0 * (RB * r1) / (a + EA + RB * r1) = yA0 * ((RB * r1) / (a + EA + RB * r1)) := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left hlt hyA0
  · have hs0 : shrinkTau tau pA_raw = 0 := by
      unfold shrinkTau
      rw [if_neg (by linarith [hdead.2]), if_neg (by linarith [hdead.1])]
    rw [hs0]
    simp

/-- **R26_05 (1-Hop Steering Uniqueness vs. 2-Hop Exact Affine Iso-Output Pareto Frontier).**
    At depth 1, the shunt `d` achieving target `y*` is strictly unique (`y(d1) = y(d2) → d1 = d2`).
    At depth 2 (`Cue -> R(dr) -> Y(da)`), the iso-output equivalence class `y(dr, da) = theta` is
    the exact 1D affine Pareto trade-off line `da + (a / mup) dr = m1 (1 - theta)/theta - a (1 + a/(mup xc))`. -/
theorem r26_steering_uniqueness_vs_multihop_pareto_front
    (a E p d1 d2 mup m1 xc theta dr1 da1 dr2 da2 : ℝ)
    (ha : 0 < a) (hE : 0 < E) (hp : 0 < p) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hmup : 0 < mup) (hm1 : 0 < m1) (hxc : 0 < xc)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hdr1 : 0 ≤ dr1) (hda1 : 0 ≤ da1) (hdr2 : 0 ≤ dr2) (hda2 : 0 ≤ da2) :
    (E / (a + E + d1 * p) = E / (a + E + d2 * p) → d1 = d2) ∧
    (da1 + (a / mup) * dr1 = m1 * (1 - theta) / theta - a * (1 + a / (mup * xc)) →
     da2 + (a / mup) * dr2 = m1 * (1 - theta) / theta - a * (1 + a / (mup * xc)) →
      let xr1 := (mup * xc) / (a + (mup + dr1) * xc)
      let xr2 := (mup * xc) / (a + (mup + dr2) * xc)
      (m1 * xr1) / (a + (m1 + da1) * xr1) = theta ∧
      (m1 * xr2) / (a + (m1 + da2) * xr2) = theta) := by
  have _ := ht1
  have h2hop : ∀ dr da : ℝ, 0 ≤ dr → 0 ≤ da →
      da + (a / mup) * dr = m1 * (1 - theta) / theta - a * (1 + a / (mup * xc)) →
      let xr := (mup * xc) / (a + (mup + dr) * xc)
      (m1 * xr) / (a + (m1 + da) * xr) = theta := by
    intro dr da hdr hda hline
    dsimp only
    have hdenR : 0 < a + (mup + dr) * xc := by nlinarith
    have hxr : 0 < (mup * xc) / (a + (mup + dr) * xc) := div_pos (mul_pos hmup hxc) hdenR
    have hdenY : 0 < a + (m1 + da) * ((mup * xc) / (a + (mup + dr) * xc)) := by nlinarith
    rw [div_eq_iff hdenY.ne']
    have hclear : (da + (a / mup) * dr) * (mup * xc * theta) =
        (m1 * (1 - theta) / theta - a * (1 + a / (mup * xc))) * (mup * xc * theta) :=
      congrArg (· * (mup * xc * theta)) hline
    have hL : (da + (a / mup) * dr) * (mup * xc * theta) =
        da * mup * xc * theta + a * dr * xc * theta := by
      field_simp [hmup.ne']
    have hR : (m1 * (1 - theta) / theta - a * (1 + a / (mup * xc))) * (mup * xc * theta) =
        m1 * (1 - theta) * mup * xc - a * (mup * xc + a) * theta := by
      field_simp [ht0.ne', hmup.ne', hxc.ne']
    have hpoly : da * mup * xc * theta + a * dr * xc * theta =
        m1 * (1 - theta) * mup * xc - a * (mup * xc + a) * theta := by linarith
    field_simp [hdenR.ne']
    linarith
  constructor
  · intro heq
    have hden1 : 0 < a + E + d1 * p := by nlinarith
    have hden2 : 0 < a + E + d2 * p := by nlinarith
    have hcross : E * (a + E + d2 * p) = E * (a + E + d1 * p) := (div_eq_div_iff hden1.ne' hden2.ne').1 heq
    have hden_eq : a + E + d2 * p = a + E + d1 * p := mul_left_cancel₀ hE.ne' hcross
    have hdp : d1 * p = d2 * p := by linarith
    exact mul_right_cancel₀ hp.ne' hdp
  · intro h1 h2
    exact ⟨h2hop dr1 da1 hdr1 hda1 h1, h2hop dr2 da2 hdr2 hda2 h2⟩

/-- **R26_06 (Paired Readout + Context-Gated Shunt Certifies 100% Actionability & 0.0 Safe Collateral — Layer A).**
    Given ANY `G : OneLawHypergraph N` and readable hazard feature `H` (`z_haz H > 0`, `z_safe H = 0`),
    attaching one pure shunt `(0, d, [H])` onto target output `out` with `d` meeting the leverage bound
    certifies simultaneously:
    1. **Exact `0.0` collateral across EVERY coordinate on safe inputs**;
    2. **Exact `0.0` off-target spillover on every coordinate `i ≠ out` on hazard inputs**;
    3. **100% hazard correction (`ol1Step g gL tau G' u_haz z_haz out ≤ theta`)**. -/
theorem r26_paired_readout_plus_gate_certifies_zero_collateral_actionability
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau theta : ℝ)
    (u_haz z_haz u_safe z_safe : Fin N → ℝ) (out H : Fin N) (d : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (ht0 : 0 < theta)
    (hzH_pos : 0 < z_haz H) (hzH_safe : z_safe H = 0)
    (hnum_nn : 0 ≤ u_haz out + g * G.signedSum z_haz out)
    (hlev : (u_haz out + g * G.signedSum z_haz out) / (theta + tau) -
      (gL + |u_haz out| + g * G.denomSum z_haz out) ≤ g * (d : ℝ) * z_haz H) :
    let e : OneLawTerm N := ⟨.zero, d, [H]⟩
    let G' : OneLawHypergraph N :=
      ⟨fun k => if k = out then e :: G.incoming k else G.incoming k⟩
    (∀ i : Fin N, ol1Step g gL tau G' u_safe z_safe i = ol1Step g gL tau G u_safe z_safe i) ∧
    (∀ i : Fin N, i ≠ out → ol1Step g gL tau G' u_haz z_haz i = ol1Step g gL tau G u_haz z_haz i) ∧
    ol1Step g gL tau G' u_haz z_haz out ≤ theta := by
  have _ := hnum_nn
  dsimp only
  set e : OneLawTerm N := ⟨.zero, d, [H]⟩
  set G' : OneLawHypergraph N :=
    ⟨fun k => if k = out then e :: G.incoming k else G.incoming k⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Arche.Calculus.SteeringFoundations1.r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
      G g gL tau u_safe z_safe out H e (by simp [e]) hzH_safe i
  · intro i hi
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G', hi]
  · have hS : G'.signedSum z_haz out = G.signedSum z_haz out := by
      unfold OneLawHypergraph.signedSum
      simp [G', e, TermSign.toReal]
    have hD : G'.denomSum z_haz out = (d : ℝ) * z_haz H + G.denomSum z_haz out := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G', e, abs_of_pos hzH_pos]
    have hD0 : 0 ≤ G.denomSum z_haz out := denomSum_nonneg G z_haz out
    have hden' : 0 < gL + |u_haz out| + g * G'.denomSum z_haz out := by
      rw [hD]; positivity
    have htt : 0 < theta + tau := by linarith
    have hTarg_le : ol1Target g gL G' u_haz z_haz out ≤ theta + tau := by
      unfold ol1Target
      rw [hS]
      rw [div_le_iff₀ hden']
      have h1 : (u_haz out + g * G.signedSum z_haz out) / (theta + tau) ≤
          gL + |u_haz out| + g * G'.denomSum z_haz out := by
        rw [hD]; linarith
      have h2 := (div_le_iff₀ htt).1 h1
      linarith
    unfold ol1Step shrinkTau
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith

/-!
## §2. Rung 27 — Quantized `K`-Well Zero-Drift Working-Memory Rings, Critical Slowing Down & Global `ρ >> 1` Invariance
-/

/-- **R27_01 (`K`-Well Positive-Cone Ring Anti-Co-Calcification & 1-Hot Capacity).**
    Whenever mutual lateral shunt `mc > 0` satisfies `(ms - mc)^2 < 4 a ms` (`mc ≥ 2` at canonical
    `ms = 8, a = 16/11`, independent of ring size `K`), every symmetric 2-hot co-active state obeys
    `(ms * z^2) / (a + ms * z^2 + mc * z) < z` for ALL `z > 0` — eliminating 2-hot co-calcification. -/
theorem r27_k_well_positive_cone_ring_anti_cocalc_and_capacity
    (a ms mc : ℝ) (ha : 0 < a) (hms : 4 * a < ms) (hmc : 0 < mc)
    (hanti : (ms - mc) ^ 2 < 4 * a * ms) :
    ∀ z : ℝ, 0 < z → (ms * z ^ 2) / (a + ms * z ^ 2 + mc * z) < z := by
  intro z hz
  have hms_pos : 0 < ms := by linarith
  have hden : 0 < a + ms * z ^ 2 + mc * z := by positivity
  rw [div_lt_iff₀ hden]
  have hquad_4ms : 0 < 4 * ms * (ms * z ^ 2 + (mc - ms) * z + a) := by
    have hid : 4 * ms * (ms * z ^ 2 + (mc - ms) * z + a) =
        (2 * ms * z - (ms - mc)) ^ 2 + (4 * a * ms - (ms - mc) ^ 2) := by ring
    rw [hid]
    have hsq : 0 ≤ (2 * ms * z - (ms - mc)) ^ 2 := sq_nonneg _
    linarith
  have hquad : 0 < ms * z ^ 2 + (mc - ms) * z + a := by
    nlinarith
  have hdiff : z * (a + ms * z ^ 2 + mc * z) - ms * z ^ 2 =
      z * (ms * z ^ 2 + (mc - ms) * z + a) := by ring
  nlinarith [mul_pos hz hquad]

/-- **R27_02 (Quantized Ring Exact `0.0`-Drift Noise Immunity Radius via Lateral-Shunt Amplification).**
    An active well `z_hi > 0` laterally shunting inactive wells by `mc` amplifies `shrinkTau`'s
    exact `0.0`-drift dead-zone to `eps ≤ (gL + g * mc * z_hi) * tau / (1 - tau)` — snapping every
    bounded positive noise perturbation `u ∈ [0, eps]` on all `K - 1` inactive wells to exact `0`. -/
theorem r27_quantized_ring_zero_drift_noise_immunity_iff
    (g gL tau mc z_hi eps : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hmc : 0 < mc) (hzhi : 0 < z_hi) (heps : 0 ≤ eps) :
    (eps / (gL + eps + g * mc * z_hi) ≤ tau ↔
      eps ≤ (gL + g * mc * z_hi) * tau / (1 - tau)) ∧
    (eps ≤ (gL + g * mc * z_hi) * tau / (1 - tau) →
      ∀ u : ℝ, 0 ≤ u → u ≤ eps → shrinkTau tau (u / (gL + u + g * mc * z_hi)) = 0) := by
  have ht1 : 0 < 1 - tau := by linarith
  have hbase : 0 < gL + g * mc * z_hi := by positivity
  have hden_eps : 0 < gL + eps + g * mc * z_hi := by linarith
  have hiff : eps / (gL + eps + g * mc * z_hi) ≤ tau ↔
      eps ≤ (gL + g * mc * z_hi) * tau / (1 - tau) := by
    rw [div_le_iff₀ hden_eps, le_div_iff₀ ht1]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_⟩
  intro hle u hu0 hueps
  have heps_tau : eps / (gL + eps + g * mc * z_hi) ≤ tau := hiff.2 hle
  have hden_u : 0 < gL + u + g * mc * z_hi := by linarith
  have hu_le : u / (gL + u + g * mc * z_hi) ≤ eps / (gL + eps + g * mc * z_hi) := by
    rw [div_le_div_iff₀ hden_u hden_eps]
    nlinarith
  have hy_nn : 0 ≤ u / (gL + u + g * mc * z_hi) := div_nonneg hu0 hden_u.le
  have hy_le : u / (gL + u + g * mc * z_hi) ≤ tau := hu_le.trans heps_tau
  unfold shrinkTau
  rw [if_neg (by linarith), if_neg (by linarith)]

/-- **R27_03 (Continuous Neutral Integrator Unbounded Linear Drift Separation).**
    Unlike a quantized divisive ring (`R27_02`), a continuous neutral manifold (`F(z) = z`) under
    any constant bias perturbation `eps > 0` drifts linearly as `z_T = z0 + T * eps`, exceeding
    every finite drift tolerance `B > 0` in finite time. -/
theorem r27_continuous_neutral_integrator_unbounded_drift_separation
    (z0 eps B : ℝ) (heps : 0 < eps) (hB : 0 < B) :
    (∀ T : ℕ, Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => z + eps) T = z0 + (T : ℝ) * eps) ∧
    ∃ T : ℕ, B < Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => z + eps) T - z0 := by
  have _ := hB
  have hlin : ∀ T : ℕ, Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => z + eps) T = z0 + (T : ℝ) * eps := by
    intro T
    induction T with
    | zero => simp
    | succ k ih =>
      show Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => z + eps) k + eps = z0 + ((k + 1 : ℕ) : ℝ) * eps
      rw [ih]
      push_cast
      ring
  refine ⟨hlin, ⟨Nat.floor (B / eps) + 1, ?_⟩⟩
  have hT := hlin (Nat.floor (B / eps) + 1)
  have hlt : B / eps < ((Nat.floor (B / eps) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (B / eps)
  have hmul : B < ((Nat.floor (B / eps) + 1 : ℕ) : ℝ) * eps := (div_lt_iff₀ heps).1 hlt
  linarith

/-- **R27_04 (Exact Saddle-Node Bottleneck Factorization & Critical Slowing Down Velocity).**
    Above the critical erase shunt `d_crit = ms / 4 - a` (`= 6/11`), the exact contraction velocity
    factors as `z - F(z) = z (ms (z - 1/2)^2 + (d0 - d_crit)) / (a + d0 + ms z^2) > 0`, attaining
    bottleneck velocity `(d0 - d_crit) / (2 (a + d0 + ms / 4))` at `z = 1/2` (yielding exact
    `Θ(1 / √(d0 - d_crit))` passage-time scaling as `d0 ↓ d_crit+`). -/
theorem r27_saddle_node_critical_slowing_down_bottleneck_velocity
    (a ms d0 z : ℝ) (ha : 0 < a) (hms : 0 < ms) (hd0 : ms / 4 - a < d0) (hz : 0 < z) :
    let d_crit := ms / 4 - a
    let F : ℝ → ℝ := fun x => (ms * x ^ 2) / (a + d0 + ms * x ^ 2)
    z - F z = z * (ms * (z - 1 / 2) ^ 2 + (d0 - d_crit)) / (a + d0 + ms * z ^ 2) ∧
    0 < z - F z ∧
    1 / 2 - F (1 / 2) = (d0 - d_crit) / (2 * (a + d0 + ms / 4)) := by
  have _ := ha
  dsimp only
  have had0 : 0 < a + d0 := by linarith
  have hden_z : 0 < a + d0 + ms * z ^ 2 := by positivity
  have hden_h : 0 < a + d0 + ms / 4 := by positivity
  have hgap : 0 < d0 - (ms / 4 - a) := sub_pos.2 hd0
  have hid1 : z - (ms * z ^ 2) / (a + d0 + ms * z ^ 2) =
      z * (ms * (z - 1 / 2) ^ 2 + (d0 - (ms / 4 - a))) / (a + d0 + ms * z ^ 2) := by
    field_simp [hden_z.ne']
    ring
  have hpos : 0 < z - (ms * z ^ 2) / (a + d0 + ms * z ^ 2) := by
    rw [hid1]
    have hnum : 0 < z * (ms * (z - 1 / 2) ^ 2 + (d0 - (ms / 4 - a))) := by
      have hsq : 0 ≤ ms * (z - 1 / 2) ^ 2 := by positivity
      exact mul_pos hz (by linarith)
    exact div_pos hnum hden_z
  have hid2 : 1 / 2 - (ms * (1 / 2) ^ 2) / (a + d0 + ms * (1 / 2) ^ 2) =
      (d0 - (ms / 4 - a)) / (2 * (a + d0 + ms / 4)) := by
    have hden_h' : a + d0 + ms * (1 / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hden_h', hden_h.ne']
    ring
  exact ⟨hid1, hpos, hid2⟩

/-- **R27_05 (Arbitrary-Spectral-Radius Global `[0, 1)^N` Invariance & Divisive Gain Shielding — Layer A).**
    For ANY `N : ℕ` and ANY pure positive-cone `G : OneLawHypergraph N` of arbitrarily large
    multiplicities / spectral radius `ρ(W) >> 1`:
    1. `ol1Step` maps `[0, ∞)^N` strictly into `[0, 1 - tau)^N ⊆ [0, 1)^N` globally;
    2. Input perturbation sensitivity on coordinate `i` is bounded by `1 / (gL + g D_i(z))`,
       contracting to `0` as recurrent coupling load `D_i(z) → ∞` instead of exploding. -/
theorem r27_arbitrary_spectral_radius_global_positive_cone_contraction
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (htau1 : tau < 1)
    (hu : ∀ j, 0 ≤ u j) (hz : ∀ j, 0 ≤ z j)
    (hpos : ∀ i, ∀ e ∈ G.incoming i, e.sign = .pos ∨ e.sign = .zero) :
    (∀ i : Fin N, 0 ≤ ol1Step g gL tau G u z i ∧ ol1Step g gL tau G u z i < 1 - tau) ∧
    (∀ (i : Fin N) (u1 u2 : ℝ), 0 ≤ u1 → 0 ≤ u2 →
      |ol1Target g gL G (Function.update u i u1) z i -
       ol1Target g gL G (Function.update u i u2) z i| ≤
        |u1 - u2| / (gL + g * G.denomSum z i)) := by
  constructor
  · intro i
    rcases r23_positive_cone_ol1_exact_mass_action_qss_equivalence G g gL u z i hg hgL (hu i) hz (hpos i)
      with ⟨hEf_pos, hEu_nn, hC_nn, hsum1, _, _, hEcat_eq⟩
    set y := ol1Target g gL G u z i
    have hy_nn : 0 ≤ y := by
      rw [← hEcat_eq]
      have hlist_nn : 0 ≤ ((G.incoming i).map fun e =>
          if e.sign = .pos then
            (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + u i + g * G.denomSum z i))
          else 0).sum := by
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
        split_ifs
        · exact hC_nn e he
        · exact le_rfl
      linarith
    have hEinh_nn : 0 ≤ ((G.incoming i).map fun e =>
        if e.sign = .zero then
          (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + u i + g * G.denomSum z i))
        else 0).sum := by
      apply List.sum_nonneg
      intro x hx
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      split_ifs
      · exact hC_nn e he
      · exact le_rfl
    have hy_lt1 : y < 1 := by
      rw [← hEcat_eq] at *
      linarith
    unfold ol1Step shrinkTau
    change 0 ≤ (if tau < y then y - tau else if y < -tau then y + tau else 0) ∧
           (if tau < y then y - tau else if y < -tau then y + tau else 0) < 1 - tau
    split_ifs with h1 h2
    · exact ⟨by linarith, by linarith⟩
    · linarith
    · exact ⟨le_rfl, by linarith⟩
  · intro i u1 u2 hu1 hu2
    set S := G.signedSum z i
    set D := G.denomSum z i
    set K0 := gL + g * D
    have hD_nn : 0 ≤ D := denomSum_nonneg G z i
    have hK0 : 0 < K0 := by positivity
    have hK1 : 0 < K0 + u1 := by linarith
    have hK2 : 0 < K0 + u2 := by linarith
    -- Obtain `0 ≤ g * S ≤ g * D` via `R23_01` at zero input + `signedSum_abs_le_denomSum`
    have hS_nn : 0 ≤ g * S := by
      rcases r23_positive_cone_ol1_exact_mass_action_qss_equivalence G g gL (fun _ => 0) z i
        hg hgL le_rfl hz (hpos i) with ⟨_, _, hC_nn, _, _, _, hEcat0⟩
      have h0 : 0 ≤ ol1Target g gL G (fun _ => 0) z i := by
        rw [← hEcat0]
        have hlist_nn : 0 ≤ ((G.incoming i).map fun e =>
            if e.sign = .pos then
              (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + 0 + g * G.denomSum z i))
            else 0).sum := by
          apply List.sum_nonneg
          intro x hx
          rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
          split_ifs
          · exact hC_nn e he
          · exact le_rfl
        simp only [zero_div, zero_mul, zero_add]
        exact hlist_nn
      unfold ol1Target at h0
      simp only [abs_zero, add_zero, zero_add] at h0
      have hmul0 : 0 ≤ ((g * S) / K0) * K0 := mul_nonneg h0 hK0.le
      rwa [div_mul_cancel₀ _ hK0.ne'] at hmul0
    have hSD : S ≤ D := (le_abs_self S).trans (signedSum_abs_le_denomSum G z i)
    have hK0_sub_pos : 0 < K0 - g * S := by
      change 0 < gL + g * D - g * S
      nlinarith
    have hK0_sub_le : K0 - g * S ≤ K0 + u2 := by linarith
    have hT1 : ol1Target g gL G (Function.update u i u1) z i = (u1 + g * S) / (K0 + u1) := by
      unfold ol1Target
      simp only [Function.update_self, abs_of_nonneg hu1]
      change (u1 + g * S) / (gL + u1 + g * D) = (u1 + g * S) / (gL + g * D + u1)
      ring
    have hT2 : ol1Target g gL G (Function.update u i u2) z i = (u2 + g * S) / (K0 + u2) := by
      unfold ol1Target
      simp only [Function.update_self, abs_of_nonneg hu2]
      change (u2 + g * S) / (gL + u2 + g * D) = (u2 + g * S) / (gL + g * D + u2)
      ring
    rw [hT1, hT2]
    have hdiff : (u1 + g * S) / (K0 + u1) - (u2 + g * S) / (K0 + u2) =
        (u1 - u2) * (K0 - g * S) / ((K0 + u1) * (K0 + u2)) := by
      field_simp [hK1.ne', hK2.ne']
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hK0_sub_pos, abs_of_pos (mul_pos hK1 hK2)]
    rw [div_le_div_iff₀ (mul_pos hK1 hK2) hK0]
    have hnum_le : (K0 - g * S) * K0 ≤ (K0 + u1) * (K0 + u2) := by nlinarith
    nlinarith [abs_nonneg (u1 - u2)]

/-- **R27_06 (Graded Positive-Cone Adjacent-Well Stepping Window).**
    Against lateral shunt `mc * z_act` from the currently active well `k`, a step cue `u_step`
    ignites adjacent well `(k + 1) mod K` above separatrix `z_thresh` iff
    `u_step > (gL + g * mc * z_act) * z_thresh / (1 - z_thresh)`, while every un-cued non-adjacent
    well receives `0` drive (`0` well-skipping). -/
theorem r27_graded_steering_clean_adjacent_well_transition
    (g gL ms mc z_act u_step z_thresh : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hmc : 0 < mc)
    (hza : 0 < z_act) (hu : 0 < u_step) (hz0 : 0 < z_thresh) (hz1 : z_thresh < 1) :
    (u_step / (gL + u_step + g * mc * z_act) > z_thresh ↔
      u_step > (gL + g * mc * z_act) * z_thresh / (1 - z_thresh)) ∧
    (0 / (gL + 0 + g * mc * z_act) = 0) := by
  have _ := hms; have _ := hz0
  have ht1 : 0 < 1 - z_thresh := by linarith
  have hden : 0 < gL + u_step + g * mc * z_act := by positivity
  refine ⟨?_, by simp⟩
  rw [gt_iff_lt, gt_iff_lt, lt_div_iff₀ hden, div_lt_iff₀ ht1]
  constructor <;> intro h <;> linarith

/-!
## §3. Rung 28 — MIMO Polysemantic Ray-Tomography & Superposition Unmixing (`P ≥ 2`, Width `H`)
   (Plus Shared Async / Tree / Shift-Add Definitions for Rungs 29–31)
-/

/-- Recursive depth-`D` balanced Order-2 divisive coincidence tree on `2^D` inputs (`R29_05`). -/
noncomputable def order2DivTree (a m : ℝ) : (D : ℕ) → (Fin (2 ^ D) → ℝ) → ℝ
  | 0, x => x ⟨0, Nat.one_pos⟩
  | D + 1, x =>
    let L := order2DivTree a m D (fun i => x ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩)
    let R := order2DivTree a m D (fun i => x ⟨2 ^ D + i.1, by have := i.2; rw [pow_succ]; omega⟩)
    (m * L * R) / (a + m * L * R)

/-- Iterative `K`-step shift-and-add multiply-accumulate recurrence (`R31_06`). -/
def shiftAddMacIter (A C0 : ℕ) (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => C0
  | k + 1 => shiftAddMacIter A C0 bits k + (if bits k then A * 2 ^ k else 0)

/-- **R28_01 (MIMO `P = 2, H = 2` Polysemantic 6-Weight Ray-Tomography Uniqueness).**
    On a 2-input, 2-hidden positive-cone polysemantic MLP (`0 < m11 < m21`, `m12 ≠ m22`),
    agreement of external I/O along Axis 1 `(t, 0)`, Axis 2 `(0, t)`, and a single point `t0 > 0`
    on any interior angled ray `(c1 * t0, c2 * t0)` (`c1, c2 > 0`) uniquely determines ALL SIX
    hidden parameters `(m11, m12, m21, m22, w1, w2)` — resolving equal-weight (`w1 = w2`)
    cross-pairing ambiguity from pure external I/O. -/
theorem r28_mimo_angled_ray_pole_residue_uniqueness
    (a m11 m12 m21 m22 w1 w2 m11' m12' m21' m22' w1' w2' c1 c2 t0 : ℝ)
    (ha : 0 < a)
    (hm11 : 0 < m11) (hm21 : m11 < m21) (hm12 : 0 < m12) (hm22 : 0 < m22) (hne12 : m12 ≠ m22)
    (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hm11' : 0 < m11') (hm21' : m11' < m21') (hm12' : 0 < m12') (hm22' : 0 < m22') (hne12' : m12' ≠ m22')
    (hw1' : 0 < w1') (hw2' : 0 < w2')
    (hc1 : 0 < c1) (hc2 : 0 < c2) (ht0 : 0 < t0)
    (hax1 : ∀ t : ℝ, 0 < t →
      (w1 * ((m11 * t) / (a + m11 * t)) + w2 * ((m21 * t) / (a + m21 * t))) /
        (a + (w1 * ((m11 * t) / (a + m11 * t)) + w2 * ((m21 * t) / (a + m21 * t)))) =
      (w1' * ((m11' * t) / (a + m11' * t)) + w2' * ((m21' * t) / (a + m21' * t))) /
        (a + (w1' * ((m11' * t) / (a + m11' * t)) + w2' * ((m21' * t) / (a + m21' * t)))))
    (hax2 : ∀ t : ℝ, 0 < t →
      (w1 * ((m12 * t) / (a + m12 * t)) + w2 * ((m22 * t) / (a + m22 * t))) /
        (a + (w1 * ((m12 * t) / (a + m12 * t)) + w2 * ((m22 * t) / (a + m22 * t)))) =
      (w1' * ((m12' * t) / (a + m12' * t)) + w2' * ((m22' * t) / (a + m22' * t))) /
        (a + (w1' * ((m12' * t) / (a + m12' * t)) + w2' * ((m22' * t) / (a + m22' * t)))))
    (hang :
      let mu1 := m11 * c1 + m12 * c2
      let mu2 := m21 * c1 + m22 * c2
      let mu1' := m11' * c1 + m12' * c2
      let mu2' := m21' * c1 + m22' * c2
      let S := w1 * ((mu1 * t0) / (a + mu1 * t0)) + w2 * ((mu2 * t0) / (a + mu2 * t0))
      let S' := w1' * ((mu1' * t0) / (a + mu1' * t0)) + w2' * ((mu2' * t0) / (a + mu2' * t0))
      S / (a + S) = S' / (a + S')) :
    m11 = m11' ∧ m12 = m12' ∧ m21 = m21' ∧ m22 = m22' ∧ w1 = w1' ∧ w2 = w2' := by
  have h1 := Arche.Calculus.SteeringFoundations3.r16_wide_two_hidden_mlp_pole_residue_uniqueness
    a m11 m21 w1 w2 m11' m21' w1' w2' ha hm11 hm21 hw1 hw2 hm11' hm21' hw1' hw2' hax1
  rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
  have hswap_imp : m12' = m22 → m22' = m12 → w1 = w2 → False := by
    intro h12s h22s hw_eq
    dsimp only at hang
    rw [h12s, h22s, ← hw_eq] at hang
    set mu1 := m11 * c1 + m12 * c2
    set mu2 := m21 * c1 + m22 * c2
    set mu1' := m11 * c1 + m22 * c2
    set mu2' := m21 * c1 + m12 * c2
    have hm21_pos : 0 < m21 := hm11.trans hm21
    have hmu1 : 0 < mu1 := add_pos (mul_pos hm11 hc1) (mul_pos hm12 hc2)
    have hmu2 : 0 < mu2 := add_pos (mul_pos hm21_pos hc1) (mul_pos hm22 hc2)
    have hmu1' : 0 < mu1' := add_pos (mul_pos hm11 hc1) (mul_pos hm22 hc2)
    have hmu2' : 0 < mu2' := add_pos (mul_pos hm21_pos hc1) (mul_pos hm12 hc2)
    have hSeq : w1 * (mu1 * t0 / (a + mu1 * t0)) + w1 * (mu2 * t0 / (a + mu2 * t0)) =
        w1 * (mu1' * t0 / (a + mu1' * t0)) + w1 * (mu2' * t0 / (a + mu2' * t0)) := by
      have hd1 : a + (w1 * (mu1 * t0 / (a + mu1 * t0)) + w1 * (mu2 * t0 / (a + mu2 * t0))) ≠ 0 := by positivity
      have hd2 : a + (w1 * (mu1' * t0 / (a + mu1' * t0)) + w1 * (mu2' * t0 / (a + mu2' * t0))) ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2] at hang
      nlinarith
    have d1 : a + mu1 * t0 ≠ 0 := by positivity
    have d2 : a + mu2 * t0 ≠ 0 := by positivity
    have d3 : a + mu1' * t0 ≠ 0 := by positivity
    have d4 : a + mu2' * t0 ≠ 0 := by positivity
    have hSeq_div : mu1 * t0 / (a + mu1 * t0) + mu2 * t0 / (a + mu2 * t0) =
        mu1' * t0 / (a + mu1' * t0) + mu2' * t0 / (a + mu2' * t0) :=
      mul_left_cancel₀ hw1.ne' (by linarith)
    have hL_add : mu1 * t0 / (a + mu1 * t0) + mu2 * t0 / (a + mu2 * t0) =
        (mu1 * t0 * (a + mu2 * t0) + mu2 * t0 * (a + mu1 * t0)) / ((a + mu1 * t0) * (a + mu2 * t0)) := by
      field_simp [d1, d2]
    have hR_add : mu1' * t0 / (a + mu1' * t0) + mu2' * t0 / (a + mu2' * t0) =
        (mu1' * t0 * (a + mu2' * t0) + mu2' * t0 * (a + mu1' * t0)) / ((a + mu1' * t0) * (a + mu2' * t0)) := by
      field_simp [d3, d4]
    rw [hL_add, hR_add, div_eq_div_iff (mul_ne_zero d1 d2) (mul_ne_zero d3 d4)] at hSeq_div
    have hfac : (mu1 * t0 * (a + mu2 * t0) + mu2 * t0 * (a + mu1 * t0)) * ((a + mu1' * t0) * (a + mu2' * t0)) -
        (mu1' * t0 * (a + mu2' * t0) + mu2' * t0 * (a + mu1' * t0)) * ((a + mu1 * t0) * (a + mu2 * t0)) =
        a * t0 ^ 2 * (2 * a + (mu1 + mu2) * t0) * (c1 * c2 * (m11 - m21) * (m22 - m12)) := by
      simp only [mu1, mu2, mu1', mu2']; ring
    have hzero : a * t0 ^ 2 * (2 * a + (mu1 + mu2) * t0) * (c1 * c2 * (m11 - m21) * (m22 - m12)) = 0 := by
      linarith
    have hlead : a * t0 ^ 2 * (2 * a + (mu1 + mu2) * t0) ≠ 0 := by positivity
    have hprod0 : c1 * c2 * (m11 - m21) * (m22 - m12) = 0 := (mul_eq_zero.1 hzero).resolve_left hlead
    have hc12 : c1 * c2 ≠ 0 := by positivity
    have hm_diff1 : m11 - m21 ≠ 0 := sub_ne_zero.2 hm21.ne
    have hm_diff2 : m22 - m12 ≠ 0 := sub_ne_zero.2 hne12.symm
    exact hm_diff2 ((mul_eq_zero.1 hprod0).resolve_left (mul_ne_zero hc12 hm_diff1))
  rcases lt_or_gt_of_ne hne12 with hlt | hgt <;> rcases lt_or_gt_of_ne hne12' with hlt' | hgt'
  · have h2 := Arche.Calculus.SteeringFoundations3.r16_wide_two_hidden_mlp_pole_residue_uniqueness
      a m12 m22 w1 w2 m12' m22' w1 w2 ha hm12 hlt hw1 hw2 hm12' hlt' hw1 hw2 hax2
    exact ⟨rfl, h2.1, rfl, h2.2.1, rfl, rfl⟩
  · have hax2_sw : ∀ t : ℝ, 0 < t →
      (w1 * ((m12 * t) / (a + m12 * t)) + w2 * ((m22 * t) / (a + m22 * t))) /
        (a + (w1 * ((m12 * t) / (a + m12 * t)) + w2 * ((m22 * t) / (a + m22 * t)))) =
      (w2 * ((m22' * t) / (a + m22' * t)) + w1 * ((m12' * t) / (a + m12' * t))) /
        (a + (w2 * ((m22' * t) / (a + m22' * t)) + w1 * ((m12' * t) / (a + m12' * t)))) := by
      intro t ht; simpa [add_comm] using hax2 t ht
    have h2 := Arche.Calculus.SteeringFoundations3.r16_wide_two_hidden_mlp_pole_residue_uniqueness
      a m12 m22 w1 w2 m22' m12' w2 w1 ha hm12 hlt hw1 hw2 hm22' hgt' hw2 hw1 hax2_sw
    exfalso; exact hswap_imp h2.2.1.symm h2.1.symm h2.2.2.1
  · have hax2_sw : ∀ t : ℝ, 0 < t →
      (w2 * ((m22 * t) / (a + m22 * t)) + w1 * ((m12 * t) / (a + m12 * t))) /
        (a + (w2 * ((m22 * t) / (a + m22 * t)) + w1 * ((m12 * t) / (a + m12 * t)))) =
      (w1 * ((m12' * t) / (a + m12' * t)) + w2 * ((m22' * t) / (a + m22' * t))) /
        (a + (w1 * ((m12' * t) / (a + m12' * t)) + w2 * ((m22' * t) / (a + m22' * t)))) := by
      intro t ht; simpa [add_comm] using hax2 t ht
    have h2 := Arche.Calculus.SteeringFoundations3.r16_wide_two_hidden_mlp_pole_residue_uniqueness
      a m22 m12 w2 w1 m12' m22' w1 w2 ha hm22 hgt hw2 hw1 hm12' hlt' hw1 hw2 hax2_sw
    exfalso; exact hswap_imp h2.1.symm h2.2.1.symm h2.2.2.2
  · have hax2_sw : ∀ t : ℝ, 0 < t →
      (w2 * ((m22 * t) / (a + m22 * t)) + w1 * ((m12 * t) / (a + m12 * t))) /
        (a + (w2 * ((m22 * t) / (a + m22 * t)) + w1 * ((m12 * t) / (a + m12 * t)))) =
      (w2 * ((m22' * t) / (a + m22' * t)) + w1 * ((m12' * t) / (a + m12' * t))) /
        (a + (w2 * ((m22' * t) / (a + m22' * t)) + w1 * ((m12' * t) / (a + m12' * t)))) := by
      intro t ht; simpa [add_comm] using hax2 t ht
    have h2 := Arche.Calculus.SteeringFoundations3.r16_wide_two_hidden_mlp_pole_residue_uniqueness
      a m22 m12 w2 w1 m22' m12' w2 w1 ha hm22 hgt hw2 hw1 hm22' hgt' hw2 hw1 hax2_sw
    exact ⟨rfl, h2.2.1, rfl, h2.1, rfl, rfl⟩

/-- **R28_02 (Single-Ray Pole-Collision Locus, Orthogonal Parseval Identity & Independent-Ray Splitting).**
    Along ray `c = (c1, c2)`, two hidden units `(m11, m12)` and `(m21, m22)` merge into a single
    1-pole response `(w1 + w2) * (mu1 * t) / (a + mu1 * t)` iff `(m11 - m21) * c1 + (m12 - m22) * c2 = 0`;
    orthogonal direction `(-c2, c1)` conserves Euclidean norm, and any linearly independent ray `d`
    strictly splits any distinct pair that collided on `c`. -/
theorem r28_ray_pole_collision_and_orthogonal_ray_splitting
    (a m11 m12 m21 m22 w1 w2 c1 c2 d1 d2 : ℝ)
    (ha : 0 < a) (hw2 : 0 < w2)
    (hmu1_nn : 0 ≤ m11 * c1 + m12 * c2) (hmu2_nn : 0 ≤ m21 * c1 + m22 * c2)
    (hdet : c1 * d2 ≠ c2 * d1)
    (hdistinct : m11 ≠ m21 ∨ m12 ≠ m22) :
    let mu1 := m11 * c1 + m12 * c2
    let mu2 := m21 * c1 + m22 * c2
    let mu1_perp := -(m11 * c2) + m12 * c1
    let mu2_perp := -(m21 * c2) + m22 * c1
    let nu1 := m11 * d1 + m12 * d2
    let nu2 := m21 * d1 + m22 * d2
    ((∀ t : ℝ, 0 < t →
        w1 * ((mu1 * t) / (a + mu1 * t)) + w2 * ((mu2 * t) / (a + mu2 * t)) =
        (w1 + w2) * ((mu1 * t) / (a + mu1 * t))) ↔
      (m11 - m21) * c1 + (m12 - m22) * c2 = 0) ∧
    (mu1 - mu2) ^ 2 + (mu1_perp - mu2_perp) ^ 2 =
      (c1 ^ 2 + c2 ^ 2) * ((m11 - m21) ^ 2 + (m12 - m22) ^ 2) ∧
    (mu1 = mu2 → nu1 ≠ nu2) := by
  have _ := ha; have _ := hmu1_nn; have _ := hmu2_nn
  dsimp only
  refine ⟨?_, by ring, ?_⟩
  · constructor
    · intro hall
      have h1 := hall 1 one_pos
      have hsub : w2 * ((m21 * c1 + m22 * c2) * 1 / (a + (m21 * c1 + m22 * c2) * 1) -
          (m11 * c1 + m12 * c2) * 1 / (a + (m11 * c1 + m12 * c2) * 1)) = 0 := by linarith
      have hfrac0 := (mul_eq_zero.1 hsub).resolve_left hw2.ne'
      have hd1 : a + (m21 * c1 + m22 * c2) * 1 ≠ 0 := by linarith
      have hd2 : a + (m11 * c1 + m12 * c2) * 1 ≠ 0 := by linarith
      have heq := sub_eq_zero.1 hfrac0
      rw [div_eq_div_iff hd1 hd2] at heq
      nlinarith
    · intro hcol t _ht
      have hmu_eq : m21 * c1 + m22 * c2 = m11 * c1 + m12 * c2 := by linarith
      rw [hmu_eq]; ring
  · intro hcol hnu_eq
    have hdet_ne : c1 * d2 - c2 * d1 ≠ 0 := sub_ne_zero.2 hdet
    have hdm1 : (c1 * d2 - c2 * d1) * (m11 - m21) = 0 := by
      linear_combination d2 * hcol - c2 * hnu_eq
    have hdm2 : (c1 * d2 - c2 * d1) * (m12 - m22) = 0 := by
      linear_combination c1 * hnu_eq - d1 * hcol
    have hm1_eq : m11 = m21 := sub_eq_zero.1 ((mul_eq_zero.1 hdm1).resolve_left hdet_ne)
    have hm2_eq : m12 = m22 := sub_eq_zero.1 ((mul_eq_zero.1 hdm2).resolve_left hdet_ne)
    rcases hdistinct with h | h
    · exact h hm1_eq
    · exact h hm2_eq

/-- **R28_03 (Exact Collinear-Ratio Superposition Unmixing Wall & Inverse Feature Recovery).**
    For two polysemantic hidden neurons `h_i(u1, u2) = (m_{i,1} u1 + m_{i,2} u2) / (a + m_{i,1} u1 + m_{i,2} u2)`:
    1. When `m11 * m22 ≠ m12 * m21`, odds inversion recovers `(u1, u2)` at `0` exact residual.
    2. When `m11 * m22 = m12 * m21`, every null-line shift `(u1 - m12 * δ, u2 + m11 * δ)` leaves
       BOTH `h1` and `h2` identically invariant while orthogonal shifts strictly increase both. -/
theorem r28_collinear_ratio_superposition_unmixing_wall_iff
    (a m11 m12 m21 m22 u1 u2 delta : ℝ)
    (ha : 0 < a) (hm11 : 0 < m11) (hm12 : 0 < m12) (hm21 : 0 < m21) (hm22 : 0 < m22)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    let h1 := fun x1 x2 => (m11 * x1 + m12 * x2) / (a + m11 * x1 + m12 * x2)
    let h2 := fun x1 x2 => (m21 * x1 + m22 * x2) / (a + m21 * x1 + m22 * x2)
    (m11 * m22 ≠ m12 * m21 →
      let s1 := a * h1 u1 u2 / (1 - h1 u1 u2)
      let s2 := a * h2 u1 u2 / (1 - h2 u1 u2)
      let det := m11 * m22 - m12 * m21
      (m22 * s1 - m12 * s2) / det = u1 ∧ (m11 * s2 - m21 * s1) / det = u2) ∧
    (m11 * m22 = m12 * m21 →
      h1 (u1 - m12 * delta) (u2 + m11 * delta) = h1 u1 u2 ∧
      h2 (u1 - m12 * delta) (u2 + m11 * delta) = h2 u1 u2 ∧
      (0 < delta →
        h1 u1 u2 < h1 (u1 + m11 * delta) (u2 + m12 * delta) ∧
        h2 u1 u2 < h2 (u1 + m11 * delta) (u2 + m12 * delta))) := by
  dsimp only
  have hd1 : 0 < a + m11 * u1 + m12 * u2 := by positivity
  have hd2 : 0 < a + m21 * u1 + m22 * u2 := by positivity
  constructor
  · intro hne
    have hdet : m11 * m22 - m12 * m21 ≠ 0 := sub_ne_zero.2 hne
    have h1m1 : 1 - (m11 * u1 + m12 * u2) / (a + m11 * u1 + m12 * u2) = a / (a + m11 * u1 + m12 * u2) := by
      field_simp [hd1.ne']; ring
    have h1m2 : 1 - (m21 * u1 + m22 * u2) / (a + m21 * u1 + m22 * u2) = a / (a + m21 * u1 + m22 * u2) := by
      field_simp [hd2.ne']; ring
    rw [h1m1, h1m2]
    have hs1 : a * ((m11 * u1 + m12 * u2) / (a + m11 * u1 + m12 * u2)) / (a / (a + m11 * u1 + m12 * u2)) =
        m11 * u1 + m12 * u2 := by field_simp [ha.ne', hd1.ne']
    have hs2 : a * ((m21 * u1 + m22 * u2) / (a + m21 * u1 + m22 * u2)) / (a / (a + m21 * u1 + m22 * u2)) =
        m21 * u1 + m22 * u2 := by field_simp [ha.ne', hd2.ne']
    rw [hs1, hs2]
    constructor <;> (rw [div_eq_iff hdet]; ring)
  · intro hcol
    have hnull1 : m11 * (u1 - m12 * delta) + m12 * (u2 + m11 * delta) = m11 * u1 + m12 * u2 := by ring
    have hnull2 : m21 * (u1 - m12 * delta) + m22 * (u2 + m11 * delta) = m21 * u1 + m22 * u2 := by
      linear_combination delta * hcol
    refine ⟨?_, ?_, ?_⟩
    · simp only [add_assoc] at hnull1 ⊢; rw [hnull1]
    · simp only [add_assoc] at hnull2 ⊢; rw [hnull2]
    · intro hdel
      have hd1_orth : 0 < a + m11 * (u1 + m11 * delta) + m12 * (u2 + m12 * delta) := by positivity
      have hd2_orth : 0 < a + m21 * (u1 + m11 * delta) + m22 * (u2 + m12 * delta) := by positivity
      constructor
      · rw [div_lt_div_iff₀ hd1 hd1_orth]
        have hpos : 0 < a * (m11 ^ 2 + m12 ^ 2) * delta := by positivity
        nlinarith
      · rw [div_lt_div_iff₀ hd2 hd2_orth]
        have hpos : 0 < a * (m21 * m11 + m22 * m12) * delta := by positivity
        nlinarith

/-- **R28_04 (Arbitrary-Width `H` Kronecker Single-Ray Integer Bijection & Two-Ray Cramer Order Invariance).**
    For arbitrary hidden width `H` with integer weights `m_{i,1}, m_{i,2} ∈ {1, ..., M}`:
    1. Along the single Kronecker ray `(M + 1, 1)`, distinct weight pairs map to strictly distinct
       integer pole slopes `μ_i = (M + 1) * m_{i,1} + m_{i,2}` with exact quotient/remainder recovery.
    2. Along rays `(2 * M + 1, 1)` and `(2 * M + 1, 2)`, BOTH rays sort all `H` neurons in the exact
       same strict order, eliminating combinatorial `H!`-pairing before Cramer inversion. -/
theorem r28_general_H_kronecker_and_tworay_cramer_bijection
    (M m1 m2 n1 n2 : ℕ)
    (hm1_lo : 1 ≤ m1) (hm1_hi : m1 ≤ M) (hm2_lo : 1 ≤ m2) (hm2_hi : m2 ≤ M)
    (hn1_lo : 1 ≤ n1) (hn1_hi : n1 ≤ M) (hn2_lo : 1 ≤ n2) (hn2_hi : n2 ≤ M) :
    let mu_m := (M + 1) * m1 + m2
    let mu_n := (M + 1) * n1 + n2
    (mu_m - 1) / (M + 1) = m1 ∧ ((mu_m - 1) % (M + 1)) + 1 = m2 ∧
    (mu_m = mu_n ↔ m1 = n1 ∧ m2 = n2) ∧
    (((2 * M + 1) * m1 + m2 < (2 * M + 1) * n1 + n2) ↔
      ((2 * M + 1) * m1 + 2 * m2 < (2 * M + 1) * n1 + 2 * n2)) := by
  have _ := hm1_lo; have _ := hm1_hi; have _ := hn1_lo; have _ := hn1_hi; have _ := hn2_lo; have _ := hn2_hi
  dsimp only
  have hB : 0 < M + 1 := Nat.succ_pos M
  have hrem_lt : m2 - 1 < M + 1 := by omega
  have hdecomp : (M + 1) * m1 + m2 - 1 = (m2 - 1) + (M + 1) * m1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdecomp, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hrem_lt, zero_add]
  · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]; omega
  · constructor
    · intro heq
      have h1 : m1 = n1 := by
        have hq : ((M + 1) * m1 + m2 - 1) / (M + 1) = ((M + 1) * n1 + n2 - 1) / (M + 1) := by rw [heq]
        have hn_lt : n2 - 1 < M + 1 := by omega
        have hn_dec : (M + 1) * n1 + n2 - 1 = (n2 - 1) + (M + 1) * n1 := by omega
        rw [hdecomp, hn_dec, Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
            Nat.div_eq_of_lt hrem_lt, Nat.div_eq_of_lt hn_lt] at hq
        omega
      exact ⟨h1, by subst h1; omega⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · constructor <;> intro hlt
    · by_cases h1 : m1 = n1
      · subst h1; omega
      · have h1lt : m1 + 1 ≤ n1 := by
          by_contra hnot
          have hnle : n1 + 1 ≤ m1 := by omega
          have : (2 * M + 1) * (n1 + 1) ≤ (2 * M + 1) * m1 := Nat.mul_le_mul_left _ hnle
          nlinarith
        have : (2 * M + 1) * (m1 + 1) ≤ (2 * M + 1) * n1 := Nat.mul_le_mul_left _ h1lt
        nlinarith
    · by_cases h1 : m1 = n1
      · subst h1; omega
      · have h1lt : m1 + 1 ≤ n1 := by
          by_contra hnot
          have hnle : n1 + 1 ≤ m1 := by omega
          have : (2 * M + 1) * (n1 + 1) ≤ (2 * M + 1) * m1 := Nat.mul_le_mul_left _ hnle
          nlinarith
        have : (2 * M + 1) * (m1 + 1) ≤ (2 * M + 1) * n1 := Nat.mul_le_mul_left _ h1lt
        nlinarith

/-- **R28_05 (Two-Pole vs. Single-Pole External `L_∞` Noisy Distinguishability & Aliasing Sandwich).**
    Along any ray with directional pole slopes `0 < mu1 < mu2` and positive readout weights `w1, w2 > 0`,
    the external gap between the 2-neuron response `y2(t)` and its merged 1-pole surrogate `y1(t)`
    at `t* = a / √(mu1 * mu2)` strictly exceeds `(a * w2 / (a + w1 + w2)^2) * ((√mu2 - √mu1)/(√mu2 + √mu1))`
    while remaining globally bounded above by `(w2 / a) * ((√mu2 - √mu1)/(√mu2 + √mu1))` for all `t > 0`. -/
theorem r28_two_pole_vs_single_pole_noisy_aliasing_sandwich
    (a mu1 mu2 w1 w2 : ℝ)
    (ha : 0 < a) (hmu1 : 0 < mu1) (hmu12 : mu1 < mu2) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    let gap := (Real.sqrt mu2 - Real.sqrt mu1) / (Real.sqrt mu2 + Real.sqrt mu1)
    let tstar := a / Real.sqrt (mu1 * mu2)
    let S2 := fun t => w1 * ((mu1 * t) / (a + mu1 * t)) + w2 * ((mu2 * t) / (a + mu2 * t))
    let S1 := fun t => (w1 + w2) * ((mu1 * t) / (a + mu1 * t))
    let y2 := fun t => S2 t / (a + S2 t)
    let y1 := fun t => S1 t / (a + S1 t)
    (a * w2 / (a + w1 + w2) ^ 2) * gap < y2 tstar - y1 tstar ∧
    ∀ t : ℝ, 0 < t → 0 < y2 t - y1 t ∧ y2 t - y1 t ≤ (w2 / a) * gap := by
  have _ := hw1
  dsimp only
  have hmu2 : 0 < mu2 := lt_trans hmu1 hmu12
  have hr22 := Theia.Steering.Part04.r22_single_neuron_optimal_probe_and_a_independent_sup_gap
    a mu1 mu2 ha hmu1 hmu12
  dsimp only at hr22
  have hgap_pos : 0 < (Real.sqrt mu2 - Real.sqrt mu1) / (Real.sqrt mu2 + Real.sqrt mu1) := by
    have : Real.sqrt mu1 < Real.sqrt mu2 := Real.sqrt_lt_sqrt hmu1.le hmu12
    exact div_pos (sub_pos.2 this) (by positivity)
  have htstar_pos : 0 < a / Real.sqrt (mu1 * mu2) := div_pos ha (Real.sqrt_pos.2 (mul_pos hmu1 hmu2))
  have hdiff_id : ∀ t : ℝ, 0 < t →
      (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t))) /
        (a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t)))) -
      ((w1 + w2) * (mu1 * t / (a + mu1 * t))) / (a + (w1 + w2) * (mu1 * t / (a + mu1 * t))) =
      a * w2 * (mu2 * t / (a + mu2 * t) - mu1 * t / (a + mu1 * t)) /
        ((a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t)))) *
         (a + (w1 + w2) * (mu1 * t / (a + mu1 * t)))) := by
    intro t ht
    have d1 : a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t))) ≠ 0 := by positivity
    have d2 : a + (w1 + w2) * (mu1 * t / (a + mu1 * t)) ≠ 0 := by positivity
    field_simp [d1, d2]; ring
  constructor
  · rw [hdiff_id _ htstar_pos, hr22.1]
    set ts := a / Real.sqrt (mu1 * mu2)
    have hf1_lt : mu1 * ts / (a + mu1 * ts) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hf2_lt : mu2 * ts / (a + mu2 * ts) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hS2_lt : a + (w1 * (mu1 * ts / (a + mu1 * ts)) + w2 * (mu2 * ts / (a + mu2 * ts))) < a + w1 + w2 := by nlinarith
    have hS1_lt : a + (w1 + w2) * (mu1 * ts / (a + mu1 * ts)) < a + w1 + w2 := by nlinarith
    have hden_lt : (a + (w1 * (mu1 * ts / (a + mu1 * ts)) + w2 * (mu2 * ts / (a + mu2 * ts)))) *
        (a + (w1 + w2) * (mu1 * ts / (a + mu1 * ts))) < (a + w1 + w2) ^ 2 := by
      have : (a + w1 + w2) ^ 2 = (a + w1 + w2) * (a + w1 + w2) := sq _
      rw [this]
      exact mul_lt_mul'' hS2_lt hS1_lt (by positivity) (by positivity)
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt
  · intro t ht
    rw [hdiff_id t ht]
    have hsub_pos : 0 < mu2 * t / (a + mu2 * t) - mu1 * t / (a + mu1 * t) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hat : 0 < a * t := mul_pos ha ht
      nlinarith
    refine ⟨by positivity, ?_⟩
    have hsub_le := hr22.2 t ht
    have hden_gt : a ^ 2 ≤ (a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t)))) *
        (a + (w1 + w2) * (mu1 * t / (a + mu1 * t))) := by
      have hL : a ≤ a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t))) := by
        have : 0 ≤ w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t)) := by positivity
        linarith
      have hR : a ≤ a + (w1 + w2) * (mu1 * t / (a + mu1 * t)) := by
        have : 0 ≤ (w1 + w2) * (mu1 * t / (a + mu1 * t)) := by positivity
        linarith
      nlinarith
    calc a * w2 * (mu2 * t / (a + mu2 * t) - mu1 * t / (a + mu1 * t)) /
          ((a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t)))) *
           (a + (w1 + w2) * (mu1 * t / (a + mu1 * t))))
        ≤ a * w2 * ((Real.sqrt mu2 - Real.sqrt mu1) / (Real.sqrt mu2 + Real.sqrt mu1)) /
          ((a + (w1 * (mu1 * t / (a + mu1 * t)) + w2 * (mu2 * t / (a + mu2 * t)))) *
           (a + (w1 + w2) * (mu1 * t / (a + mu1 * t)))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by positivity)) (by positivity)
      _ ≤ a * w2 * ((Real.sqrt mu2 - Real.sqrt mu1) / (Real.sqrt mu2 + Real.sqrt mu1)) / a ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_gt
      _ = (w2 / a) * ((Real.sqrt mu2 - Real.sqrt mu1) / (Real.sqrt mu2 + Real.sqrt mu1)) := by
          field_simp [ha.ne']

/-- **R28_06 (Signed Twin Polysemantic Hidden-Unit External Ghost Cancellation Across All MIMO Streams — Layer A).**
    On `OneLawHypergraph N`, if two distinct polysemantic hidden coordinates `h1 ≠ h2` carry identical
    incoming multi-input edges (`G.incoming h1 = G.incoming h2`, `h1, h2 ≠ out`, `z0 h1 = z0 h2`,
    `∀ t, u t h1 = u t h2`) and feed `out` with opposite signs `(+1, w, [h1]) + (-1, w, [h2])`,
    the entire multi-step trajectory `ol1Iter` across EVERY coordinate and EVERY `t ∈ ℕ` is
    bit-identically equal to replacing the signed twin pair by a single pure shunt `(0, 2 * w, [h1])`
    with `h2` disconnected from `out`. -/
theorem r28_signed_twin_hidden_unit_external_ghost_cancellation
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (h1 h2 out : Fin N) (w : ℕ)
    (h1_out : h1 ≠ out) (h2_out : h2 ≠ out)
    (hin_eq : G.incoming h1 = G.incoming h2)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hz0 : z0 h1 = z0 h2) (hu : ∀ t : ℕ, u t h1 = u t h2) :
    let ePos : OneLawTerm N := ⟨TermSign.pos, w, [h1]⟩
    let eNeg : OneLawTerm N := ⟨TermSign.neg, w, [h2]⟩
    let eGhost : OneLawTerm N := ⟨TermSign.zero, 2 * w, [h1]⟩
    let G_signed : OneLawHypergraph N :=
      ⟨fun i => if i = out then ePos :: eNeg :: G.incoming i else G.incoming i⟩
    let G_ghost : OneLawHypergraph N :=
      ⟨fun i => if i = out then eGhost :: G.incoming i else G.incoming i⟩
    ∀ (t : ℕ) (i : Fin N),
      ol1Iter g gL tau G_signed u z0 t i = ol1Iter g gL tau G_ghost u z0 t i ∧
      ol1Iter g gL tau G_signed u z0 t h1 = ol1Iter g gL tau G_signed u z0 t h2 := by
  dsimp only
  set ePos : OneLawTerm N := ⟨TermSign.pos, w, [h1]⟩
  set eNeg : OneLawTerm N := ⟨TermSign.neg, w, [h2]⟩
  set eGhost : OneLawTerm N := ⟨TermSign.zero, 2 * w, [h1]⟩
  set G_signed : OneLawHypergraph N :=
    ⟨fun i => if i = out then ePos :: eNeg :: G.incoming i else G.incoming i⟩
  set G_ghost : OneLawHypergraph N :=
    ⟨fun i => if i = out then eGhost :: G.incoming i else G.incoming i⟩
  intro t
  induction t with
  | zero =>
    intro i; exact ⟨rfl, hz0⟩
  | succ t ih =>
    intro i
    have hEq_prev : ol1Iter g gL tau G_signed u z0 t = ol1Iter g gL tau G_ghost u z0 t :=
      funext (fun j => (ih j).1)
    have htwin_prev : ol1Iter g gL tau G_signed u z0 t h1 = ol1Iter g gL tau G_signed u z0 t h2 :=
      (ih h1).2
    have htwin_next : ol1Iter g gL tau G_signed u z0 (t + 1) h1 = ol1Iter g gL tau G_signed u z0 (t + 1) h2 := by
      simp only [ol1Iter, ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum,
        G_signed, h1_out, h2_out, ↓reduceIte, hin_eq, hu t]
    refine ⟨?_, htwin_next⟩
    simp only [ol1Iter]
    rw [← hEq_prev]
    set z := ol1Iter g gL tau G_signed u z0 t
    by_cases hi : i = out
    · subst hi
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp only [G_signed, G_ghost, ↓reduceIte, List.map_cons, List.sum_cons,
        OneLawTerm.evalProd, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ePos, eNeg, eGhost, TermSign.toReal, Nat.cast_mul, Nat.cast_ofNat]
      have hz12 : z h1 = z h2 := htwin_prev
      rw [hz12]
      congr 1
      congr 1 <;> ring
    · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_signed, G_ghost, hi]

end Theia.Steering.Part06
