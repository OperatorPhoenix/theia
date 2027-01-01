import Mathlib
import Theia.Steering.Part08
import Arche.Core.Async

/-!
# One-Law Steering Foundations — Part 9 (`Rungs 36–39`: Passive Memristive Kirchhoff Crossbars & Zero-Dark-Power Joule Law, Clockless Byzantine Fault-Tolerant Quorums, Positive-Cone Polymatrix Shunt Games, and Spatial Turing / Pinned Domain-Wall Morphogenesis)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing Parts 1–8 (`211` theorems across Rungs 0–35, leaving `Part1..Part8` line numbers
permanently frozen) into:
- **Rung 36:** Constructive passive two-rail (`+1V`, `0V`) Kirchhoff conductance divider equivalence
  with `ol1Target`, photonic gain-saturation realization, Thomson minimum Joule heat & zero-dark-power
  standby, and ratiometric thermal invariance + fan-in-independent mismatch ceiling
  (`r36_passive_kirchhoff_divider_exact_ol1Target_equivalence` (`Layer A`),
  `r36_signed_negative_edge_passive_kirchhoff_impossibility` (`Layer A`),
  `r36_thomson_minimum_joule_heat_and_zero_dark_power_identity`,
  `r36_signed_balanced_pair_standing_joule_burn_vs_zero_power_shunt` (`Layer A`),
  `r36_optical_saturable_gain_and_activity_accelerated_bandwidth`,
  `r36_ratiometric_thermal_invariance_and_fanin_independent_mismatch_bound`).
- **Rung 37:** Clockless asynchronous Byzantine fault-tolerant (`BFT`) `3f + 1` quorum agreement vs.
  `N ≤ 3f` equivocation split-brain wall
  (`r37_bft_quorum_all_time_async_zero_consensus_under_unbounded_traitors` (`Layer A`),
  `r37_bft_pure_excitatory_hypergraph_global_state_monotonicity` (`Layer A`),
  `r37_bft_quorum_all_time_async_one_consensus_under_arbitrary_byzantine_churn` (`Layer A`),
  `r37_bft_3f_plus_1_quorum_intersection_and_3f_impossibility_wall`,
  `r37_bft_canonical_3of4_margin_vs_3f_split_brain_converse` (`Layer B`),
  `r37_bft_straggler_one_tick_resynchronization_to_honest_quorum` (`Layer A`)).
- **Rung 38:** Positive-cone polymatrix shunt games (`0` 2-player Period-2, `g / (4 g_L)` contraction,
  `(z_1 / z_2)^2` Newton dominance squaring) vs. signed Rock-Paper-Scissors `[0, 1)^3` Period-6 limit cycles
  (`r38_two_player_positive_cone_shunt_game_unique_nash_zero_period2`,
  `r38_n_player_polymatrix_shunt_game_global_contraction_bans_cycles`,
  `r38_quadratic_wta_shunt_game_newton_dominance_doubling_and_no_tie_latch`,
  `r38_positive_cone_cyclic_3player_shunt_ring_contractive_nash_stability` (`Layer A`),
  `r38_signed_rps_nonnegative_period6_limit_cycle_at_canonical_tau` (`Layer A`),
  `r38_signed_rps_zero_pure_boolean_equilibrium_across_all_8_corners` (`Layer A`)).
- **Rung 39:** Positive-cone spatial Turing stripes / 2D checkerboards & pinned domain-wall morphogenesis
  (`r39_independent_set_turing_stripe_all_time_exact_stationarity` (`Layer A`),
  `r39_pinned_domain_wall_zero_diffusive_exterior_invasion` (`Layer A`),
  `r39_spatial_shunt_band_cocalcification_collapse_vs_pinned_dimer_iff`,
  `r39_lateral_shunt_widens_valley_separatrix_and_scrubs_perturbations` (`Layer B`),
  `r39_linear_diffusive_coupling_destroys_domain_wall_pinning_iff` (`Layer B`),
  `r39_excessive_longrange_shunt_flooding_global_extinction`).

All `24` theorems (`235` cumulative across Parts 1–9, `45` Layer-A `OneLawHypergraph` theorems)
rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Steering.Part09
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part06

/-!
## §1. Rung 36 — Passive Memristive Kirchhoff Crossbars, Photonic Saturation & Zero-Dark-Power Joule Law
-/

/-- Passive `+1V` rail conductance `G_pos,i(u, z)` of a positive-cone `OneLawHypergraph` node (`R36_01`). -/
def kirchhoffPosCond {N : ℕ} (g : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N) : ℝ :=
  u i + g * ((G.incoming i).map fun e =>
    if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum

/-- Passive `0V` ground rail conductance `G_gnd,i(z)` (leak `g_L` + `s_e = 0` shunts) (`R36_01`). -/
def kirchhoffGndCond {N : ℕ} (g gL : ℝ) (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  gL + g * ((G.incoming i).map fun e =>
    if e.sign = TermSign.zero then (e.mult : ℝ) * e.evalProd z else 0).sum

/-- **R36_01 (Constructive Two-Rail Passive Kirchhoff Divider Equivalence on `OneLawHypergraph` — Layer A).**
    On any pure positive-cone `OneLawHypergraph N` (`e.sign ≠ .neg`, `z ≥ 0`, `u i ≥ 0`, `g ≥ 0`, `gL > 0`),
    the passive `+1V` conductance `kirchhoffPosCond` is non-negative, the `0V` ground conductance
    `kirchhoffGndCond` is strictly positive, and Kirchhoff's Current Law
    `G_pos * (1 - V) - G_gnd * V = 0` holds **if and only if** `V = ol1Target g gL G u z i ∈ [0, 1)`. -/
theorem r36_passive_kirchhoff_divider_exact_ol1Target_equivalence
    {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL)
    (u z : Fin N → ℝ) (i : Fin N)
    (hu : 0 ≤ u i) (hz : ∀ j : Fin N, 0 ≤ z j)
    (hpos : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    let G_pos := kirchhoffPosCond g G u z i
    let G_gnd := kirchhoffGndCond g gL G z i
    0 ≤ G_pos ∧ 0 < G_gnd ∧
    0 ≤ ol1Target g gL G u z i ∧ ol1Target g gL G u z i < 1 ∧
    ∀ V : ℝ, G_pos * (1 - V) - G_gnd * V = 0 ↔ V = ol1Target g gL G u z i := by
  have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z :=
    fun e => List.prod_nonneg (fun x hx => by
      rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
      exact hz j)
  have hlist : ∀ es : List (OneLawTerm N), (∀ e ∈ es, e.sign ≠ TermSign.neg) →
      0 ≤ (es.map fun e => if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum ∧
      0 ≤ (es.map fun e => if e.sign = TermSign.zero then (e.mult : ℝ) * e.evalProd z else 0).sum ∧
      (es.map fun e => if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum =
        (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum ∧
      (es.map fun e => if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum +
        (es.map fun e => if e.sign = TermSign.zero then (e.mult : ℝ) * e.evalProd z else 0).sum =
        (es.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum := by
    intro es hes
    induction es with
    | nil => simp
    | cons e tl ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
      have hne := hes e List.mem_cons_self
      have hep := hprod_nn e
      have habs : |e.evalProd z| = e.evalProd z := abs_of_nonneg hep
      have hme : 0 ≤ (e.mult : ℝ) * e.evalProd z := mul_nonneg (Nat.cast_nonneg _) hep
      simp only [List.map_cons, List.sum_cons]
      cases hs : e.sign
      · exact False.elim (hne hs)
      · rw [show TermSign.zero.toReal = 0 from rfl, habs]
        simp only [↓reduceIte, reduceCtorEq]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [show TermSign.pos.toReal = 1 from rfl, habs]
        simp only [↓reduceIte, reduceCtorEq]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hp_nn, hg_nn, hp_eq, hsum_eq⟩ := hlist (G.incoming i) hpos
  dsimp only
  have hGp_nn : 0 ≤ kirchhoffPosCond g G u z i := by
    unfold kirchhoffPosCond; positivity
  have hGg_pos : 0 < kirchhoffGndCond g gL G z i := by
    unfold kirchhoffGndCond; positivity
  have hGp_val : kirchhoffPosCond g G u z i = u i + g * G.signedSum z i := by
    unfold kirchhoffPosCond OneLawHypergraph.signedSum
    rw [hp_eq]
  have hGtot_val : kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i =
      gL + |u i| + g * G.denomSum z i := by
    unfold kirchhoffPosCond kirchhoffGndCond OneLawHypergraph.denomSum
    rw [abs_of_nonneg hu, ← hsum_eq]
    ring
  have htot_pos : 0 < kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i := by linarith
  have htarg_eq : ol1Target g gL G u z i =
      kirchhoffPosCond g G u z i / (kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i) := by
    unfold ol1Target
    rw [← hGp_val, ← hGtot_val]
  refine ⟨hGp_nn, hGg_pos, ?_, ?_, ?_⟩
  · rw [htarg_eq]; exact div_nonneg hGp_nn htot_pos.le
  · rw [htarg_eq, div_lt_one htot_pos]; linarith
  · intro V
    rw [htarg_eq]
    constructor
    · intro hkcl
      have hmul : V * (kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i) =
          kirchhoffPosCond g G u z i := by linarith
      exact (eq_div_iff htot_pos.ne').2 hmul
    · rintro rfl
      field_simp [htot_pos.ne']
      ring

/-- **R36_02 (Signed Negative-Edge Passive `[0V, +1V]` Kirchhoff Realizability Impossibility — Layer A).**
    Conversely, on `OneLawHypergraph N` (`0 ≤ g`, `0 < gL`), whenever net signed excitation is negative
    (`u i + g * G.signedSum z i < 0`, e.g. an active `TermSign.neg` edge at `u i = 0`),
    `ol1Target g gL G u z i < 0`, and **NO passive non-negative `[0V, +1V]` conductance divider**
    (`0 ≤ G_pos, 0 ≤ G_gnd, 0 < G_pos + G_gnd`) can realize `V = ol1Target g gL G u z i` at KCL equilibrium. -/
theorem r36_signed_negative_edge_passive_kirchhoff_impossibility
    {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL)
    (u z : Fin N → ℝ) (i : Fin N)
    (hneg : u i + g * G.signedSum z i < 0) :
    ol1Target g gL G u z i < 0 ∧
    ∀ G_pos G_gnd : ℝ, 0 ≤ G_pos → 0 ≤ G_gnd → 0 < G_pos + G_gnd →
      G_pos * (1 - ol1Target g gL G u z i) - G_gnd * ol1Target g gL G u z i ≠ 0 := by
  have hD : 0 ≤ G.denomSum z i := denomSum_nonneg G z i
  have hden : 0 < gL + |u i| + g * G.denomSum z i := by
    have : 0 ≤ |u i| := abs_nonneg (u i)
    positivity
  have htarg_neg : ol1Target g gL G u z i < 0 := div_neg_of_neg_of_pos hneg hden
  refine ⟨htarg_neg, fun G_pos G_gnd hGp _hGg hGtot => ?_⟩
  have hpos_cur : 0 < G_pos * (1 - ol1Target g gL G u z i) - G_gnd * ol1Target g gL G u z i := by
    have hid : G_pos * (1 - ol1Target g gL G u z i) - G_gnd * ol1Target g gL G u z i =
        G_pos + (G_pos + G_gnd) * (-ol1Target g gL G u z i) := by ring
    rw [hid]
    have hneg_pos : 0 < -ol1Target g gL G u z i := neg_pos.2 htarg_neg
    have hprod : 0 < (G_pos + G_gnd) * (-ol1Target g gL G u z i) := mul_pos hGtot hneg_pos
    linarith
  exact hpos_cur.ne'

/-- **R36_03 (Thomson Minimum Joule Heat Principle, Miracle Two-Rail Power Identity & Zero Dark Power — Layer C).**
    For any passive two-rail conductance divider (`0 ≤ G_pos, 0 < G_gnd`, `G_tot = G_pos + G_gnd`,
    equilibrium `V_star = G_pos / G_tot`, total branch Joule dissipation `P(V) = (1 - V)^2 * G_pos + V^2 * G_gnd`):
    1. **Thomson Variational Minimum:** `P(V) - P(V_star) = G_tot * (V - V_star)^2` for all `V ∈ ℝ`;
    2. **Miracle Two-Rail Joule Identity:** `P(V_star) = (G_pos * G_gnd) / G_tot = V_star * (1 - V_star) * G_tot`;
    3. **Quarter-Conductance Thermal Ceiling:** `0 ≤ P(V_star) ≤ G_tot / 4`;
    4. **Exact Zero-Dark-Power Standby:** `P(V_star) = 0 ↔ G_pos = 0` (even when `G_gnd ≫ 0`!). -/
theorem r36_thomson_minimum_joule_heat_and_zero_dark_power_identity
    (G_pos G_gnd V : ℝ) (hGp : 0 ≤ G_pos) (hGg : 0 < G_gnd) :
    let G_tot := G_pos + G_gnd
    let V_star := G_pos / G_tot
    let P := fun v => (1 - v) ^ 2 * G_pos + v ^ 2 * G_gnd
    P V - P V_star = G_tot * (V - V_star) ^ 2 ∧
    P V_star = (G_pos * G_gnd) / G_tot ∧
    P V_star = V_star * (1 - V_star) * G_tot ∧
    0 ≤ P V_star ∧ P V_star ≤ G_tot / 4 ∧
    (P V_star = 0 ↔ G_pos = 0) := by
  dsimp only
  have htot : 0 < G_pos + G_gnd := by linarith
  have hpar : (1 - G_pos / (G_pos + G_gnd)) ^ 2 * G_pos + (G_pos / (G_pos + G_gnd)) ^ 2 * G_gnd =
      (G_pos * G_gnd) / (G_pos + G_gnd) := by
    field_simp [htot.ne']; ring
  have hcomp : (G_pos * G_gnd) / (G_pos + G_gnd) =
      (G_pos / (G_pos + G_gnd)) * (1 - G_pos / (G_pos + G_gnd)) * (G_pos + G_gnd) := by
    field_simp [htot.ne']; ring
  refine ⟨?_, hpar, hpar.trans hcomp, ?_, ?_, ?_⟩
  · field_simp [htot.ne']; ring
  · rw [hpar]; exact div_nonneg (mul_nonneg hGp hGg.le) htot.le
  · rw [hpar]
    rw [div_le_div_iff₀ htot (by norm_num : (0 : ℝ) < 4)]
    have hsq : 0 ≤ (G_pos - G_gnd) ^ 2 := sq_nonneg _
    nlinarith
  · rw [hpar, div_eq_zero_iff]
    constructor
    · rintro (hmul | hden)
      · exact (mul_eq_zero.1 hmul).resolve_right hGg.ne'
      · exfalso; exact htot.ne' hden
    · intro h0; left; rw [h0, zero_mul]

/-- **R36_04 (Signed Cancelling Pair Standing-Current Joule Leak vs. `0.0 W` Positive-Cone Shunt — Layer A).**
    On `OneLawHypergraph N`, replacing a balanced signed excitatory/inhibitory pair
    `⟨.pos, m, fs⟩ :: ⟨.neg, m, fs⟩` at `out` by a single positive-cone pure shunt `⟨.zero, 2 * m, fs⟩`
    yields **100% identical `ol1Target` and `ol1Step` across ALL inputs `u` and states `z`**, yet at
    quiet output `V = 0` (`g > 0, m > 0, (fs.map z).prod > 0`), the 3-rail signed crossbar dissipates
    `2 * g * m * p > 0` continuous standing Watts whereas the 2-rail passive shunt dissipates **exact `0` Watts**! -/
theorem r36_signed_balanced_pair_standing_joule_burn_vs_zero_power_shunt
    {N : ℕ} (G0 : OneLawHypergraph N) (g gL tau : ℝ)
    (out : Fin N) (m : ℕ) (fs : List (Fin N)) (u z : Fin N → ℝ)
    (hg : 0 < g) (hm : 0 < m) (hp : 0 < (fs.map z).prod) :
    let ePos : OneLawTerm N := ⟨TermSign.pos, m, fs⟩
    let eNeg : OneLawTerm N := ⟨TermSign.neg, m, fs⟩
    let eShunt : OneLawTerm N := ⟨TermSign.zero, 2 * m, fs⟩
    let G_signed : OneLawHypergraph N :=
      ⟨fun i => if i = out then ePos :: eNeg :: G0.incoming i else G0.incoming i⟩
    let G_shunt : OneLawHypergraph N :=
      ⟨fun i => if i = out then eShunt :: G0.incoming i else G0.incoming i⟩
    let p := (fs.map z).prod
    let P_signed_at_zero := (1 - (0 : ℝ)) ^ 2 * (g * (m : ℝ) * p) + (0 : ℝ) ^ 2 * gL +
      (-1 - (0 : ℝ)) ^ 2 * (g * (m : ℝ) * p)
    let P_shunt_at_zero := (1 - (0 : ℝ)) ^ 2 * (0 : ℝ) + (0 : ℝ) ^ 2 * (gL + 2 * g * (m : ℝ) * p)
    ol1Target g gL G_signed u z out = ol1Target g gL G_shunt u z out ∧
    ol1Step g gL tau G_signed u z out = ol1Step g gL tau G_shunt u z out ∧
    P_signed_at_zero = 2 * g * (m : ℝ) * p ∧
    0 < P_signed_at_zero ∧
    P_shunt_at_zero = 0 := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have htarg : ol1Target g gL
      ⟨fun i => if i = out then ⟨TermSign.pos, m, fs⟩ :: ⟨TermSign.neg, m, fs⟩ :: G0.incoming i else G0.incoming i⟩
      u z out =
      ol1Target g gL
      ⟨fun i => if i = out then ⟨TermSign.zero, 2 * m, fs⟩ :: G0.incoming i else G0.incoming i⟩
      u z out := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_mul, Nat.cast_ofNat,
      show TermSign.pos.toReal = 1 from rfl,
      show TermSign.neg.toReal = -1 from rfl,
      show TermSign.zero.toReal = 0 from rfl,
      show (⟨TermSign.pos, m, fs⟩ : OneLawTerm N).evalProd z = (fs.map z).prod from rfl,
      show (⟨TermSign.neg, m, fs⟩ : OneLawTerm N).evalProd z = (fs.map z).prod from rfl,
      show (⟨TermSign.zero, 2 * m, fs⟩ : OneLawTerm N).evalProd z = (fs.map z).prod from rfl]
    have hs : 1 * (m : ℝ) * (fs.map z).prod + (-1 * (m : ℝ) * (fs.map z).prod +
        ((G0.incoming out).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum) =
        0 * (2 * (m : ℝ)) * (fs.map z).prod +
        ((G0.incoming out).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum := by ring
    have hd : (m : ℝ) * |(fs.map z).prod| + ((m : ℝ) * |(fs.map z).prod| +
        ((G0.incoming out).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum) =
        2 * (m : ℝ) * |(fs.map z).prod| +
        ((G0.incoming out).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum := by ring
    rw [hs, hd]
  refine ⟨htarg, by unfold ol1Step; rw [htarg], by ring, ?_, by ring⟩
  have h2 : 0 < 2 * g * (m : ℝ) * (fs.map z).prod := by positivity
  linarith

/-- **R36_05 (Photonic Two-Level Carrier-Inversion / Cross-Gain Saturation & Activity-Accelerated Bandwidth — Layer C).**
    In a two-level saturable photonic medium with saturation power `P_sat > 0`, excitatory signal flux
    `Phi_sig ≥ 0`, cross-gain shunt flux `Phi_shunt ≥ 0`, unsaturated gain `G0 > 0`, and capacitance /
    lifetime constant `C > 0`:
    1. Carrier rate balance `Phi_sig * (1 - n) = (P_sat + Phi_shunt) * n` holds iff
       `n = Phi_sig / (P_sat + Phi_sig + Phi_shunt)`;
    2. Saturated optical gain `G0 / (1 + (Phi_sig + Phi_shunt) / P_sat)` acting on `Phi_sig / (G0 * P_sat)`
       equals `Phi_sig / (P_sat + Phi_sig + Phi_shunt)` identically;
    3. Any non-zero optical activity `0 < Phi_sig + Phi_shunt` strictly accelerates relaxation bandwidth
       `P_sat / C < (P_sat + Phi_sig + Phi_shunt) / C`. -/
theorem r36_optical_saturable_gain_and_activity_accelerated_bandwidth
    (P_sat Phi_sig Phi_shunt G0 C n : ℝ)
    (hPs : 0 < P_sat) (hSig : 0 ≤ Phi_sig) (hSh : 0 ≤ Phi_shunt) (hG0 : 0 < G0) (hC : 0 < C) :
    (Phi_sig * (1 - n) = (P_sat + Phi_shunt) * n ↔
      n = Phi_sig / (P_sat + Phi_sig + Phi_shunt)) ∧
    (G0 / (1 + (Phi_sig + Phi_shunt) / P_sat)) * (Phi_sig / (G0 * P_sat)) =
      Phi_sig / (P_sat + Phi_sig + Phi_shunt) ∧
    (0 < Phi_sig + Phi_shunt → P_sat / C < (P_sat + Phi_sig + Phi_shunt) / C) := by
  have htot : 0 < P_sat + Phi_sig + Phi_shunt := by linarith
  have h1p : 1 + (Phi_sig + Phi_shunt) / P_sat = (P_sat + Phi_sig + Phi_shunt) / P_sat := by
    field_simp [hPs.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hbal
      have hmul : n * (P_sat + Phi_sig + Phi_shunt) = Phi_sig := by linarith
      exact (eq_div_iff htot.ne').2 hmul
    · rintro rfl
      field_simp [htot.ne']; ring
  · rw [h1p]
    field_simp [hPs.ne', hG0.ne', htot.ne']
  · intro hact
    exact div_lt_div_of_pos_right (by linarith) hC

/-- **R36_06 (Ratiometric Thermal Drift Invariance & Fan-In-Independent Device Mismatch Ceiling — Layer C).**
    For any passive Kirchhoff divider `V = G_pos / (G_pos + G_gnd)` (`0 ≤ G_pos, 0 < G_gnd`):
    1. Common-mode thermal conductance scaling `alpha > 0` induces **exact `0.0` drift**:
       `(alpha * G_pos) / (alpha * G_pos + alpha * G_gnd) = V`;
    2. Under arbitrary per-branch relative conductance mismatch `|G_pos' - G_pos| ≤ eps * G_pos` and
       `|G_gnd' - G_gnd| ≤ eps * G_gnd` (`0 ≤ eps < 1`), perturbed voltage `V' = G_pos' / (G_pos' + G_gnd')`
       satisfies `|V' - V| ≤ (2 * eps / (1 - eps)) * V * (1 - V) ≤ eps / (2 * (1 - eps))` — uniformly
       independent of crossbar fan-in (`≤ 1 / 18` at `eps = 1 / 10`)! -/
theorem r36_ratiometric_thermal_invariance_and_fanin_independent_mismatch_bound
    (G_pos G_gnd G_pos' G_gnd' alpha eps : ℝ)
    (hGp : 0 ≤ G_pos) (hGg : 0 < G_gnd) (halpha : 0 < alpha)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (hmp : |G_pos' - G_pos| ≤ eps * G_pos)
    (hmg : |G_gnd' - G_gnd| ≤ eps * G_gnd) :
    let V := G_pos / (G_pos + G_gnd)
    let V' := G_pos' / (G_pos' + G_gnd')
    (alpha * G_pos) / (alpha * G_pos + alpha * G_gnd) = V ∧
    |V' - V| ≤ (2 * eps / (1 - eps)) * V * (1 - V) ∧
    (2 * eps / (1 - eps)) * V * (1 - V) ≤ eps / (2 * (1 - eps)) := by
  dsimp only
  have h1e : 0 < 1 - eps := by linarith
  have htot : 0 < G_pos + G_gnd := by linarith
  rcases abs_le.1 hmp with ⟨hmp_lo, hmp_hi⟩
  rcases abs_le.1 hmg with ⟨hmg_lo, hmg_hi⟩
  have hGp'_lo : (1 - eps) * G_pos ≤ G_pos' := by linarith
  have hGp'_hi : G_pos' ≤ (1 + eps) * G_pos := by linarith
  have hGg'_lo : (1 - eps) * G_gnd ≤ G_gnd' := by linarith
  have hGg'_hi : G_gnd' ≤ (1 + eps) * G_gnd := by linarith
  have htot'_lo : (1 - eps) * (G_pos + G_gnd) ≤ G_pos' + G_gnd' := by linarith
  have htot'_pos : 0 < G_pos' + G_gnd' := lt_of_lt_of_le (mul_pos h1e htot) htot'_lo
  refine ⟨?_, ?_, ?_⟩
  · have hden_a : alpha * G_pos + alpha * G_gnd = alpha * (G_pos + G_gnd) := by ring
    rw [hden_a, mul_div_mul_left _ _ halpha.ne']
  · have hdiff : G_pos' / (G_pos' + G_gnd') - G_pos / (G_pos + G_gnd) =
        (G_pos' * G_gnd - G_pos * G_gnd') / ((G_pos' + G_gnd') * (G_pos + G_gnd)) := by
      field_simp [htot'_pos.ne', htot.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos htot'_pos htot)]
    have hnum_abs : |G_pos' * G_gnd - G_pos * G_gnd'| ≤ 2 * eps * G_pos * G_gnd := by
      refine abs_le.2 ⟨?_, ?_⟩
      · have hA : (1 - eps) * G_pos * G_gnd ≤ G_pos' * G_gnd :=
          mul_le_mul_of_nonneg_right hGp'_lo hGg.le
        have hB : G_pos * G_gnd' ≤ G_pos * ((1 + eps) * G_gnd) :=
          mul_le_mul_of_nonneg_left hGg'_hi hGp
        linarith
      · have hA : G_pos' * G_gnd ≤ (1 + eps) * G_pos * G_gnd :=
          mul_le_mul_of_nonneg_right hGp'_hi hGg.le
        have hB : G_pos * ((1 - eps) * G_gnd) ≤ G_pos * G_gnd' :=
          mul_le_mul_of_nonneg_left hGg'_lo hGp
        linarith
    have hden_ge : (1 - eps) * (G_pos + G_gnd) ^ 2 ≤ (G_pos' + G_gnd') * (G_pos + G_gnd) := by
      have : (1 - eps) * (G_pos + G_gnd) ^ 2 = ((1 - eps) * (G_pos + G_gnd)) * (G_pos + G_gnd) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right htot'_lo htot.le
    have hrhs_eq : (2 * eps / (1 - eps)) * (G_pos / (G_pos + G_gnd)) * (1 - G_pos / (G_pos + G_gnd)) =
        (2 * eps * G_pos * G_gnd) / ((1 - eps) * (G_pos + G_gnd) ^ 2) := by
      field_simp [h1e.ne', htot.ne']; ring
    rw [hrhs_eq]
    calc |G_pos' * G_gnd - G_pos * G_gnd'| / ((G_pos' + G_gnd') * (G_pos + G_gnd))
        ≤ (2 * eps * G_pos * G_gnd) / ((G_pos' + G_gnd') * (G_pos + G_gnd)) :=
          div_le_div_of_nonneg_right hnum_abs (by positivity)
      _ ≤ (2 * eps * G_pos * G_gnd) / ((1 - eps) * (G_pos + G_gnd) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  · set V := G_pos / (G_pos + G_gnd)
    have hVquarter : V * (1 - V) ≤ 1 / 4 := by
      have : 0 ≤ (V - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have hcoef_nn : 0 ≤ 2 * eps / (1 - eps) := div_nonneg (by linarith) h1e.le
    have hmul := mul_le_mul_of_nonneg_left hVquarter hcoef_nn
    have hid : (2 * eps / (1 - eps)) * (1 / 4) = eps / (2 * (1 - eps)) := by
      field_simp [h1e.ne']; ring
    linarith

/-!
## §2. Rung 37 — Clockless Byzantine Fault-Tolerant (`BFT`) Quorum Agreement (`3f + 1` vs. `3f` Wall)
-/

/-- **R37_01 (BFT Quorum Pigeonhole All-Time Async `0`-Consensus Under Unbounded Byzantine Surges — Layer A).**
    On `OneLawHypergraph N`, if every active (`e.sign ≠ .zero`) incoming quorum hyperedge into any
    honest node `h` (`Honest h`) touches at least `q` distinct coordinates (`q ≤ e.factors.toFinset.card`)
    while all non-honest Byzantine coordinates belong to `Byz : Finset (Fin N)` with `Byz.card < q`
    (`Byz.card ≤ f < 2f + 1 = q`), then unanimous honest `0`-consensus (`z0 h = 0`, `u t h = 0`) holds
    `ol1AsyncIter g gL tau G S r u z0 t h = 0` for **ALL `t ∈ ℕ`**, **ALL async schedules `S, r`**,
    and **ARBITRARY unbounded adversarial drives `u t b` (`b ∈ Byz`)**! -/
theorem r37_bft_quorum_all_time_async_zero_consensus_under_unbounded_traitors
    {N : ℕ} (G : OneLawHypergraph N) (Honest : Fin N → Prop) (Byz : Finset (Fin N))
    (q : ℕ) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hcover : ∀ j : Fin N, ¬ Honest j → j ∈ Byz)
    (hbyz_lt : Byz.card < q)
    (hquorum : ∀ h : Fin N, Honest h → ∀ e ∈ G.incoming h, e.sign ≠ TermSign.zero →
      q ≤ e.factors.toFinset.card)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_hon : ∀ (t : ℕ) (h : Fin N), Honest h → u t h = 0)
    (hz0_hon : ∀ h : Fin N, Honest h → z0 h = 0) :
    ∀ (t : ℕ) (h : Fin N), Honest h → ol1AsyncIter g gL tau G S r u z0 t h = 0 := by
  have hpigeon : ∀ h : Fin N, Honest h → ∀ e ∈ G.incoming h, e.sign ≠ TermSign.zero →
      ∃ j ∈ e.factors, Honest j := by
    intro h hh e he hs
    have hcard_lt : Byz.card < e.factors.toFinset.card := lt_of_lt_of_le hbyz_lt (hquorum h hh e he hs)
    have hnot_sub : ¬ (e.factors.toFinset ⊆ Byz) := by
      intro hsub
      exact not_le_of_gt hcard_lt (Finset.card_le_card hsub)
    obtain ⟨j, hj_mem, hj_not_byz⟩ := Finset.not_subset.1 hnot_sub
    refine ⟨j, List.mem_toFinset.1 hj_mem, ?_⟩
    by_contra hnot_hon
    exact hj_not_byz (hcover j hnot_hon)
  intro t
  induction t with
  | zero => exact hz0_hon
  | succ t ih =>
    intro h hh
    simp only [ol1AsyncIter, ol1AsyncStep]
    have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h = 0 :=
      ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h
        (hu_hon t h hh) (fun e he hs => by
          obtain ⟨j, hj_mem, hj_hon⟩ := hpigeon h hh e he hs
          exact ⟨j, hj_mem, ih j hj_hon⟩)
    rw [ih h hh, hstep0]
    split_ifs <;> ring

/-- **R37_04 (Exact `3f + 1` Honest Quorum Intersection Theorem & `N ≤ 3f` Impossibility Wall — Layer C).**
    1. On `N = 3 * f + 1` nodes with quorum threshold `q = 2 * f + 1`, every pair of quorums
       `Q1, Q2 : Finset (Fin (3 * f + 1))` (`q ≤ Q1.card, q ≤ Q2.card`) intersects in at least `f + 1`
       nodes and shares **at least one honest node** outside ANY traitor set `B` (`B.card ≤ f`).
    2. **Converse Impossibility (`N ≤ 3 * f`):** Whenever `N ≤ 3 * f`, NO integer threshold `q` can
       simultaneously tolerate `f` silent traitors (`q ≤ N - f`) and guarantee `> f` quorum overlap (`N + f < 2 * q`). -/
theorem r37_bft_3f_plus_1_quorum_intersection_and_3f_impossibility_wall
    (f : ℕ) (Q1 Q2 B : Finset (Fin (3 * f + 1)))
    (hQ1 : 2 * f + 1 ≤ Q1.card) (hQ2 : 2 * f + 1 ≤ Q2.card) (hB : B.card ≤ f) :
    f + 1 ≤ (Q1 ∩ Q2).card ∧
    ((Q1 ∩ Q2) \ B).Nonempty ∧
    ∀ N q : ℕ, N ≤ 3 * f → ¬ (q ≤ N - f ∧ N + f < 2 * q) := by
  have hunion : (Q1 ∪ Q2).card ≤ 3 * f + 1 := by
    calc (Q1 ∪ Q2).card ≤ (Finset.univ : Finset (Fin (3 * f + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 3 * f + 1 := Finset.card_fin _
  have hinter_sum := Finset.card_inter_add_card_union Q1 Q2
  have hinter_ge : f + 1 ≤ (Q1 ∩ Q2).card := by omega
  have hsdiff_sum := Finset.card_sdiff_add_card_inter (Q1 ∩ Q2) B
  have hinterB_le : ((Q1 ∩ Q2) ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hsdiff_pos : 0 < ((Q1 ∩ Q2) \ B).card := by omega
  exact ⟨hinter_ge, Finset.card_pos.1 hsdiff_pos, fun _ _ hN ⟨h1, h2⟩ => by omega⟩

/-- **R37_05 (Canonical `3`-of-`4` BFT Restoring Margin vs. `N = 3f = 3` Equivocation Split-Brain — Layer B).**
    At canonical `a = 16 / 11, tau = 1 / 2 ^ 20`:
    1. In the 2-stage Order-2 `3`-of-`4` (`f = 1, N = 4`) positive-cone quorum (`m_pair = 8, m_quorum = 4`),
       `3` honest voters at `3 / 4` with `1` dead traitor at `0` drive pairwise relays strictly `> 3 / 4`
       and restore every honest voter strictly `> 4 / 5 > 3 / 4`;
    2. Conversely, at `N = 3f = 3, f = 1, q = 2` (`2`-of-`3` pairwise gate `m = 8`) from delayed honest
       state `(0, 3 / 4)`, an equivocating Byzantine traitor (`0` to Honest 0, `3 / 4` to Honest 1) locks
       Honest 0 at **exact `0`** while locking Honest 1 strictly `> 3 / 4` (permanent split-brain!). -/
theorem r37_bft_canonical_3of4_margin_vs_3f_split_brain_converse :
    let a : ℝ := 16 / 11
    let tau : ℝ := 1 / (2 ^ 20 : ℝ)
    let r_pair := shrinkTau tau ((8 * (3 / 4) ^ 2) / (a + 8 * (3 / 4) ^ 2))
    let v_hon := shrinkTau tau ((3 * 4 * r_pair ^ 2) / (a + 3 * 4 * r_pair ^ 2))
    let h0_split := shrinkTau tau ((8 * (0 * (3 / 4) + 0 * 0 + (3 / 4) * 0)) /
      (a + 8 * (0 * (3 / 4) + 0 * 0 + (3 / 4) * 0)))
    let h1_split := shrinkTau tau ((8 * (0 * (3 / 4) + 0 * (3 / 4) + (3 / 4) * (3 / 4))) /
      (a + 8 * (0 * (3 / 4) + 0 * (3 / 4) + (3 / 4) * (3 / 4))))
    (3 / 4 : ℝ) < r_pair ∧ (4 / 5 : ℝ) < v_hon ∧
    h0_split = 0 ∧ (3 / 4 : ℝ) < h1_split := by
  dsimp only
  unfold shrinkTau
  norm_num

/-- **R37_06 (Late-Booting Honest Straggler 1-Tick Self-Synchronization to Quorum Agreement — Layer A).**
    On a pure-excitatory `OneLawHypergraph N` (`0 ≤ g, 0 < gL, 0 ≤ tau`), when a `2f + 1` quorum `Core`
    holds unanimous `1`-consensus (`∀ c, Core c → zhi ≤ z c`) and self-sustains straggler `s`
    (`zhi ≤ ol1Step g gL tau G 0 zCore s`), **1 scheduled full-rate firing** (`S s = true, r s = 1`)
    pulls `s` from `z s = 0` straight to `≥ zhi`! Symmetrically, when `Core` holds `0`-consensus
    (all non-zero coordinates inside `Dirty` with `Dirty.card < q` and active edges touching `≥ q` nodes),
    1 scheduled full-rate firing scrubs `s` from ANY corrupted value to **exact `0`**! -/
theorem r37_bft_straggler_one_tick_resynchronization_to_honest_quorum
    {N : ℕ} (G : OneLawHypergraph N) (Core : Fin N → Prop) [DecidablePred Core]
    (Dirty : Finset (Fin N)) (q : ℕ)
    (g gL tau zhi : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 ≤ zhi)
    (S : Fin N → Bool) (r u z1 z0_dirty : Fin N → ℝ) (s : Fin N)
    (hS : S s = true) (hr : r s = 1)
    (hexc : ∀ e ∈ G.incoming s, e.sign = TermSign.pos)
    (hpull : zhi ≤ ol1Step g gL tau G (fun _ => 0) (fun j => if Core j then zhi else 0) s)
    (hu1 : 0 ≤ u s) (hz1_nn : ∀ j, 0 ≤ z1 j) (hz1_core : ∀ c, Core c → zhi ≤ z1 c)
    (hdirty_lt : Dirty.card < q)
    (hquorum : ∀ e ∈ G.incoming s, e.sign ≠ TermSign.zero → q ≤ e.factors.toFinset.card)
    (hclean : ∀ j : Fin N, j ∉ Dirty → z0_dirty j = 0) :
    zhi ≤ ol1AsyncStep g gL tau G S r u z1 s ∧
    ol1AsyncStep g gL tau G S r (fun _ => 0) z0_dirty s = 0 := by
  simp only [ol1AsyncStep, hS, ↓reduceIte, hr, sub_self, zero_mul, one_mul, zero_add]
  refine ⟨?_, ?_⟩
  · have hCore_nn : ∀ j : Fin N, 0 ≤ (if Core j then zhi else 0) := by
      intro j; split_ifs <;> linarith
    have hCore_le : ∀ j : Fin N, (if Core j then zhi else 0) ≤ z1 j := by
      intro j; split_ifs with hj
      · exact hz1_core j hj
      · exact hz1_nn j
    have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
      G g gL tau hg hgL htau (fun _ => 0) u (fun j => if Core j then zhi else 0) z1 s
      hexc le_rfl hu1 hCore_nn hCore_le).2
    exact le_trans hpull hmono
  · apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) z0_dirty s rfl
    intro e he hs
    have hcard_lt : Dirty.card < e.factors.toFinset.card := lt_of_lt_of_le hdirty_lt (hquorum e he hs)
    have hnot_sub : ¬ (e.factors.toFinset ⊆ Dirty) :=
      fun hsub => not_le_of_gt hcard_lt (Finset.card_le_card hsub)
    obtain ⟨j, hj_mem, hj_not_dirty⟩ := Finset.not_subset.1 hnot_sub
    exact ⟨j, List.mem_toFinset.1 hj_mem, hclean j hj_not_dirty⟩

/-!
## §3. Rung 38 — Positive-Cone Polymatrix Shunt Games vs. Signed Rock-Paper-Scissors Limit Cycles
-/

/-- **R38_01 (2-Player Positive-Cone Mutual-Shunt Game Unbounded-Weight Period-2 Impossibility — Layer C).**
    In ANY 2-player positive-cone mutual-shunt game `F1(y) = u1 / (b1 + c12 * y)`,
    `F2(x) = u2 / (b2 + c21 * x)` (`u1, u2, b1, b2 > 0`, **arbitrary unbounded** `c12, c21 ≥ 0`),
    the 2-step map `F1 ∘ F2` is monotone increasing on `[0, ∞)` and **every non-negative Period-2
    orbit `(xa, ya) ↔ (xb, yb)` collapses to a stationary Nash fixed point `xa = xb ∧ ya = yb`**! -/
theorem r38_two_player_positive_cone_shunt_game_unique_nash_zero_period2
    (u1 u2 b1 b2 c12 c21 : ℝ)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hc12 : 0 ≤ c12) (hc21 : 0 ≤ c21) :
    let F1 := fun y => u1 / (b1 + c12 * y)
    let F2 := fun x => u2 / (b2 + c21 * x)
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → F1 (F2 x) ≤ F1 (F2 y)) ∧
    (∀ xa ya xb yb : ℝ, 0 ≤ xa → 0 ≤ ya → 0 ≤ xb → 0 ≤ yb →
      xb = F1 ya → yb = F2 xa → xa = F1 yb → ya = F2 xb →
      xa = xb ∧ ya = yb) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro x y hx hxy
    have hy : 0 ≤ y := le_trans hx hxy
    have hd2x : 0 < b2 + c21 * x := by positivity
    have hd2y : 0 < b2 + c21 * y := by positivity
    have hF2_le : u2 / (b2 + c21 * y) ≤ u2 / (b2 + c21 * x) :=
      div_le_div_of_nonneg_left hu2.le hd2x (by nlinarith)
    have hF2y_nn : 0 ≤ u2 / (b2 + c21 * y) := div_nonneg hu2.le hd2y.le
    have hd1y : 0 < b1 + c12 * (u2 / (b2 + c21 * y)) := by positivity
    exact div_le_div_of_nonneg_left hu1.le hd1y (by nlinarith)
  · intro xa ya xb yb hxa hya hxb hyb hxb_eq hyb_eq hxa_eq hya_eq
    have hd_yb : 0 < b1 + c12 * yb := by positivity
    have hd_ya : 0 < b1 + c12 * ya := by positivity
    have hd_xa : 0 < b2 + c21 * xa := by positivity
    have hd_xb : 0 < b2 + c21 * xb := by positivity
    have hquad_a : b1 * c21 * xa ^ 2 + (b1 * b2 + c12 * u2 - u1 * c21) * xa - u1 * b2 = 0 := by
      have h1 : xa * (b1 + c12 * yb) = u1 := (eq_div_iff hd_yb.ne').1 hxa_eq
      have h2 : yb * (b2 + c21 * xa) = u2 := (eq_div_iff hd_xa.ne').1 hyb_eq
      calc b1 * c21 * xa ^ 2 + (b1 * b2 + c12 * u2 - u1 * c21) * xa - u1 * b2
          = (xa * (b1 + c12 * yb)) * (b2 + c21 * xa) - c12 * xa * (yb * (b2 + c21 * xa)) -
              u1 * (b2 + c21 * xa) + c12 * u2 * xa := by ring
        _ = u1 * (b2 + c21 * xa) - c12 * xa * u2 - u1 * (b2 + c21 * xa) + c12 * u2 * xa := by
            rw [h1, h2]
        _ = 0 := by ring
    have hquad_b : b1 * c21 * xb ^ 2 + (b1 * b2 + c12 * u2 - u1 * c21) * xb - u1 * b2 = 0 := by
      have h1 : xb * (b1 + c12 * ya) = u1 := (eq_div_iff hd_ya.ne').1 hxb_eq
      have h2 : ya * (b2 + c21 * xb) = u2 := (eq_div_iff hd_xb.ne').1 hya_eq
      calc b1 * c21 * xb ^ 2 + (b1 * b2 + c12 * u2 - u1 * c21) * xb - u1 * b2
          = (xb * (b1 + c12 * ya)) * (b2 + c21 * xb) - c12 * xb * (ya * (b2 + c21 * xb)) -
              u1 * (b2 + c21 * xb) + c12 * u2 * xb := by ring
        _ = u1 * (b2 + c21 * xb) - c12 * xb * u2 - u1 * (b2 + c21 * xb) + c12 * u2 * xb := by
            rw [h1, h2]
        _ = 0 := by ring
    have hcross : (xa - xb) * (b1 * c21 * xa * xb + u1 * b2) = 0 := by
      linear_combination xb * hquad_a - xa * hquad_b
    have hfac_pos : 0 < b1 * c21 * xa * xb + u1 * b2 := by
      have : 0 ≤ b1 * c21 * xa * xb := by positivity
      have : 0 < u1 * b2 := mul_pos hu1 hb2
      linarith
    have hx_eq : xa = xb := sub_eq_zero.1 ((mul_eq_zero.1 hcross).resolve_right hfac_pos.ne')
    refine ⟨hx_eq, ?_⟩
    rw [hya_eq, ← hx_eq, ← hyb_eq]

/-- **R38_02 (`N`-Player Polymatrix Shunt Game Payoff-Uniform Contraction & Cycle Prohibition — Layer C).**
    Across an `N`-player polymatrix shunt game `F_i(z) = u_i / (gL + u_i + g * ∑_j W_{i,j} z_j)`
    (`0 ≤ g, 0 < gL, u_i ≥ 0, W_{i,j} ≥ 0`), `|F_i(z) - F_i(w)| ≤ (g / (4 * gL)) * ∑_j W_{i,j} |z_j - w_j|`
    uniformly across ALL external payoff magnitudes `u_i ≥ 0`. Whenever `g * ∑_j W_{i,j} ≤ 4 * gL * rho`
    with `rho < 1`, `F` is a strict `ℓ_∞` contraction banning all Period-2 cycles and guaranteeing Nash uniqueness! -/
theorem r38_n_player_polymatrix_shunt_game_global_contraction_bans_cycles
    {N : ℕ} (g gL rho : ℝ) (u : Fin N → ℝ) (W : Fin N → Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (_hrho0 : 0 ≤ rho)
    (hu : ∀ i, 0 ≤ u i) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i : Fin N, g * Finset.univ.sum (fun j => W i j) ≤ 4 * gL * rho) :
    let F := fun (x : Fin N → ℝ) (i : Fin N) =>
      u i / (gL + u i + g * Finset.univ.sum (fun j => W i j * x j))
    (∀ (z w : Fin N → ℝ) (M : ℝ),
      (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ w i) → 0 ≤ M → (∀ j, |z j - w j| ≤ M) →
      ∀ i : Fin N,
        |F z i - F w i| ≤ (g / (4 * gL)) * Finset.univ.sum (fun j => W i j * |z j - w j|) ∧
        |F z i - F w i| ≤ rho * M) ∧
    (rho < 1 → ∀ z w : Fin N → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ w i) →
      F z = w → F w = z → z = w) := by
  dsimp only
  set F := fun (x : Fin N → ℝ) (i : Fin N) =>
    u i / (gL + u i + g * Finset.univ.sum (fun j => W i j * x j))
  have hpoint : ∀ (z w : Fin N → ℝ) (M : ℝ),
      (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ w i) → 0 ≤ M → (∀ j, |z j - w j| ≤ M) →
      ∀ i : Fin N,
        |F z i - F w i| ≤ (g / (4 * gL)) * Finset.univ.sum (fun j => W i j * |z j - w j|) ∧
        |F z i - F w i| ≤ rho * M := by
    intro z w M hz hw hM hdist i
    have hsum_z : 0 ≤ Finset.univ.sum (fun j => W i j * z j) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (hz j))
    have hsum_w : 0 ≤ Finset.univ.sum (fun j => W i j * w j) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (hw j))
    have hdz : 0 < gL + u i + g * Finset.univ.sum (fun j => W i j * z j) := by
      have := hu i; positivity
    have hdw : 0 < gL + u i + g * Finset.univ.sum (fun j => W i j * w j) := by
      have := hu i; positivity
    have hdiff : F z i - F w i =
        (u i * g * Finset.univ.sum (fun j => W i j * (w j - z j))) /
          ((gL + u i + g * Finset.univ.sum (fun j => W i j * z j)) *
           (gL + u i + g * Finset.univ.sum (fun j => W i j * w j))) := by
      dsimp only [F]
      rw [div_sub_div _ _ hdz.ne' hdw.ne']
      congr 1
      have hsub_sum : Finset.univ.sum (fun j => W i j * w j) -
          Finset.univ.sum (fun j => W i j * z j) =
          Finset.univ.sum (fun j => W i j * (w j - z j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      calc u i * (gL + u i + g * Finset.univ.sum (fun j => W i j * w j)) -
            (gL + u i + g * Finset.univ.sum (fun j => W i j * z j)) * u i
          = u i * g * (Finset.univ.sum (fun j => W i j * w j) -
              Finset.univ.sum (fun j => W i j * z j)) := by ring
        _ = u i * g * Finset.univ.sum (fun j => W i j * (w j - z j)) := by rw [hsub_sum]
    have habs_sum : |Finset.univ.sum (fun j => W i j * (w j - z j))| ≤
        Finset.univ.sum (fun j => W i j * |z j - w j|) := by
      calc |Finset.univ.sum (fun j => W i j * (w j - z j))|
          ≤ Finset.univ.sum (fun j => |W i j * (w j - z j)|) := Finset.abs_sum_le_sum_abs _ _
        _ = Finset.univ.sum (fun j => W i j * |z j - w j|) :=
            Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (hW i j), abs_sub_comm])
    have hden_ge : 4 * gL * u i ≤
        (gL + u i + g * Finset.univ.sum (fun j => W i j * z j)) *
        (gL + u i + g * Finset.univ.sum (fun j => W i j * w j)) := by
      have h1 : gL + u i ≤ gL + u i + g * Finset.univ.sum (fun j => W i j * z j) := by
        have : 0 ≤ g * Finset.univ.sum (fun j => W i j * z j) := mul_nonneg hg hsum_z
        linarith
      have h2 : gL + u i ≤ gL + u i + g * Finset.univ.sum (fun j => W i j * w j) := by
        have : 0 ≤ g * Finset.univ.sum (fun j => W i j * w j) := mul_nonneg hg hsum_w
        linarith
      have hsq : 4 * gL * u i ≤ (gL + u i) ^ 2 := by
        have : 0 ≤ (gL - u i) ^ 2 := sq_nonneg _
        linarith
      have hgl_u : 0 ≤ gL + u i := by have := hu i; linarith
      nlinarith
    have hlip : |F z i - F w i| ≤ (g / (4 * gL)) * Finset.univ.sum (fun j => W i j * |z j - w j|) := by
      by_cases hui0 : u i = 0
      · have h0z : F z i = 0 := by dsimp only [F]; simp [hui0]
        have h0w : F w i = 0 := by dsimp only [F]; simp [hui0]
        rw [h0z, h0w, sub_self, abs_zero]
        exact mul_nonneg (div_nonneg hg (by positivity))
          (Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (abs_nonneg _)))
      · have hui_pos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hui0)
        rw [hdiff, abs_div, abs_mul, abs_of_nonneg (mul_nonneg (hu i) hg),
            abs_of_pos (mul_pos hdz hdw)]
        calc (u i * g * |Finset.univ.sum (fun j => W i j * (w j - z j))|) /
              ((gL + u i + g * Finset.univ.sum (fun j => W i j * z j)) *
               (gL + u i + g * Finset.univ.sum (fun j => W i j * w j)))
            ≤ (u i * g * Finset.univ.sum (fun j => W i j * |z j - w j|)) /
              ((gL + u i + g * Finset.univ.sum (fun j => W i j * z j)) *
               (gL + u i + g * Finset.univ.sum (fun j => W i j * w j))) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left habs_sum (mul_nonneg (hu i) hg)) (by positivity)
          _ ≤ (u i * g * Finset.univ.sum (fun j => W i j * |z j - w j|)) / (4 * gL * u i) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (hu i) hg)
                  (Finset.sum_nonneg (fun j _ => mul_nonneg (hW i j) (abs_nonneg _))))
                (by positivity) hden_ge
          _ = (g / (4 * gL)) * Finset.univ.sum (fun j => W i j * |z j - w j|) := by
              field_simp [hgL.ne', hui_pos.ne']
    refine ⟨hlip, ?_⟩
    have hsum_M : Finset.univ.sum (fun j => W i j * |z j - w j|) ≤
        Finset.univ.sum (fun j => W i j) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdist j) (hW i j))
    have hrow_div : (g / (4 * gL)) * Finset.univ.sum (fun j => W i j) ≤ rho := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [hrow i]
    calc |F z i - F w i|
        ≤ (g / (4 * gL)) * (Finset.univ.sum (fun j => W i j) * M) :=
          le_trans hlip (mul_le_mul_of_nonneg_left hsum_M (div_nonneg hg (by positivity)))
      _ = ((g / (4 * gL)) * Finset.univ.sum (fun j => W i j)) * M := by ring
      _ ≤ rho * M := mul_le_mul_of_nonneg_right hrow_div hM
  refine ⟨hpoint, fun hrho_lt z w hz hw hzw hwz => ?_⟩
  by_cases hN : N = 0
  · subst hN; funext i; exact Fin.elim0 i
  · have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    set M := Finset.univ.sup' hne_univ (fun j => |z j - w j|)
    have hM_nn : 0 ≤ M :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |z j - w j|) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hN⟩))
    have hdist : ∀ j : Fin N, |z j - w j| ≤ M :=
      fun j => Finset.le_sup' (fun k => |z k - w k|) (Finset.mem_univ j)
    have hM_le : M ≤ rho * M := by
      refine Finset.sup'_le hne_univ _ (fun i _ => ?_)
      have hi := (hpoint z w M hz hw hM_nn hdist i).2
      have hFz : F z i = w i := congrFun hzw i
      have hFw : F w i = z i := congrFun hwz i
      rw [hFz, hFw, abs_sub_comm] at hi
      exact hi
    have hM0 : M = 0 := by nlinarith
    funext i
    have hi0 : |z i - w i| ≤ 0 := hM0 ▸ hdist i
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hi0)

/-- **R38_03 (Quadratic Mutual-Shunt Competition Newton Dominance-Squaring & Zero Tie Co-Calcification — Layer C).**
    In a 2-player symmetric quadratic (`k = 2`) mutual-shunt game
    `F1(z1, z2) = (ms * z1^2) / (a + ms * z1^2 + mc * z2^2)` with `0 < ms ≤ mc` and `0 < a`:
    1. For ANY `0 < z2 < z1`, `0 < F2 < F1` AND `(z1 / z2)^2 ≤ F1 / F2` (Newton dominance-ratio squaring!);
    2. Whenever `ms ^ 2 < 4 * a * (ms + mc)` (holding at canonical `ms = mc = 8, a = 16/11`), the symmetric
       tie diagonal satisfies `F(z, z) < z` for ALL `z > 0` (`0` co-calcified tie fixed points!). -/
theorem r38_quadratic_wta_shunt_game_newton_dominance_doubling_and_no_tie_latch
    (a ms mc z1 z2 z : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hmc : ms ≤ mc)
    (hz2 : 0 < z2) (h12 : z2 < z1) (hz : 0 < z) :
    let F1 := (ms * z1 ^ 2) / (a + ms * z1 ^ 2 + mc * z2 ^ 2)
    let F2 := (ms * z2 ^ 2) / (a + ms * z2 ^ 2 + mc * z1 ^ 2)
    let F_tie := (ms * z ^ 2) / (a + (ms + mc) * z ^ 2)
    0 < F2 ∧ F2 < F1 ∧
    (z1 / z2) ^ 2 ≤ F1 / F2 ∧
    (ms ^ 2 < 4 * a * (ms + mc) → F_tie < z) := by
  dsimp only
  have hz1 : 0 < z1 := lt_trans hz2 h12
  have hmc_pos : 0 < mc := lt_of_lt_of_le hms hmc
  have hd1 : 0 < a + ms * z1 ^ 2 + mc * z2 ^ 2 := by positivity
  have hd2 : 0 < a + ms * z2 ^ 2 + mc * z1 ^ 2 := by positivity
  have hF2_pos : 0 < (ms * z2 ^ 2) / (a + ms * z2 ^ 2 + mc * z1 ^ 2) := div_pos (by positivity) hd2
  have hsq_lt : z2 ^ 2 < z1 ^ 2 := sq_lt_sq.2 (by rw [abs_of_pos hz2, abs_of_pos hz1]; exact h12)
  have hden_le : a + ms * z1 ^ 2 + mc * z2 ^ 2 ≤ a + ms * z2 ^ 2 + mc * z1 ^ 2 := by
    have : 0 ≤ (mc - ms) * (z1 ^ 2 - z2 ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨hF2_pos, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hd2 hd1]
    have hA : ms * z2 ^ 2 * (a + ms * z1 ^ 2 + mc * z2 ^ 2) ≤
        ms * z2 ^ 2 * (a + ms * z2 ^ 2 + mc * z1 ^ 2) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    have hB : ms * z2 ^ 2 * (a + ms * z2 ^ 2 + mc * z1 ^ 2) <
        ms * z1 ^ 2 * (a + ms * z2 ^ 2 + mc * z1 ^ 2) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lt hms) hd2
    exact lt_of_le_of_lt hA hB
  · have hrat : ((ms * z1 ^ 2) / (a + ms * z1 ^ 2 + mc * z2 ^ 2)) /
        ((ms * z2 ^ 2) / (a + ms * z2 ^ 2 + mc * z1 ^ 2)) =
        (z1 / z2) ^ 2 * ((a + ms * z2 ^ 2 + mc * z1 ^ 2) / (a + ms * z1 ^ 2 + mc * z2 ^ 2)) := by
      field_simp [hd1.ne', hd2.ne', hms.ne', hz2.ne']
    rw [hrat]
    have hge1 : 1 ≤ (a + ms * z2 ^ 2 + mc * z1 ^ 2) / (a + ms * z1 ^ 2 + mc * z2 ^ 2) :=
      (one_le_div hd1).2 hden_le
    have hsq_pos : 0 ≤ (z1 / z2) ^ 2 := sq_nonneg _
    nlinarith
  · intro hdisc
    have hsmc : 0 < ms + mc := by linarith
    have hdtie : 0 < a + (ms + mc) * z ^ 2 := by positivity
    rw [div_lt_iff₀ hdtie]
    have hquad_pos : 0 < (a + (ms + mc) * z ^ 2) - ms * z := by
      have hid : (a + (ms + mc) * z ^ 2) - ms * z =
          (ms + mc) * (z - ms / (2 * (ms + mc))) ^ 2 +
            (4 * a * (ms + mc) - ms ^ 2) / (4 * (ms + mc)) := by
        field_simp [hsmc.ne']; ring
      rw [hid]
      have h1 : 0 ≤ (ms + mc) * (z - ms / (2 * (ms + mc))) ^ 2 := by positivity
      have h2 : 0 < (4 * a * (ms + mc) - ms ^ 2) / (4 * (ms + mc)) :=
        div_pos (by linarith) (by positivity)
      linarith
    nlinarith

/-- **R38_04 (Positive-Cone Cyclic 3-Player Shunt Ring Contractive Nash Stability — Layer A).**
    On `OneLawHypergraph 3` with cyclic pure-denominator shunting `G_shunt.incoming i = [⟨.zero, mc, [i + 1]⟩]`
    (`0 ≤ g, 0 < gL, 0 ≤ tau, 0 ≤ u0`), around any non-negative symmetric Nash equilibrium `z_star`
    (`ol1Step g gL tau G_shunt (fun _ => u0) (fun _ => z_star) i = z_star`), every non-negative strategy
    profile `z ≥ 0` obeys `|ol1Step ... z i - z_star| ≤ (g * mc / (4 * gL)) * |z (i + 1) - z_star|`! -/
theorem r38_positive_cone_cyclic_3player_shunt_ring_contractive_nash_stability
    (g gL tau u0 z_star : ℝ) (mc : ℕ) (z : Fin 3 → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hu0 : 0 ≤ u0)
    (hzs : 0 ≤ z_star) (hz : ∀ j : Fin 3, 0 ≤ z j) :
    let G_shunt : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.zero, mc, [i + 1]⟩]⟩
    (∀ i : Fin 3, ol1Step g gL tau G_shunt (fun _ => u0) (fun _ => z_star) i = z_star) →
    ∀ i : Fin 3,
      |ol1Step g gL tau G_shunt (fun _ => u0) z i - z_star| ≤
        (g * (mc : ℝ) / (4 * gL)) * |z (i + 1) - z_star| := by
  have _ := htau
  dsimp only
  set G_shunt : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.zero, mc, [i + 1]⟩]⟩
  have hsh_lip : ∀ x y : ℝ, |shrinkTau tau x - shrinkTau tau y| ≤ |x - y| := by
    intro x y
    have hxy := abs_le.1 (le_refl |x - y|)
    unfold shrinkTau
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  intro hfix i
  have hlhs : ol1Step g gL tau G_shunt (fun _ => u0) z i - z_star =
      ol1Step g gL tau G_shunt (fun _ => u0) z i -
        ol1Step g gL tau G_shunt (fun _ => u0) (fun _ => z_star) i := by
    rw [hfix i]
  rw [hlhs]
  unfold ol1Step
  refine le_trans (hsh_lip _ _) ?_
  unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
  simp only [G_shunt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero, TermSign.toReal, zero_mul, mul_zero,
    abs_of_nonneg hu0, abs_of_nonneg (hz (i + 1)), abs_of_nonneg hzs]
  by_cases hu_zero : u0 = 0
  · simp [hu_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) (by positivity)) (abs_nonneg _)
  · have hu_pos : 0 < u0 := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
    have hd1 : 0 < gL + u0 + g * ((mc : ℝ) * z (i + 1)) := by
      have := hz (i + 1); positivity
    have hd2 : 0 < gL + u0 + g * ((mc : ℝ) * z_star) := by positivity
    have hdiff : u0 / (gL + u0 + g * ((mc : ℝ) * z (i + 1))) -
        u0 / (gL + u0 + g * ((mc : ℝ) * z_star)) =
        (u0 * g * (mc : ℝ) * (z_star - z (i + 1))) /
          ((gL + u0 + g * ((mc : ℝ) * z (i + 1))) * (gL + u0 + g * ((mc : ℝ) * z_star))) := by
      rw [div_sub_div _ _ hd1.ne' hd2.ne']; congr 1; ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u0 * g * (mc : ℝ)),
        abs_sub_comm, abs_of_pos (mul_pos hd1 hd2)]
    have hden_ge : 4 * gL * u0 ≤
        (gL + u0 + g * ((mc : ℝ) * z (i + 1))) * (gL + u0 + g * ((mc : ℝ) * z_star)) := by
      have hA : gL + u0 ≤ gL + u0 + g * ((mc : ℝ) * z (i + 1)) := by
        have : 0 ≤ g * ((mc : ℝ) * z (i + 1)) := by have := hz (i + 1); positivity
        linarith
      have hB : gL + u0 ≤ gL + u0 + g * ((mc : ℝ) * z_star) := by
        have : 0 ≤ g * ((mc : ℝ) * z_star) := by positivity
        linarith
      have hsq : 4 * gL * u0 ≤ (gL + u0) ^ 2 := by
        have : 0 ≤ (gL - u0) ^ 2 := sq_nonneg _; linarith
      nlinarith
    calc (u0 * g * (mc : ℝ) * |z (i + 1) - z_star|) /
          ((gL + u0 + g * ((mc : ℝ) * z (i + 1))) * (gL + u0 + g * ((mc : ℝ) * z_star)))
        ≤ (u0 * g * (mc : ℝ) * |z (i + 1) - z_star|) / (4 * gL * u0) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (g * (mc : ℝ) / (4 * gL)) * |z (i + 1) - z_star| := by
          field_simp [hgL.ne', hu_pos.ne']

/-- **R38_05 (Signed Rock-Paper-Scissors Exact Non-Negative Period-6 Limit Cycle at Canonical `tau` — Layer A).**
    Flipping cyclic `s = 0` shunts on `OneLawHypergraph 3` to signed `s = -1` subtraction
    `G_rps.incoming i = [⟨.neg, mc, [i + 1]⟩]` (`0 < g, 0 < gL, 0 ≤ tau`, uniform game payoff
    `u0 = g * mc - gL > 0`, active level `zhi = u0 / (gL + u0) - tau > 0`, holding at canonical
    `g = 11/32, gL = 1/2, tau = 2^-20, mc = 8, u0 = 9/4, zhi = 9/11 - 2^-20`) drives initial pure corner
    `(zhi, 0, 0)` around an **EXACT 6-state non-negative limit cycle inside `[0, 1)^3`**! -/
theorem r38_signed_rps_nonnegative_period6_limit_cycle_at_canonical_tau
    (g gL tau : ℝ) (mc : ℕ)
    (_hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu0 : 0 < g * (mc : ℝ) - gL)
    (hzhi : 0 < (g * (mc : ℝ) - gL) / (g * (mc : ℝ)) - tau) :
    let u0 := g * (mc : ℝ) - gL
    let zhi := u0 / (gL + u0) - tau
    let G_rps : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.neg, mc, [i + 1]⟩]⟩
    let z0 : Fin 3 → ℝ := fun i => if i = 0 then zhi else 0
    let traj := ol1Iter g gL tau G_rps (fun _ _ => u0) z0
    0 < zhi ∧ zhi < 1 ∧
    (∀ t i, 0 ≤ traj t i ∧ traj t i < 1) ∧
    traj 1 ≠ traj 0 ∧ traj 2 ≠ traj 0 ∧ traj 3 ≠ traj 0 ∧
    traj 4 ≠ traj 0 ∧ traj 5 ≠ traj 0 ∧
    traj 6 = z0 := by
  dsimp only
  set u0 := g * (mc : ℝ) - gL
  have hgmc : gL + u0 = g * (mc : ℝ) := by simp only [u0]; ring
  have hgmc_pos : 0 < g * (mc : ℝ) := by linarith
  set zhi := u0 / (gL + u0) - tau
  have hzhi_pos : 0 < zhi := by simpa only [zhi, hgmc] using hzhi
  have hzhi_lt1 : zhi < 1 := by
    have : u0 / (gL + u0) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  set G_rps : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.neg, mc, [i + 1]⟩]⟩
  have hcoord : ∀ (z : Fin 3 → ℝ) (i : Fin 3),
      (z (i + 1) = 0 → ol1Step g gL tau G_rps (fun _ => u0) z i = zhi) ∧
      (z (i + 1) = zhi → ol1Step g gL tau G_rps (fun _ => u0) z i = 0) := by
    intro z i
    constructor
    · intro hz0
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_rps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero, TermSign.toReal, hz0, mul_zero, abs_zero,
        abs_of_pos hu0]
      unfold shrinkTau
      have hgt : tau < u0 / (gL + u0) := by linarith
      rw [if_pos hgt]
    · intro hzz
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_rps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero, TermSign.toReal, hzz, abs_of_pos hu0,
        abs_of_pos hzhi_pos]
      have hprod_val : g * ((mc : ℝ) * zhi) = u0 - g * (mc : ℝ) * tau := by
        calc g * ((mc : ℝ) * zhi)
            = (g * (mc : ℝ)) * (u0 / (g * (mc : ℝ)) - tau) := by simp only [zhi, hgmc]; ring
          _ = (g * (mc : ℝ)) * (u0 / (g * (mc : ℝ))) - g * (mc : ℝ) * tau := by ring
          _ = u0 - g * (mc : ℝ) * tau := by rw [mul_div_cancel₀ _ hgmc_pos.ne']
      have hnum_val : u0 + g * (-1 * (mc : ℝ) * zhi) = g * (mc : ℝ) * tau := by linarith
      have hden_val : gL + u0 + g * ((mc : ℝ) * zhi) = g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau) := by linarith
      rw [hnum_val, hden_val]
      have hrem_pos : 0 < u0 - g * (mc : ℝ) * tau := by
        have hlt_div : tau < u0 / (g * (mc : ℝ)) := by
          have : 0 < u0 / (g * (mc : ℝ)) - tau := by simpa only [zhi, hgmc] using hzhi_pos
          linarith
        have hmul_lt : tau * (g * (mc : ℝ)) < u0 := (lt_div_iff₀ hgmc_pos).1 hlt_div
        linarith
      have hden_pos : 0 < g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau) := by linarith
      have hfrac_nn : 0 ≤ (g * (mc : ℝ) * tau) / (g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau)) :=
        div_nonneg (mul_nonneg hgmc_pos.le htau) hden_pos.le
      have hfrac_le : (g * (mc : ℝ) * tau) / (g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau)) ≤ tau := by
        rw [div_le_iff₀ hden_pos]; nlinarith
      unfold shrinkTau
      rw [if_neg (not_lt.2 hfrac_le), if_neg (by linarith)]
  set s0 : Fin 3 → ℝ := fun i => if i = 0 then zhi else 0
  set s1 : Fin 3 → ℝ := fun i => if i = 0 ∨ i = 1 then zhi else 0
  set s2 : Fin 3 → ℝ := fun i => if i = 1 then zhi else 0
  set s3 : Fin 3 → ℝ := fun i => if i = 1 ∨ i = 2 then zhi else 0
  set s4 : Fin 3 → ℝ := fun i => if i = 2 then zhi else 0
  set s5 : Fin 3 → ℝ := fun i => if i = 0 ∨ i = 2 then zhi else 0
  have ht1 : ol1Iter g gL tau G_rps (fun _ _ => u0) s0 1 = s1 := by
    funext i; fin_cases i
    · exact (hcoord s0 0).1 (by simp [s0])
    · exact (hcoord s0 1).1 (by simp [s0])
    · exact (hcoord s0 2).2 (by simp [s0])
  have ht2 : ol1Iter g gL tau G_rps (fun _ _ => u0) s0 2 = s2 := by
    change ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 1) = s2
    rw [ht1]; funext i; fin_cases i
    · exact (hcoord s1 0).2 (by simp [s1])
    · exact (hcoord s1 1).1 (by simp [s1])
    · exact (hcoord s1 2).2 (by simp [s1])
  have ht3 : ol1Iter g gL tau G_rps (fun _ _ => u0) s0 3 = s3 := by
    change ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 2) = s3
    rw [ht2]; funext i; fin_cases i
    · exact (hcoord s2 0).2 (by simp [s2])
    · exact (hcoord s2 1).1 (by simp [s2])
    · exact (hcoord s2 2).1 (by simp [s2])
  have ht4 : ol1Iter g gL tau G_rps (fun _ _ => u0) s0 4 = s4 := by
    change ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 3) = s4
    rw [ht3]; funext i; fin_cases i
    · exact (hcoord s3 0).2 (by simp [s3])
    · exact (hcoord s3 1).2 (by simp [s3])
    · exact (hcoord s3 2).1 (by simp [s3])
  have ht5 : ol1Iter g gL tau G_rps (fun _ _ => u0) s0 5 = s5 := by
    change ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 4) = s5
    rw [ht4]; funext i; fin_cases i
    · exact (hcoord s4 0).1 (by simp [s4])
    · exact (hcoord s4 1).2 (by simp [s4])
    · exact (hcoord s4 2).1 (by simp [s4])
  have ht6 : ol1Iter g gL tau G_rps (fun _ _ => u0) s0 6 = s0 := by
    change ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 5) = s0
    rw [ht5]; funext i; fin_cases i
    · exact (hcoord s5 0).1 (by simp [s5])
    · exact (hcoord s5 1).2 (by simp [s5])
    · exact (hcoord s5 2).2 (by simp [s5])
  have hmod6 : ∀ t : ℕ, ol1Iter g gL tau G_rps (fun _ _ => u0) s0 t =
      ol1Iter g gL tau G_rps (fun _ _ => u0) s0 (t % 6) := by
    have hshift : ∀ k : ℕ, ol1Iter g gL tau G_rps (fun _ _ => u0) s0 (k + 6) =
        ol1Iter g gL tau G_rps (fun _ _ => u0) s0 k := by
      intro k; induction k with
      | zero => exact ht6
      | succ k ih =>
        change ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 (k + 6)) =
          ol1Step g gL tau G_rps (fun _ => u0) (ol1Iter g gL tau G_rps (fun _ _ => u0) s0 k)
        rw [ih]
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases hlt : t < 6
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : 6 ≤ t := not_lt.1 hlt
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
        rw [hshift k, Nat.add_mod_right, ih k (by omega)]
  refine ⟨hzhi_pos, hzhi_lt1, ?_, ?_, ?_, ?_, ?_, ?_, ht6⟩
  · intro t i
    rw [hmod6 t]
    have hlt6 : t % 6 < 6 := Nat.mod_lt t (by omega)
    interval_cases (t % 6)
    · change 0 ≤ s0 i ∧ s0 i < 1; fin_cases i <;> simp [s0, hzhi_pos.le, hzhi_lt1]
    · rw [ht1]; fin_cases i <;> simp [s1, hzhi_pos.le, hzhi_lt1]
    · rw [ht2]; fin_cases i <;> simp [s2, hzhi_pos.le, hzhi_lt1]
    · rw [ht3]; fin_cases i <;> simp [s3, hzhi_pos.le, hzhi_lt1]
    · rw [ht4]; fin_cases i <;> simp [s4, hzhi_pos.le, hzhi_lt1]
    · rw [ht5]; fin_cases i <;> simp [s5, hzhi_pos.le, hzhi_lt1]
  · rw [ht1]; intro h; have := congrFun h 1; simp [ol1Iter, s1, s0] at this; linarith
  · rw [ht2]; intro h; have := congrFun h 0; simp [ol1Iter, s2, s0] at this; linarith
  · rw [ht3]; intro h; have := congrFun h 0; simp [ol1Iter, s3, s0] at this; linarith
  · rw [ht4]; intro h; have := congrFun h 0; simp [ol1Iter, s4, s0] at this; linarith
  · rw [ht5]; intro h; have := congrFun h 2; simp [ol1Iter, s5, s0] at this; linarith

/-- **R38_06 (Signed Rock-Paper-Scissors Zero Pure-Strategy Boolean Equilibrium Across All 8 Corners — Layer A).**
    On the signed cyclic Rock-Paper-Scissors `OneLawHypergraph 3` of `R38_05`, **NONE of the `2^3 = 8`
    pure Boolean strategy profiles `z : Fin 3 → {0, zhi}`** (`∀ i, z i = 0 ∨ z i = zhi`) is a stationary
    Nash fixed point of `ol1Step`! -/
theorem r38_signed_rps_zero_pure_boolean_equilibrium_across_all_8_corners
    (g gL tau : ℝ) (mc : ℕ)
    (_hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu0 : 0 < g * (mc : ℝ) - gL)
    (hzhi : 0 < (g * (mc : ℝ) - gL) / (g * (mc : ℝ)) - tau) :
    let u0 := g * (mc : ℝ) - gL
    let zhi := u0 / (gL + u0) - tau
    let G_rps : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.neg, mc, [i + 1]⟩]⟩
    ∀ z : Fin 3 → ℝ, (∀ i : Fin 3, z i = 0 ∨ z i = zhi) →
      ∃ i : Fin 3, ol1Step g gL tau G_rps (fun _ => u0) z i ≠ z i := by
  dsimp only
  set u0 := g * (mc : ℝ) - gL
  have hgmc : gL + u0 = g * (mc : ℝ) := by simp only [u0]; ring
  have hgmc_pos : 0 < g * (mc : ℝ) := by linarith
  set zhi := u0 / (gL + u0) - tau
  have hzhi_pos : 0 < zhi := by simpa only [zhi, hgmc] using hzhi
  set G_rps : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.neg, mc, [i + 1]⟩]⟩
  have hcoord : ∀ (z : Fin 3 → ℝ) (i : Fin 3),
      (z (i + 1) = 0 → ol1Step g gL tau G_rps (fun _ => u0) z i = zhi) ∧
      (z (i + 1) = zhi → ol1Step g gL tau G_rps (fun _ => u0) z i = 0) := by
    intro z i; constructor
    · intro hz0
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_rps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero, TermSign.toReal, hz0, mul_zero, abs_zero, abs_of_pos hu0]
      unfold shrinkTau; rw [if_pos (by linarith)]
    · intro hzz
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_rps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero, TermSign.toReal, hzz, abs_of_pos hu0, abs_of_pos hzhi_pos]
      have hprod_val : g * ((mc : ℝ) * zhi) = u0 - g * (mc : ℝ) * tau := by
        calc g * ((mc : ℝ) * zhi)
            = (g * (mc : ℝ)) * (u0 / (g * (mc : ℝ)) - tau) := by simp only [zhi, hgmc]; ring
          _ = (g * (mc : ℝ)) * (u0 / (g * (mc : ℝ))) - g * (mc : ℝ) * tau := by ring
          _ = u0 - g * (mc : ℝ) * tau := by rw [mul_div_cancel₀ _ hgmc_pos.ne']
      have hnum_val : u0 + g * (-1 * (mc : ℝ) * zhi) = g * (mc : ℝ) * tau := by linarith
      have hden_val : gL + u0 + g * ((mc : ℝ) * zhi) = g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau) := by linarith
      rw [hnum_val, hden_val]
      have hrem_pos : 0 < u0 - g * (mc : ℝ) * tau := by
        have hlt_div : tau < u0 / (g * (mc : ℝ)) := by
          have : 0 < u0 / (g * (mc : ℝ)) - tau := by simpa only [zhi, hgmc] using hzhi_pos
          linarith
        have hmul_lt : tau * (g * (mc : ℝ)) < u0 := (lt_div_iff₀ hgmc_pos).1 hlt_div
        linarith
      have hden_pos : 0 < g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau) := by linarith
      have hfrac_nn : 0 ≤ (g * (mc : ℝ) * tau) / (g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau)) :=
        div_nonneg (mul_nonneg hgmc_pos.le htau) hden_pos.le
      have hfrac_le : (g * (mc : ℝ) * tau) / (g * (mc : ℝ) + (u0 - g * (mc : ℝ) * tau)) ≤ tau :=
        (div_le_iff₀ hden_pos).2 (by nlinarith)
      unfold shrinkTau; rw [if_neg (not_lt.2 hfrac_le), if_neg (by linarith)]
  intro z hbool
  by_contra hex
  have hno : ∀ i : Fin 3, ol1Step g gL tau G_rps (fun _ => u0) z i = z i :=
    fun i => Decidable.byContradiction (fun hne => hex ⟨i, hne⟩)
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h12 : (1 : Fin 3) + 1 = 2 := by decide
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  rcases hbool 0 with hz0 | hz0
  · have hs2 := (hcoord z 2).1 (by rwa [h20])
    rw [hno 2] at hs2
    have hs1 := (hcoord z 1).2 (by rwa [h12])
    rw [hno 1] at hs1
    have hs0 := (hcoord z 0).1 (by rwa [h01])
    rw [hno 0, hz0] at hs0
    linarith
  · have hs2 := (hcoord z 2).2 (by rwa [h20])
    rw [hno 2] at hs2
    have hs1 := (hcoord z 1).1 (by rwa [h12])
    rw [hno 1] at hs1
    have hs0 := (hcoord z 0).2 (by rwa [h01])
    rw [hno 0, hz0] at hs0
    linarith

/-!
## §4. Rung 39 — Positive-Cone Spatial Turing Pattern Formation & Pinned Domain-Wall Morphogenesis
-/

/-- **R39_01 (Independent-Set Alternating Turing Stripe & 2D Checkerboard All-Time Stationarity — Layer A).**
    On any spatial `OneLawHypergraph N` where each cell `i` combines local self-edges (`G_self`, every
    factor `= i`) with lateral pure-denominator shunts (`e.sign = .zero`) from graph neighbors `Adj i nb`,
    for ANY independent set `Stripe : Fin N → Prop` (`∀ i j, Stripe i → Stripe j → ¬ Adj i j`, e.g.
    1D alternating stripes or 2D torus checkerboards) and ANY single-cell high fixed point `z_plus`,
    `z_stripe i = if Stripe i then z_plus else 0` is an **exact stationary pattern for ALL `t ∈ ℕ`**! -/
theorem r39_independent_set_turing_stripe_all_time_exact_stationarity
    {N : ℕ} (G_self : OneLawHypergraph N) (lat : Fin N → List (OneLawTerm N))
    (Adj : Fin N → Fin N → Prop) (Stripe : Fin N → Prop) [DecidablePred Stripe]
    (g gL tau z_plus : ℝ) (htau : 0 ≤ tau)
    (hself : ∀ i : Fin N, ∀ e ∈ G_self.incoming i, i ∈ e.factors ∧ ∀ j ∈ e.factors, j = i)
    (hlat : ∀ i : Fin N, ∀ e ∈ lat i, e.sign = TermSign.zero ∧ ∃ nb ∈ e.factors, Adj i nb)
    (hindep : ∀ i j : Fin N, Stripe i → Stripe j → ¬ Adj i j)
    (hfix : ∀ i : Fin N, Stripe i →
      ol1Step g gL tau G_self (fun _ => 0) (fun _ => z_plus) i = z_plus) :
    let G : OneLawHypergraph N := ⟨fun i => lat i ++ G_self.incoming i⟩
    let z_stripe : Fin N → ℝ := fun i => if Stripe i then z_plus else 0
    ∀ (t : ℕ) (i : Fin N), ol1Iter g gL tau G (fun _ _ => 0) z_stripe t i = z_stripe i := by
  dsimp only
  set G : OneLawHypergraph N := ⟨fun i => lat i ++ G_self.incoming i⟩
  set z_stripe : Fin N → ℝ := fun i => if Stripe i then z_plus else 0
  have hstep1 : ∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z_stripe i = z_stripe i := by
    intro i
    by_cases hSi : Stripe i
    · have hlat_zero : ∀ e ∈ lat i, e.evalProd z_stripe = 0 := by
        intro e he
        obtain ⟨_, nb, hnb_mem, hadj⟩ := hlat i e he
        have hnot_nb : ¬ Stripe nb := fun hSnb => hindep i nb hSi hSnb hadj
        exact e.evalProd_eq_zero_of_mem z_stripe hnb_mem (by simp [z_stripe, hnot_nb])
      have hself_eq : ∀ e ∈ G_self.incoming i, e.evalProd z_stripe = e.evalProd (fun _ => z_plus) := by
        intro e he
        refine e.evalProd_congr (fun j hj => ?_)
        have hji : j = i := (hself i e he).2 j hj
        subst hji; simp [z_stripe, hSi]
      have hS_eq : G.signedSum z_stripe i = G_self.signedSum (fun _ => z_plus) i := by
        unfold OneLawHypergraph.signedSum
        simp only [G, List.map_append, List.sum_append]
        have h0 : ((lat i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z_stripe).sum = 0 := by
          refine List.sum_eq_zero (fun x hx => ?_)
          rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
          rw [hlat_zero e he, mul_zero]
        rw [h0, zero_add]; congr 1
        exact List.map_congr_left (fun e he => by rw [hself_eq e he])
      have hD_eq : G.denomSum z_stripe i = G_self.denomSum (fun _ => z_plus) i := by
        unfold OneLawHypergraph.denomSum
        simp only [G, List.map_append, List.sum_append]
        have h0 : ((lat i).map fun e => (e.mult : ℝ) * |e.evalProd z_stripe|).sum = 0 := by
          refine List.sum_eq_zero (fun x hx => ?_)
          rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
          rw [hlat_zero e he, abs_zero, mul_zero]
        rw [h0, zero_add]; congr 1
        exact List.map_congr_left (fun e he => by rw [hself_eq e he])
      have hstep_eq : ol1Step g gL tau G (fun _ => 0) z_stripe i =
          ol1Step g gL tau G_self (fun _ => 0) (fun _ => z_plus) i := by
        unfold ol1Step ol1Target; rw [hS_eq, hD_eq]
      rw [hstep_eq, hfix i hSi]; simp [z_stripe, hSi]
    · have hzi0 : z_stripe i = 0 := by simp [z_stripe, hSi]
      rw [hzi0]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) z_stripe i rfl
      intro e he hs
      rcases List.mem_append.1 he with h_in_lat | h_in_self
      · exfalso; exact hs (hlat i e h_in_lat).1
      · exact ⟨i, (hself i e h_in_self).1, hzi0⟩
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro i
    have ih_eq : ol1Iter g gL tau G (fun _ _ => 0) z_stripe t = z_stripe := funext ih
    change ol1Step g gL tau G (fun _ => 0) (ol1Iter g gL tau G (fun _ _ => 0) z_stripe t) i = z_stripe i
    rw [ih_eq, hstep1 i]

/-- **R39_02 (Pinned Domain-Wall Zero Diffusive Exterior Invasion Across Sync & Async Time — Layer A).**
    On any spatial `OneLawHypergraph N` whose active (`e.sign ≠ .zero`) incoming hyperedges at cell `i`
    are locally gated (`i ∈ e.factors`) while all inter-cellular couplings are `s = 0` denominator shunts,
    for ANY localized morphogenetic organ `Domain : Fin N → Prop` (`∀ t i, ¬ Domain i → u t i = 0`,
    `∀ i, ¬ Domain i → z0 i = 0`), **every exterior cell `¬ Domain i` stays at exact `0.0` across ALL
    `t ∈ ℕ` under both `ol1Iter` and `ol1AsyncIter`** (`0` diffusive front propagation)! -/
theorem r39_pinned_domain_wall_zero_diffusive_exterior_invasion
    {N : ℕ} (G : OneLawHypergraph N) (Domain : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hlocal_exc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → i ∈ e.factors)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_ext : ∀ (t : ℕ) (i : Fin N), ¬ Domain i → u t i = 0)
    (hz0_ext : ∀ i : Fin N, ¬ Domain i → z0 i = 0) :
    ∀ (t : ℕ) (i : Fin N), ¬ Domain i →
      ol1Iter g gL tau G u z0 t i = 0 ∧
      ol1AsyncIter g gL tau G S r u z0 t i = 0 := by
  intro t
  induction t with
  | zero => intro i hi; exact ⟨hz0_ext i hi, hz0_ext i hi⟩
  | succ t ih =>
    intro i hi
    refine ⟨?_, ?_⟩
    · simp only [ol1Iter]
      exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) i
        (hu_ext t i hi) (fun e he hs => ⟨i, hlocal_exc i e he hs, (ih i hi).1⟩)
    · simp only [ol1AsyncIter, ol1AsyncStep]
      have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) i = 0 :=
        ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) i
          (hu_ext t i hi) (fun e he hs => ⟨i, hlocal_exc i e he hs, (ih i hi).2⟩)
      rw [(ih i hi).2, hstep0]
      split_ifs <;> ring

/-- **R39_03 (Closed-Form Spatial Shunt Phase Ladder: Co-Calcification vs. Pinned Domain-Wall Organ — Layer C).**
    For an active cluster cell with `d_act` active neighbors in
    `F(z) = (m_self * z^2) / (a + m_self * z^2 + d_act * m_lat * z)` (`0 < a, 0 < m_self`):
    1. When `m_self - d_act * m_lat < 2 * √(a * m_self)`, `F(z) < z` for ALL `z > 0` (cluster collapse);
    2. When `2 * √(a * m_self) ≤ m_self - d_act * m_lat`, the upper saddle-node root `z_star > 0` is an
       exact positive fixed point `F(z_star) = z_star`;
    3. At canonical `(m_self = 8, a = 16/11)`, `m_lat = 1` strictly collapses the 1D uniform high state
       (`d_act = 2`) while strictly sustaining a **2-cell pinned domain-wall organ** (`d_act = 1`), and
       `m_lat = 2` dissolves adjacent dimers into separated spots / alternating stripes! -/
theorem r39_spatial_shunt_band_cocalcification_collapse_vs_pinned_dimer_iff
    (a m_self d_act m_lat : ℝ) (ha : 0 < a) (hms : 0 < m_self) :
    let F := fun z => (m_self * z ^ 2) / (a + m_self * z ^ 2 + d_act * m_lat * z)
    let B := m_self - d_act * m_lat
    (B < 2 * Real.sqrt (a * m_self) →
      ∀ z : ℝ, 0 < z → 0 < a + m_self * z ^ 2 + d_act * m_lat * z → F z < z) ∧
    (0 ≤ d_act * m_lat → 2 * Real.sqrt (a * m_self) ≤ B →
      let z_star := (B + Real.sqrt (B ^ 2 - 4 * a * m_self)) / (2 * m_self)
      0 < z_star ∧ F z_star = z_star) ∧
    ((8 : ℝ) - 2 * 1 < 2 * Real.sqrt ((16 / 11 : ℝ) * 8) ∧
     2 * Real.sqrt ((16 / 11 : ℝ) * 8) < (8 : ℝ) - 1 * 1 ∧
     (8 : ℝ) - 1 * 2 < 2 * Real.sqrt ((16 / 11 : ℝ) * 8)) := by
  dsimp only
  have hams_pos : 0 < a * m_self := mul_pos ha hms
  have hsq_ams : Real.sqrt (a * m_self) ^ 2 = a * m_self := Real.sq_sqrt hams_pos.le
  refine ⟨?_, ?_, ?_⟩
  · intro hlt z hz hden
    rw [div_lt_iff₀ hden]
    set B := m_self - d_act * m_lat
    have hquad_pos : 0 < m_self * z ^ 2 - B * z + a := by
      by_cases hB_pos : 0 < B
      · have hB_sq : B ^ 2 < 4 * a * m_self := by
          have h2 : B ^ 2 < (2 * Real.sqrt (a * m_self)) ^ 2 :=
            sq_lt_sq.2 (by rw [abs_of_pos hB_pos, abs_of_pos (by positivity)]; exact hlt)
          nlinarith [hsq_ams]
        have hid : m_self * z ^ 2 - B * z + a =
            m_self * (z - B / (2 * m_self)) ^ 2 + (4 * a * m_self - B ^ 2) / (4 * m_self) := by
          field_simp [hms.ne']; ring
        rw [hid]
        have h1 : 0 ≤ m_self * (z - B / (2 * m_self)) ^ 2 := by positivity
        have h2 : 0 < (4 * a * m_self - B ^ 2) / (4 * m_self) := div_pos (by linarith) (by positivity)
        linarith
      · have hBz_nn : 0 ≤ -B * z := mul_nonneg (by linarith) hz.le
        have hmz_pos : 0 < m_self * z ^ 2 := by positivity
        linarith
    have hexpand : (a + m_self * z ^ 2 + d_act * m_lat * z) * z - m_self * z ^ 2 =
        z * (m_self * z ^ 2 - B * z + a) := by
      simp only [B]; ring
    nlinarith [mul_pos hz hquad_pos]
  · intro hdm_nn hge
    set B := m_self - d_act * m_lat
    have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hge
    have hdisc_nn : 0 ≤ B ^ 2 - 4 * a * m_self := by
      have h2 : (2 * Real.sqrt (a * m_self)) ^ 2 ≤ B ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_pos (by positivity), abs_of_pos hB_pos]; exact hge)
      nlinarith [hsq_ams]
    set S := Real.sqrt (B ^ 2 - 4 * a * m_self)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 = B ^ 2 - 4 * a * m_self := Real.sq_sqrt hdisc_nn
    set zs := (B + S) / (2 * m_self)
    have hzs_pos : 0 < zs := div_pos (by linarith) (by positivity)
    have hquad0 : m_self * zs ^ 2 - B * zs + a = 0 := by
      have h2m : 2 * m_self ≠ 0 := by positivity
      have hid : m_self * ((B + S) / (2 * m_self)) ^ 2 - B * ((B + S) / (2 * m_self)) + a =
          (S ^ 2 - (B ^ 2 - 4 * a * m_self)) / (4 * m_self) := by
        field_simp [h2m, hms.ne']; ring
      change m_self * ((B + S) / (2 * m_self)) ^ 2 - B * ((B + S) / (2 * m_self)) + a = 0
      rw [hid, hS_sq, sub_self, zero_div]
    have hden_zs : 0 < a + m_self * zs ^ 2 + d_act * m_lat * zs := by positivity
    refine ⟨hzs_pos, ?_⟩
    rw [div_eq_iff hden_zs.ne']
    have hlin : a + m_self * zs ^ 2 + d_act * m_lat * zs = (m_self * zs ^ 2 - B * zs + a) + m_self * zs := by
      simp only [B]; ring
    rw [hlin, hquad0, zero_add]; ring
  · have hsq_c : Real.sqrt ((16 / 11 : ℝ) * 8) ^ 2 = (16 / 11 : ℝ) * 8 := Real.sq_sqrt (by norm_num)
    have hnn_c : 0 ≤ Real.sqrt ((16 / 11 : ℝ) * 8) := Real.sqrt_nonneg _
    have h6 : (6 : ℝ) < 2 * Real.sqrt ((16 / 11 : ℝ) * 8) := by nlinarith
    have h7 : 2 * Real.sqrt ((16 / 11 : ℝ) * 8) < (7 : ℝ) := by nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **R39_04 (Lateral Shunting Widens Valley Separatrix & Scrubs Perturbations to Exact `0.0` — Layer B).**
    In a quiescent Turing valley flanked by active peaks `z_L, z_R ≥ z_lo > 0` (`m_lat > 0`):
    1. Any valley perturbation `delta > 0` is strictly attenuated relative to an isolated cell;
    2. Across the super-separatrix band `0 < delta ≤ (a + 2 * m_lat * z_lo) / m_self` (`≤ 41/44 ≈ 0.9318`
       at `m_self = 8, m_lat = 4, z_lo = 3/4, a = 16/11`, far above isolated `z_- ≈ 0.2389`!), the valley
       strictly contracts (`ol1Step < delta`), and snaps to **exact `0.0`** in 1 tick whenever
       `m_self * delta ^ 2 ≤ tau * (a + 2 * m_lat * z_lo)`! -/
theorem r39_lateral_shunt_widens_valley_separatrix_and_scrubs_perturbations
    (a tau m_self m_lat z_lo z_L z_R delta : ℝ)
    (ha : 0 < a) (htau : 0 ≤ tau) (hms : 0 < m_self) (hml : 0 < m_lat)
    (hzlo : 0 < z_lo) (hL : z_lo ≤ z_L) (hR : z_lo ≤ z_R) (hdel : 0 < delta) :
    let y_val := (m_self * delta ^ 2) / (a + m_self * delta ^ 2 + m_lat * (z_L + z_R))
    let y_iso := (m_self * delta ^ 2) / (a + m_self * delta ^ 2)
    y_val < y_iso ∧
    (m_self * delta ≤ a + 2 * m_lat * z_lo → shrinkTau tau y_val < delta) ∧
    (m_self * delta ^ 2 ≤ tau * (a + 2 * m_lat * z_lo) → shrinkTau tau y_val = 0) := by
  dsimp only
  have hzLR : 2 * z_lo ≤ z_L + z_R := by linarith
  have hsh_pos : 0 < m_lat * (z_L + z_R) := mul_pos hml (by linarith)
  have hd_iso : 0 < a + m_self * delta ^ 2 := by positivity
  have hd_val : 0 < a + m_self * delta ^ 2 + m_lat * (z_L + z_R) := by positivity
  have hy_nn : 0 ≤ (m_self * delta ^ 2) / (a + m_self * delta ^ 2 + m_lat * (z_L + z_R)) :=
    div_nonneg (by positivity) hd_val.le
  refine ⟨?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left (by positivity) hd_iso (by linarith)
  · intro hband
    have hm_le : m_self * delta ≤ a + m_lat * (z_L + z_R) := by nlinarith
    have hy_lt : (m_self * delta ^ 2) / (a + m_self * delta ^ 2 + m_lat * (z_L + z_R)) < delta := by
      rw [div_lt_iff₀ hd_val]
      have : 0 < m_self * delta ^ 3 := by positivity
      nlinarith
    have hsh_le : shrinkTau tau ((m_self * delta ^ 2) / (a + m_self * delta ^ 2 + m_lat * (z_L + z_R))) ≤
        (m_self * delta ^ 2) / (a + m_self * delta ^ 2 + m_lat * (z_L + z_R)) := by
      unfold shrinkTau; split_ifs <;> linarith
    exact lt_of_le_of_lt hsh_le hy_lt
  · intro hsnap
    have hy_le_tau : (m_self * delta ^ 2) / (a + m_self * delta ^ 2 + m_lat * (z_L + z_R)) ≤ tau := by
      rw [div_le_iff₀ hd_val]
      have hd_ge : a + 2 * m_lat * z_lo ≤ a + m_self * delta ^ 2 + m_lat * (z_L + z_R) := by
        have : 0 ≤ m_self * delta ^ 2 := by positivity
        nlinarith
      exact le_trans hsnap (mul_le_mul_of_nonneg_left hd_ge htau)
    unfold shrinkTau
    rw [if_neg (not_lt.2 hy_le_tau), if_neg (by linarith)]

/-- **R39_05 (Linear Diffusive Coupling Smears & Invades Domain Walls — Exact Converse `iff` — Layer B).**
    Conversely, replacing `s = 0` lateral shunting across a domain wall (`z_ext = 0, z_nbr ≥ 0`) with
    positive linear diffusive excitation `(+1, m_diff, [nbr])` (`m_diff > 0, a > 0, 0 ≤ tau < 1`) causes
    immediate 1-tick exterior bleed `0 < shrinkTau tau ((m_diff * z_nbr) / (a + m_diff * z_nbr))`
    **if and only if** `(a * tau) / (m_diff * (1 - tau)) < z_nbr`! -/
theorem r39_linear_diffusive_coupling_destroys_domain_wall_pinning_iff
    (a tau m_diff z_nbr : ℝ)
    (ha : 0 < a) (htau0 : 0 ≤ tau) (htau1 : tau < 1) (hmd : 0 < m_diff) (hzn : 0 ≤ z_nbr) :
    0 < shrinkTau tau ((m_diff * z_nbr) / (a + m_diff * z_nbr)) ↔
      (a * tau) / (m_diff * (1 - tau)) < z_nbr := by
  have hden : 0 < a + m_diff * z_nbr := by positivity
  have hm1 : 0 < m_diff * (1 - tau) := mul_pos hmd (by linarith)
  have hy_nn : 0 ≤ (m_diff * z_nbr) / (a + m_diff * z_nbr) := div_nonneg (by positivity) hden.le
  have hsh : 0 < shrinkTau tau ((m_diff * z_nbr) / (a + m_diff * z_nbr)) ↔
      tau < (m_diff * z_nbr) / (a + m_diff * z_nbr) := by
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro _ <;> linarith
    · exfalso; linarith
    · constructor <;> intro h <;> linarith
  rw [hsh, lt_div_iff₀ hden, div_lt_iff₀ hm1]
  constructor <;> intro h <;> nlinarith

/-- **R39_06 (Excessive Long-Range Global Shunt Flooding Sharp Geometric Extinction Wall — Layer C).**
    Whenever long-range / global background denominator flooding `D_flood ≥ 0` pushes effective
    half-saturation `a + D_flood` strictly above the saddle-node ceiling `m_self / 4` (`m_self > 0`),
    the sharp AM-GM contraction factor `rho = √(m_self / (4 * (a + D_flood)))` satisfies `rho < 1`,
    EVERY state `z ≥ 0` contracts geometrically `(m_self * z^2) / (a + D_flood + m_self * z^2) ≤ rho * z`
    toward global `0.0` extinction, and `rho` is attained tightly at `z_opt = √((a + D_flood) / m_self)`! -/
theorem r39_excessive_longrange_shunt_flooding_global_extinction
    (a D_flood m_self z : ℝ)
    (ha : 0 < a) (hD : 0 ≤ D_flood) (hms : 0 < m_self)
    (hflood : m_self / 4 < a + D_flood) (hz : 0 ≤ z) :
    let A := a + D_flood
    let rho := Real.sqrt (m_self / (4 * A))
    let z_opt := Real.sqrt (A / m_self)
    rho < 1 ∧
    (m_self * z ^ 2) / (A + m_self * z ^ 2) ≤ rho * z ∧
    (m_self * z_opt ^ 2) / (A + m_self * z_opt ^ 2) = rho * z_opt := by
  dsimp only
  set A := a + D_flood
  have hA : 0 < A := by linarith
  have h4A : 0 < 4 * A := by positivity
  have hrat_lt1 : m_self / (4 * A) < 1 := (div_lt_one h4A).2 (by linarith)
  have hrat_nn : 0 ≤ m_self / (4 * A) := div_nonneg hms.le h4A.le
  have hrho_lt1 : Real.sqrt (m_self / (4 * A)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hrat_nn hrat_lt1
  have hden : 0 < A + m_self * z ^ 2 := by positivity
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hsm : Real.sqrt m_self ^ 2 = m_self := Real.sq_sqrt hms.le
  have hrho_rw : Real.sqrt (m_self / (4 * A)) = Real.sqrt m_self / (2 * Real.sqrt A) := by
    rw [Real.sqrt_div hms.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by norm_num]
  refine ⟨hrho_lt1, ?_, ?_⟩
  · rw [hrho_rw, div_mul_eq_mul_div, div_le_div_iff₀ hden (by positivity)]
    have hamgm : 2 * Real.sqrt A * Real.sqrt m_self * z ≤ A + m_self * z ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt A - Real.sqrt m_self * z) ^ 2 := sq_nonneg _
      nlinarith [hsA, hsm, hsq]
    have hms_eq : m_self * z ^ 2 * (2 * Real.sqrt A) =
        (Real.sqrt m_self * z) * (2 * Real.sqrt A * Real.sqrt m_self * z) :=
      (calc (Real.sqrt m_self * z) * (2 * Real.sqrt A * Real.sqrt m_self * z)
          = (Real.sqrt m_self ^ 2) * z ^ 2 * (2 * Real.sqrt A) := by ring
        _ = m_self * z ^ 2 * (2 * Real.sqrt A) := by rw [hsm]).symm
    rw [hms_eq]
    exact mul_le_mul_of_nonneg_left hamgm (mul_nonneg (Real.sqrt_nonneg _) hz)
  · set z_opt := Real.sqrt (A / m_self)
    have hzopt_sq : z_opt ^ 2 = A / m_self := Real.sq_sqrt (div_nonneg hA.le hms.le)
    have hzopt_rw : z_opt = Real.sqrt A / Real.sqrt m_self := Real.sqrt_div hA.le m_self
    rw [hzopt_sq, hrho_rw, hzopt_rw]
    have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
    have hsm_pos : 0 < Real.sqrt m_self := Real.sqrt_pos.2 hms
    field_simp [hms.ne', hA.ne', hsA_pos.ne', hsm_pos.ne']
    nlinarith [hsA, hsm]

end Theia.Steering.Part09
