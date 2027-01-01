import Mathlib
import Theia.Steering.Part04

/-!
# One-Law Steering Foundations — Part 5 (`Rung 23+`: Competitive-Inhibition Mass-Action CRN Compiler & Certified Invariant Manifolds / Heteroclinic Orbits)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing Parts 1–4 (`133` theorems across Rungs 0–22) into:
- **Rung 23:** Exact competitive-inhibition mass-action CRN compilation of arbitrary pure
  positive-cone `OneLawHypergraph`s (`Layer A`), signed-edge non-negative enzyme impossibility
  (`Layer A`), Tikhonov fast-enzyme QSS tracking error bound, constructive Lean 4
  `Filter.Tendsto` heteroclinic connecting orbits on the `k = 2` latch across all `dt ∈ (0, 1]`,
  exact 1D invariant separatrix manifold & off-diagonal cone invariance of Rung 21's MUTEX,
  and exact linear molecular species / elementary reaction bounds (`Layer A`).
- **Rung 24:** Exact algebraic theory of Dale-constrained continual plasticity closure & continual
  machine unlearning (`r24_continual_append_only_developmental_closure_horizon_iff`,
  `r24_continual_unlearning_forward_failure_beyond_horizon`,
  `r24_shared_shunt_chain_backward_rememorization_iff`,
  `r24_disjoint_gated_continual_unlearning_zero_backward_rememorization` (`Layer A`),
  `r24_dormant_reserve_recruitment_preserves_goldilocks_width_all_T`,
  `r24_shared_pool_plasticity_retention_pareto_wall`).
- **Rung 25:** Exact analog conductance mismatch radii (`3/19`, `1/7`), fork/commit-before-erase
  mismatch bounds, all-time persistent per-tick process-noise tubes (`3/38`) & finite-time erasure
  converse, depth-independent `L`-hop restoring-chain noise envelopes (beating exponential IBP
  blowup), and global `gA + gB < 1` QDI Tree-AER address exclusivity across all of `ℝ²`
  (`r25_analog_mismatch_k2_bistability_radius_iff`,
  `r25_analog_mismatch_mutex_filter_and_stalemate_wall_shift`,
  `r25_analog_mismatch_fork_and_commit_before_erase_radius`,
  `r25_k2_latch_all_time_persistent_noise_immunity_radius_iff`,
  `r25_restoring_chain_depth_independent_noise_envelope`,
  `r25_qdi_tree_aer_mutex_address_exclusivity`).

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Steering.Part05

open Real Filter Topology
open Arche.Core
open Theia.Steering.Part04

/-!
## §1. Rung 23 — Exact Competitive-Inhibition Mass-Action CRN Compiler & Invariant Manifolds
-/

private lemma evalProd_nonneg_of_nonneg {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    (hz : ∀ j, 0 ≤ z j) : 0 ≤ e.evalProd z := by
  unfold OneLawTerm.evalProd
  exact List.prod_nonneg (fun x hx => by
    rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
    exact hz j)

private lemma pos_complex_sum_eq_signedSum {N : ℕ} (es : List (OneLawTerm N))
    (g gL E_free : ℝ) (z : Fin N → ℝ)
    (hpos : ∀ e ∈ es, e.sign = .pos ∨ e.sign = .zero) :
    (es.map fun e => if e.sign = .pos then (g * (e.mult : ℝ) * e.evalProd z / gL) * E_free else 0).sum =
      (g * (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum / gL) * E_free := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun e' he' => hpos e' (List.mem_cons_of_mem e he'))
    simp only [List.map_cons, List.sum_cons]
    rw [ih']
    rcases hpos e (List.mem_cons_self ..) with h | h
    · simp only [h, ↓reduceIte, TermSign.toReal]
      ring
    · simp only [h, reduceCtorEq, ↓reduceIte, TermSign.toReal]
      ring

private lemma pos_add_zero_complex_sum_eq_denomSum {N : ℕ} (es : List (OneLawTerm N))
    (g gL E_free : ℝ) (z : Fin N → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hpos : ∀ e ∈ es, e.sign = .pos ∨ e.sign = .zero) :
    (es.map fun e => if e.sign = .pos then (g * (e.mult : ℝ) * e.evalProd z / gL) * E_free else 0).sum +
    (es.map fun e => if e.sign = .zero then (g * (e.mult : ℝ) * e.evalProd z / gL) * E_free else 0).sum =
      (g * (es.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum / gL) * E_free := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun e' he' => hpos e' (List.mem_cons_of_mem e he'))
    have hep : 0 ≤ e.evalProd z := evalProd_nonneg_of_nonneg e z hz
    simp only [List.map_cons, List.sum_cons, abs_of_nonneg hep]
    rcases hpos e (List.mem_cons_self ..) with h | h
    · simp only [h, ↓reduceIte, reduceCtorEq]
      linarith [show (g * ((e.mult : ℝ) * e.evalProd z +
          (es.map fun x => (x.mult : ℝ) * |x.evalProd z|).sum) / gL) * E_free =
          (g * (e.mult : ℝ) * e.evalProd z / gL) * E_free +
          (g * (es.map fun x => (x.mult : ℝ) * |x.evalProd z|).sum / gL) * E_free by ring]
    · simp only [h, ↓reduceIte, reduceCtorEq]
      linarith [show (g * ((e.mult : ℝ) * e.evalProd z +
          (es.map fun x => (x.mult : ℝ) * |x.evalProd z|).sum) / gL) * E_free =
          (g * (e.mult : ℝ) * e.evalProd z / gL) * E_free +
          (g * (es.map fun x => (x.mult : ℝ) * |x.evalProd z|).sum / gL) * E_free by ring]

/-- **R23_01 (Exact Positive-Cone `OneLawHypergraph` ↔ Competitive-Inhibition Mass-Action CRN QSS Bijection — Layer A).**
    Every pure positive-cone `OneLawHypergraph N` (`s_e ∈ {0, +1}`) compiles identically into a
    mass-conserving competitive-inhibition enzyme CRN (`E_free + E_cat + E_inh = 1`, `E_free > 0`,
    all complex fractions `≥ 0`, exact detailed-balance QSS binding laws) whose active catalytic
    fraction `E_cat` equals `ol1Target g gL G u z i` identically for all `z, u ≥ 0`. -/
theorem r23_positive_cone_ol1_exact_mass_action_qss_equivalence
    {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ) (u z : Fin N → ℝ) (i : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 ≤ u i) (hz : ∀ j, 0 ≤ z j)
    (hpos : ∀ e ∈ G.incoming i, e.sign = .pos ∨ e.sign = .zero) :
    let den := gL + u i + g * G.denomSum z i
    let E_free := gL / den
    let E_u := (u i / gL) * E_free
    let C : OneLawTerm N → ℝ := fun e => (g * (e.mult : ℝ) * e.evalProd z / gL) * E_free
    let E_cat := E_u + ((G.incoming i).map fun e => if e.sign = .pos then C e else 0).sum
    let E_inh := ((G.incoming i).map fun e => if e.sign = .zero then C e else 0).sum
    0 < E_free ∧ 0 ≤ E_u ∧ (∀ e ∈ G.incoming i, 0 ≤ C e) ∧
      E_free + E_cat + E_inh = 1 ∧
      gL * E_u = u i * E_free ∧
      (∀ e ∈ G.incoming i, gL * C e = g * (e.mult : ℝ) * e.evalProd z * E_free) ∧
      E_cat = ol1Target g gL G u z i := by
  dsimp only
  have hD : 0 ≤ G.denomSum z i := denomSum_nonneg G z i
  have hden : 0 < gL + u i + g * G.denomSum z i := by nlinarith
  have hEfree_pos : 0 < gL / (gL + u i + g * G.denomSum z i) := div_pos hgL hden
  have hpos_sum := pos_complex_sum_eq_signedSum (G.incoming i) g gL (gL / (gL + u i + g * G.denomSum z i)) z hpos
  have htot_sum := pos_add_zero_complex_sum_eq_denomSum (G.incoming i) g gL (gL / (gL + u i + g * G.denomSum z i)) z hz hpos
  refine ⟨hEfree_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · intro e _
    have hep : 0 ≤ e.evalProd z := evalProd_nonneg_of_nonneg e z hz
    positivity
  · have hsum_rw :
        gL / (gL + u i + g * G.denomSum z i) +
        (u i / gL * (gL / (gL + u i + g * G.denomSum z i)) +
          ((G.incoming i).map fun e =>
            if e.sign = .pos then (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + u i + g * G.denomSum z i)) else 0).sum) +
        ((G.incoming i).map fun e =>
          if e.sign = .zero then (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + u i + g * G.denomSum z i)) else 0).sum =
        gL / (gL + u i + g * G.denomSum z i) +
        u i / gL * (gL / (gL + u i + g * G.denomSum z i)) +
        (((G.incoming i).map fun e =>
            if e.sign = .pos then (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + u i + g * G.denomSum z i)) else 0).sum +
          ((G.incoming i).map fun e =>
            if e.sign = .zero then (g * (e.mult : ℝ) * e.evalProd z / gL) * (gL / (gL + u i + g * G.denomSum z i)) else 0).sum) := by ring
    rw [hsum_rw, htot_sum]
    change gL / (gL + u i + g * G.denomSum z i) +
        u i / gL * (gL / (gL + u i + g * G.denomSum z i)) +
        g * G.denomSum z i / gL * (gL / (gL + u i + g * G.denomSum z i)) = 1
    field_simp [hgL.ne', hden.ne']
  · field_simp [hgL.ne']
  · intro e _
    field_simp [hgL.ne']
  · rw [hpos_sum]
    unfold ol1Target
    rw [abs_of_nonneg hu]
    change u i / gL * (gL / (gL + u i + g * G.denomSum z i)) +
        g * G.signedSum z i / gL * (gL / (gL + u i + g * G.denomSum z i)) =
        (u i + g * G.signedSum z i) / (gL + u i + g * G.denomSum z i)
    field_simp [hgL.ne', hden.ne']

/-- **R23_02 (Signed-Edge Converse — Breaking Non-Negative Enzyme Fraction — Layer A).**
    Whenever a signed negative hyperedge (`s_e = -1`) drives net drive `u_i + g S_i(z) < 0`,
    `ol1Target g gL G u z i < 0` strictly, so **no** non-negative catalytic enzyme fraction
    `E_cat ≥ 0` can realize `ol1Target`. -/
theorem r23_signed_edge_breaks_nonneg_enzyme_fraction
    {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ) (u z : Fin N → ℝ) (i : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (hneg : u i + g * G.signedSum z i < 0) :
    ol1Target g gL G u z i < 0 ∧ ∀ E_cat : ℝ, 0 ≤ E_cat → E_cat ≠ ol1Target g gL G u z i := by
  have hD : 0 ≤ G.denomSum z i := denomSum_nonneg G z i
  have hden : 0 < gL + |u i| + g * G.denomSum z i := by nlinarith [abs_nonneg (u i)]
  have hlt : ol1Target g gL G u z i < 0 := by
    unfold ol1Target
    exact div_neg_of_neg_of_pos hneg hden
  exact ⟨hlt, fun E_cat hE => by linarith⟩

/-- **R23_03 (Tikhonov Fast-Enzyme QSS Tracking Error Bound).**
    For fast enzyme binding (`ε > 0`) with bounded QSS residuals `|K E_free - g_L| ≤ ε M_f` and
    `|g_L E_cat - (u + g S) E_free| ≤ ε M_c`, the active catalytic fraction tracks `E_star = (u + g S) / K`
    with exact algebraic error `≤ (ε / g_L) (M_c + E_star M_f) ≤ (ε / g_L) (M_c + M_f)` — uniformly
    independent of denominator load `D`, drive `S`, input `u`, and network size `N`. -/
theorem r23_mass_action_tikhonov_qss_tracking_error_bound
    (g gL u S D eps Mf Mc E_free E_cat : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 ≤ u) (hS : 0 ≤ S) (hSD : S ≤ D)
    (heps : 0 < eps) (hMf : 0 ≤ Mf) (hMc : 0 ≤ Mc)
    (hfree : |((gL + u + g * D) * E_free - gL)| ≤ eps * Mf)
    (hcat : |gL * E_cat - (u + g * S) * E_free| ≤ eps * Mc) :
    let K := gL + u + g * D
    let E_star := (u + g * S) / K
    |E_cat - E_star| ≤ (eps / gL) * (Mc + E_star * Mf) ∧
    |E_cat - E_star| ≤ (eps / gL) * (Mc + Mf) := by
  have _ := heps; have _ := hMc
  dsimp only
  set K := gL + u + g * D
  set E_star := (u + g * S) / K
  have hK : 0 < K := by nlinarith
  have hE_nn : 0 ≤ E_star := div_nonneg (by nlinarith) hK.le
  have hE_le : E_star ≤ 1 := (div_le_one hK).2 (by nlinarith)
  have hid : E_cat - E_star =
      ((gL * E_cat - (u + g * S) * E_free) + E_star * (K * E_free - gL)) / gL := by
    change E_cat - (u + g * S) / K =
      ((gL * E_cat - (u + g * S) * E_free) + ((u + g * S) / K) * (K * E_free - gL)) / gL
    field_simp [hgL.ne', hK.ne']
    ring
  have htight : |E_cat - E_star| ≤ (eps / gL) * (Mc + E_star * Mf) := by
    rw [hid, abs_div, abs_of_pos hgL]
    have hnum : |(gL * E_cat - (u + g * S) * E_free) + E_star * (K * E_free - gL)| ≤
        eps * Mc + E_star * (eps * Mf) := by
      calc |(gL * E_cat - (u + g * S) * E_free) + E_star * (K * E_free - gL)|
          ≤ |gL * E_cat - (u + g * S) * E_free| + |E_star * (K * E_free - gL)| := abs_add_le _ _
        _ = |gL * E_cat - (u + g * S) * E_free| + E_star * |K * E_free - gL| := by
              rw [abs_mul, abs_of_nonneg hE_nn]
        _ ≤ eps * Mc + E_star * (eps * Mf) := add_le_add hcat (mul_le_mul_of_nonneg_left hfree hE_nn)
    have hdiv : (eps * Mc + E_star * (eps * Mf)) / gL = (eps / gL) * (Mc + E_star * Mf) := by ring
    calc |(gL * E_cat - (u + g * S) * E_free) + E_star * (K * E_free - gL)| / gL
        ≤ (eps * Mc + E_star * (eps * Mf)) / gL := div_le_div_of_nonneg_right hnum hgL.le
      _ = (eps / gL) * (Mc + E_star * Mf) := hdiv
  have hunif : (eps / gL) * (Mc + E_star * Mf) ≤ (eps / gL) * (Mc + Mf) := by
    have heg : 0 ≤ eps / gL := div_nonneg heps.le hgL.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) heg
  exact ⟨htight, htight.trans hunif⟩

/-- **R23_04 (Certified Lean 4 Heteroclinic Connecting Orbits on the `k = 2` Latch — `Filter.Tendsto`).**
    For any `a > 0, m > 4a` and any step/Euler size `dt ∈ (0, 1]`, the `k = 2` divisive latch flow
    `phi(z) = (1 - dt) z + dt (m z^2 / (a + m z^2))` has certified monotone heteroclinic connecting
    orbits directly in Lean 4:
    - Every `z0 ∈ (z_-, z_+)` stays strictly inside `(z_-, z_+)`, increases strictly monotonically,
      and converges (`Filter.Tendsto`) to the latched attractor `z_+`.
    - Every `z0 ∈ (0, z_-)` stays strictly inside `(0, z_-)`, decreases strictly monotonically,
      and converges (`Filter.Tendsto`) to the resting attractor `0`. -/
theorem r23_k2_latch_exact_heteroclinic_connecting_orbits
    (a m dt : ℝ) (ha : 0 < a) (hm : 4 * a < m) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) :
    let disc := Real.sqrt (1 - 4 * a / m)
    let zm := (1 - disc) / 2
    let zp := (1 + disc) / 2
    let phi : ℝ → ℝ := fun z => (1 - dt) * z + dt * ((m * z ^ 2) / (a + m * z ^ 2))
    (∀ z0 : ℝ, zm < z0 → z0 < zp →
      StrictMono (fun n => phi^[n] z0) ∧
      (∀ n, zm < phi^[n] z0 ∧ phi^[n] z0 < zp) ∧
      Tendsto (fun n => phi^[n] z0) atTop (nhds zp)) ∧
    (∀ z0 : ℝ, 0 < z0 → z0 < zm →
      StrictAnti (fun n => phi^[n] z0) ∧
      (∀ n, 0 < phi^[n] z0 ∧ phi^[n] z0 < zm) ∧
      Tendsto (fun n => phi^[n] z0) atTop (nhds 0)) := by
  dsimp only
  set disc := Real.sqrt (1 - 4 * a / m)
  set zm := (1 - disc) / 2
  set zp := (1 + disc) / 2
  set phi : ℝ → ℝ := fun z => (1 - dt) * z + dt * ((m * z ^ 2) / (a + m * z ^ 2))
  have hm_pos : 0 < m := by linarith
  have h1m : 0 < 1 - 4 * a / m := by
    have : 4 * a / m < 1 := (div_lt_one hm_pos).2 hm
    linarith
  have hdisc_pos : 0 < disc := Real.sqrt_pos.2 h1m
  have hdisc_sq : disc ^ 2 = 1 - 4 * a / m := Real.sq_sqrt h1m.le
  have hdisc_lt1 : disc < 1 := by
    have h4am : 0 < 4 * a / m := by positivity
    nlinarith
  have hzm_pos : 0 < zm := by simp only [zm]; linarith
  have hzm_lt_zp : zm < zp := by simp only [zm, zp]; linarith
  have hprod_roots : zm * zp = a / m := by
    have h1 : zm * zp = (1 - disc ^ 2) / 4 := by simp only [zm, zp]; ring
    rw [h1, hdisc_sq]
    ring
  have hsum_roots : zm + zp = 1 := by simp only [zm, zp]; ring
  have hdiff_id : ∀ z : ℝ, phi z - z = dt * (m * z * (z - zm) * (zp - z) / (a + m * z ^ 2)) := by
    intro z
    have hden : a + m * z ^ 2 ≠ 0 := by positivity
    have hquad : m * z ^ 2 - z * (a + m * z ^ 2) = m * z * (z - zm) * (zp - z) := by
      have ham : a = m * (zm * zp) := by rw [hprod_roots]; field_simp [hm_pos.ne']
      rw [ham]
      linear_combination -m * z ^ 2 * hsum_roots
    change (1 - dt) * z + dt * ((m * z ^ 2) / (a + m * z ^ 2)) - z =
      dt * (m * z * (z - zm) * (zp - z) / (a + m * z ^ 2))
    field_simp [hden]
    linear_combination dt * hquad
  have hphi_0 : phi 0 = 0 := by simp [phi]
  have hphi_zm : phi zm = zm := by
    have h := hdiff_id zm; simp only [sub_self, mul_zero, zero_mul, zero_div] at h; linarith
  have hphi_zp : phi zp = zp := by
    have h := hdiff_id zp; simp only [sub_self, mul_zero, zero_div] at h; linarith
  have hphi_strictMono : ∀ {x y : ℝ}, 0 ≤ x → x < y → phi x < phi y := by
    intro x y hx hxy
    have hdenx : 0 < a + m * x ^ 2 := by positivity
    have hdeny : 0 < a + m * y ^ 2 := by positivity
    have hf : (m * x ^ 2) / (a + m * x ^ 2) < (m * y ^ 2) / (a + m * y ^ 2) := by
      rw [div_lt_div_iff₀ hdenx hdeny]
      have hsq : x ^ 2 < y ^ 2 := by nlinarith
      have ham : 0 < a * m := mul_pos ha hm_pos
      nlinarith
    show (1 - dt) * x + dt * ((m * x ^ 2) / (a + m * x ^ 2)) <
      (1 - dt) * y + dt * ((m * y ^ 2) / (a + m * y ^ 2))
    nlinarith
  have hphi_cont : Continuous phi := by
    refine Continuous.add (continuous_const.mul continuous_id)
      (continuous_const.mul (Continuous.div (continuous_const.mul (continuous_pow 2))
        (continuous_const.add (continuous_const.mul (continuous_pow 2))) (fun z => by positivity)))
  constructor
  · intro z0 hz0_lo hz0_hi
    have hinv : ∀ n : ℕ, zm < phi^[n] z0 ∧ phi^[n] z0 < zp := by
      intro n
      induction n with
      | zero => exact ⟨hz0_lo, hz0_hi⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · rw [← hphi_zm]; exact hphi_strictMono hzm_pos.le ih.1
        · rw [← hphi_zp]; exact hphi_strictMono (hzm_pos.le.trans ih.1.le) ih.2
    have hinc : ∀ n : ℕ, phi^[n] z0 < phi^[n + 1] z0 := by
      intro n
      rw [Function.iterate_succ_apply']
      have hsub := hdiff_id (phi^[n] z0)
      have hz_pos : 0 < phi^[n] z0 := hzm_pos.trans (hinv n).1
      have hden : 0 < a + m * (phi^[n] z0) ^ 2 := by positivity
      have hnum : 0 < m * (phi^[n] z0) * (phi^[n] z0 - zm) * (zp - phi^[n] z0) :=
        mul_pos (mul_pos (mul_pos hm_pos hz_pos) (sub_pos.2 (hinv n).1)) (sub_pos.2 (hinv n).2)
      have hpos : 0 < dt * (m * (phi^[n] z0) * (phi^[n] z0 - zm) * (zp - phi^[n] z0) /
          (a + m * (phi^[n] z0) ^ 2)) := mul_pos hdt0 (div_pos hnum hden)
      linarith
    have hsm : StrictMono (fun n => phi^[n] z0) := strictMono_nat_of_lt_succ hinc
    have hbdd : BddAbove (Set.range (fun n => phi^[n] z0)) :=
      ⟨zp, by rintro _ ⟨n, rfl⟩; exact (hinv n).2.le⟩
    have hlim : Tendsto (fun n => phi^[n] z0) atTop (nhds (⨆ n, phi^[n] z0)) :=
      tendsto_atTop_ciSup hsm.monotone hbdd
    set L := ⨆ n, phi^[n] z0
    have hL_gt_zm : zm < L := lt_of_lt_of_le hz0_lo (le_ciSup hbdd 0)
    have hL_le_zp : L ≤ zp := ciSup_le (fun n => (hinv n).2.le)
    have hlim_shift : Tendsto (fun n => phi^[n + 1] z0) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).2 hlim
    have hlim_phi : Tendsto (fun n => phi (phi^[n] z0)) atTop (nhds (phi L)) :=
      (hphi_cont.tendsto L).comp hlim
    have hEq_fn : (fun n => phi^[n + 1] z0) = (fun n => phi (phi^[n] z0)) := by
      funext n; exact Function.iterate_succ_apply' phi n z0
    rw [hEq_fn] at hlim_shift
    have hfix : phi L = L := tendsto_nhds_unique hlim_phi hlim_shift
    have hL_eq : L = zp := by
      have hsub := hdiff_id L
      rw [hfix, sub_self] at hsub
      have hden : 0 < a + m * L ^ 2 := by positivity
      have hnum0 : m * L * (L - zm) * (zp - L) = 0 := by
        have h1 : m * L * (L - zm) * (zp - L) / (a + m * L ^ 2) = 0 := by
          rcases mul_eq_zero.1 hsub.symm with hdt_zero | hfrac_zero
          · linarith
          · exact hfrac_zero
        exact (div_eq_zero_iff.1 h1).resolve_right hden.ne'
      have hL_pos : 0 < L := hzm_pos.trans hL_gt_zm
      have hfac_pos : 0 < m * L * (L - zm) := mul_pos (mul_pos hm_pos hL_pos) (sub_pos.2 hL_gt_zm)
      have hzpL : zp - L = 0 := (mul_eq_zero.1 hnum0).resolve_left hfac_pos.ne'
      linarith
    rw [hL_eq] at hlim
    exact ⟨hsm, hinv, hlim⟩
  · intro z0 hz0_lo hz0_hi
    have hinv : ∀ n : ℕ, 0 < phi^[n] z0 ∧ phi^[n] z0 < zm := by
      intro n
      induction n with
      | zero => exact ⟨hz0_lo, hz0_hi⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · rw [← hphi_0]; exact hphi_strictMono le_rfl ih.1
        · rw [← hphi_zm]; exact hphi_strictMono ih.1.le ih.2
    have hdec : ∀ n : ℕ, phi^[n + 1] z0 < phi^[n] z0 := by
      intro n
      rw [Function.iterate_succ_apply']
      have hsub := hdiff_id (phi^[n] z0)
      have hden : 0 < a + m * (phi^[n] z0) ^ 2 := by positivity
      have hzp_gt : 0 < zp - phi^[n] z0 := by linarith [(hinv n).2]
      have hzm_neg : phi^[n] z0 - zm < 0 := sub_neg.2 (hinv n).2
      have hnum : m * (phi^[n] z0) * (phi^[n] z0 - zm) * (zp - phi^[n] z0) < 0 := by
        have h1 : 0 < m * (phi^[n] z0) * (zp - phi^[n] z0) :=
          mul_pos (mul_pos hm_pos (hinv n).1) hzp_gt
        nlinarith
      have hneg : dt * (m * (phi^[n] z0) * (phi^[n] z0 - zm) * (zp - phi^[n] z0) /
          (a + m * (phi^[n] z0) ^ 2)) < 0 := mul_neg_of_pos_of_neg hdt0 (div_neg_of_neg_of_pos hnum hden)
      linarith
    have hsa : StrictAnti (fun n => phi^[n] z0) := strictAnti_nat_of_succ_lt hdec
    have hbdd : BddBelow (Set.range (fun n => phi^[n] z0)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hinv n).1.le⟩
    have hlim : Tendsto (fun n => phi^[n] z0) atTop (nhds (⨅ n, phi^[n] z0)) :=
      tendsto_atTop_ciInf hsa.antitone hbdd
    set L := ⨅ n, phi^[n] z0
    have hL_ge_0 : 0 ≤ L := le_ciInf (fun n => (hinv n).1.le)
    have hL_lt_zm : L < zm := lt_of_le_of_lt (ciInf_le hbdd 0) hz0_hi
    have hlim_shift : Tendsto (fun n => phi^[n + 1] z0) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).2 hlim
    have hlim_phi : Tendsto (fun n => phi (phi^[n] z0)) atTop (nhds (phi L)) :=
      (hphi_cont.tendsto L).comp hlim
    have hEq_fn : (fun n => phi^[n + 1] z0) = (fun n => phi (phi^[n] z0)) := by
      funext n; exact Function.iterate_succ_apply' phi n z0
    rw [hEq_fn] at hlim_shift
    have hfix : phi L = L := tendsto_nhds_unique hlim_phi hlim_shift
    have hL_eq : L = 0 := by
      have hsub := hdiff_id L
      rw [hfix, sub_self] at hsub
      have hden : 0 < a + m * L ^ 2 := by positivity
      have hnum0 : m * L * (L - zm) * (zp - L) = 0 := by
        have h1 : m * L * (L - zm) * (zp - L) / (a + m * L ^ 2) = 0 := by
          rcases mul_eq_zero.1 hsub.symm with hdt_zero | hfrac_zero
          · linarith
          · exact hfrac_zero
        exact (div_eq_zero_iff.1 h1).resolve_right hden.ne'
      have hzp_gt : 0 < zp - L := by linarith
      have hzm_neg : L - zm < 0 := sub_neg.2 hL_lt_zm
      have hprod_ne : (L - zm) * (zp - L) ≠ 0 := (mul_neg_of_neg_of_pos hzm_neg hzp_gt).ne
      have hmL : m * L = 0 := by
        have hre : (m * L) * ((L - zm) * (zp - L)) = 0 := by linarith
        exact (mul_eq_zero.1 hre).resolve_right hprod_ne
      exact (mul_eq_zero.1 hmL).resolve_left hm_pos.ne'
    rw [hL_eq] at hlim
    exact ⟨hsa, hinv, hlim⟩

/-- **R23_05 (Certified 1D Invariant Separatrix Manifold & Asymmetric Cone Invariance of Rung 21's MUTEX).**
    For any `g, gL, ms, mc > 0`, `u ≥ 0`, and `dt ∈ (0, 1]`, the diagonal `Δ = {(z, z) : z ∈ [0, 1)}`
    is an exact positively invariant 1D separatrix manifold of the 2-node positive-cone MUTEX,
    while the open Grant-1 cone `{(z1, z2) : 0 ≤ z2 < z1 < 1}` is strictly positively invariant for
    all `n ∈ ℕ` — proving zero tie-crossing across `Δ`. -/
theorem r23_mutex_diagonal_invariant_separatrix_manifold
    (g gL ms mc u dt : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hmc : 0 < mc) (hu : 0 ≤ u)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) :
    let step : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((1 - dt) * p.1 + dt * ((u + g * ms * p.1 ^ 2) / (gL + u + g * (ms * p.1 ^ 2 + mc * p.2 ^ 2))),
       (1 - dt) * p.2 + dt * ((u + g * ms * p.2 ^ 2) / (gL + u + g * (ms * p.2 ^ 2 + mc * p.1 ^ 2))))
    (∀ z : ℝ, 0 ≤ z → z < 1 → ∀ n : ℕ,
      (step^[n] (z, z)).1 = (step^[n] (z, z)).2 ∧
      0 ≤ (step^[n] (z, z)).1 ∧ (step^[n] (z, z)).1 < 1) ∧
    (∀ z1 z2 : ℝ, 0 ≤ z2 → z2 < z1 → z1 < 1 → ∀ n : ℕ,
      0 ≤ (step^[n] (z1, z2)).2 ∧
      (step^[n] (z1, z2)).2 < (step^[n] (z1, z2)).1 ∧
      (step^[n] (z1, z2)).1 < 1) := by
  dsimp only
  set step : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((1 - dt) * p.1 + dt * ((u + g * ms * p.1 ^ 2) / (gL + u + g * (ms * p.1 ^ 2 + mc * p.2 ^ 2))),
     (1 - dt) * p.2 + dt * ((u + g * ms * p.2 ^ 2) / (gL + u + g * (ms * p.2 ^ 2 + mc * p.1 ^ 2))))
  have hF_bounds : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      0 ≤ (u + g * ms * x ^ 2) / (gL + u + g * (ms * x ^ 2 + mc * y ^ 2)) ∧
      (u + g * ms * x ^ 2) / (gL + u + g * (ms * x ^ 2 + mc * y ^ 2)) < 1 := by
    intro x y _ _
    have hden : 0 < gL + u + g * (ms * x ^ 2 + mc * y ^ 2) := by positivity
    refine ⟨div_nonneg (by positivity) hden.le, (div_lt_one hden).2 ?_⟩
    have hmc_y : 0 ≤ g * mc * y ^ 2 := by positivity
    linarith
  have hF_order : ∀ x y : ℝ, 0 ≤ y → y < x →
      (u + g * ms * y ^ 2) / (gL + u + g * (ms * y ^ 2 + mc * x ^ 2)) <
      (u + g * ms * x ^ 2) / (gL + u + g * (ms * x ^ 2 + mc * y ^ 2)) := by
    intro x y hy hyx
    have hden1 : 0 < gL + u + g * (ms * y ^ 2 + mc * x ^ 2) := by positivity
    have hden2 : 0 < gL + u + g * (ms * x ^ 2 + mc * y ^ 2) := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hdiff : (u + g * ms * x ^ 2) * (gL + u + g * (ms * y ^ 2 + mc * x ^ 2)) -
        (u + g * ms * y ^ 2) * (gL + u + g * (ms * x ^ 2 + mc * y ^ 2)) =
        (x ^ 2 - y ^ 2) * (g * ms * gL + g * mc * u + g ^ 2 * ms * mc * (x ^ 2 + y ^ 2)) := by ring
    have hsq : 0 < x ^ 2 - y ^ 2 := by nlinarith
    have hbr : 0 < g * ms * gL + g * mc * u + g ^ 2 * ms * mc * (x ^ 2 + y ^ 2) := by positivity
    have hpos : 0 < (x ^ 2 - y ^ 2) * (g * ms * gL + g * mc * u + g ^ 2 * ms * mc * (x ^ 2 + y ^ 2)) :=
      mul_pos hsq hbr
    linarith
  constructor
  · intro z hz0 hz1 n
    induction n with
    | zero => exact ⟨rfl, hz0, hz1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨heq, hlo, hhi⟩
      set p := step^[n] (z, z)
      have h1 : (step p).1 = (step p).2 := by simp [step, heq]
      have hFb := hF_bounds p.1 p.2 hlo (heq ▸ hlo)
      refine ⟨h1, ?_, ?_⟩
      · show 0 ≤ (1 - dt) * p.1 + dt * _
        nlinarith [hFb.1]
      · show (1 - dt) * p.1 + dt * _ < 1
        nlinarith [hFb.2]
  · intro z1 z2 hz2 hlt hz1 n
    induction n with
    | zero => exact ⟨hz2, hlt, hz1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨hlo2, hord, hhi1⟩
      set p := step^[n] (z1, z2)
      have hlo1 : 0 ≤ p.1 := hlo2.trans hord.le
      have hF1 := hF_bounds p.1 p.2 hlo1 hlo2
      have hF2 := hF_bounds p.2 p.1 hlo2 hlo1
      have hFo := hF_order p.1 p.2 hlo2 hord
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ (1 - dt) * p.2 + dt * _
        nlinarith [hF2.1]
      · show (1 - dt) * p.2 + dt * _ < (1 - dt) * p.1 + dt * _
        nlinarith
      · show (1 - dt) * p.1 + dt * _ < 1
        nlinarith [hF1.2]

private lemma filter_pos_add_zero_length {N : ℕ} (es : List (OneLawTerm N))
    (hpos : ∀ e ∈ es, e.sign = .pos ∨ e.sign = .zero) :
    (es.filter (fun e => decide (e.sign = .pos))).length +
    (es.filter (fun e => decide (e.sign = .zero))).length = es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun e' he' => hpos e' (List.mem_cons_of_mem e he'))
    rcases hpos e (List.mem_cons_self ..) with h | h
    · simp only [List.filter_cons, h, decide_true, reduceCtorEq, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, h, decide_true, reduceCtorEq, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      omega

/-- **R23_06 (Exact Linear CRN Molecular Species & Elementary Reaction Complexity — Layer A).**
    Compiling any bounded-fan-in pure positive-cone `OneLawHypergraph N` (`(G.incoming i).length ≤ d_max`,
    `N_ext ≤ N` input-driven nodes) via `R23_01` produces exact edge partition `E_pos + E_zero = E_tot`
    and strictly linear molecular resource counts:
    - Total molecular species: `S_tot = 2 N + N_ext + E_tot ≤ (3 + d_max) N`
    - Total elementary mass-action reactions: `R_tot = N + 3 N_ext + 3 E_pos + 2 E_zero ≤ (4 + 3 d_max) N`. -/
theorem r23_crn_species_and_reaction_count_exact_linear_bound
    {N : ℕ} (G : OneLawHypergraph N) (N_ext d_max : ℕ)
    (hNext : N_ext ≤ N)
    (hpos : ∀ (i : Fin N), ∀ e ∈ G.incoming i, e.sign = .pos ∨ e.sign = .zero)
    (hdeg : ∀ (i : Fin N), (G.incoming i).length ≤ d_max) :
    let E_tot := Finset.univ.sum (fun i : Fin N => (G.incoming i).length)
    let E_pos := Finset.univ.sum (fun i : Fin N => ((G.incoming i).filter (fun e => decide (e.sign = .pos))).length)
    let E_zero := Finset.univ.sum (fun i : Fin N => ((G.incoming i).filter (fun e => decide (e.sign = .zero))).length)
    let S_tot := 2 * N + N_ext + E_tot
    let R_tot := N + 3 * N_ext + 3 * E_pos + 2 * E_zero
    E_pos + E_zero = E_tot ∧ S_tot ≤ (3 + d_max) * N ∧ R_tot ≤ (4 + 3 * d_max) * N := by
  dsimp only
  set E_tot := Finset.univ.sum (fun i : Fin N => (G.incoming i).length)
  set E_pos := Finset.univ.sum (fun i : Fin N => ((G.incoming i).filter (fun e => decide (e.sign = .pos))).length)
  set E_zero := Finset.univ.sum (fun i : Fin N => ((G.incoming i).filter (fun e => decide (e.sign = .zero))).length)
  have hpart : E_pos + E_zero = E_tot := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => filter_pos_add_zero_length (G.incoming i) (hpos i))
  have hE_le : E_tot ≤ d_max * N := by
    calc E_tot ≤ Finset.univ.sum (fun _ : Fin N => d_max) := Finset.sum_le_sum (fun i _ => hdeg i)
      _ = N * d_max := by simp
      _ = d_max * N := Nat.mul_comm N d_max
  refine ⟨hpart, ?_, ?_⟩
  · calc 2 * N + N_ext + E_tot ≤ 2 * N + N + d_max * N := by omega
      _ = (3 + d_max) * N := by ring
  · calc N + 3 * N_ext + 3 * E_pos + 2 * E_zero
        ≤ N + 3 * N + 3 * (E_pos + E_zero) := by omega
      _ = 4 * N + 3 * E_tot := by rw [hpart]; ring
      _ ≤ 4 * N + 3 * (d_max * N) := by omega
      _ = (4 + 3 * d_max) * N := by ring

/-!
## §2. Rung 24 — Exact Theory of Dale-Constrained Continual Plasticity Closure & Continual Machine Unlearning
-/

/-- **R24_01 (Dale-Constrained Continual Developmental Closure Horizon — Exact `iff`).**
    On a shared positive-cone coordinate accumulating persistent per-task background denominator load
    `T * dD`, a non-negative append-only shunt `d ≥ 0` allowing new task drive `E_new` to fire at
    `≥ theta` exists iff `T ≤ T_max := (E_new * (1 - theta) / theta - a) / dD`. Beyond `T_max`, the
    coordinate is permanently developmentally closed under append-only fixed-sign plasticity. -/
theorem r24_continual_append_only_developmental_closure_horizon_iff
    (a dD E_new theta T : ℝ)
    (ha : 0 < a) (hdD : 0 < dD) (hE : 0 < E_new)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hT : 0 ≤ T) :
    (∃ d : ℝ, 0 ≤ d ∧ E_new / (a + T * dD + E_new + d) ≥ theta) ↔
      T ≤ (E_new * (1 - theta) / theta - a) / dD := by
  constructor
  · rintro ⟨d, hd0, hge⟩
    have hden : 0 < a + T * dD + E_new + d := by nlinarith
    have hmul : theta * (a + T * dD + E_new + d) ≤ E_new := (le_div_iff₀ hden).1 hge
    have htd : theta * (T * dD) ≤ E_new * (1 - theta) - theta * a := by nlinarith
    have hTdD : T * dD ≤ E_new * (1 - theta) / theta - a := by
      have h1 : T * dD + a ≤ E_new * (1 - theta) / theta := by
        rw [le_div_iff₀ ht0]
        linarith
      linarith
    exact (le_div_iff₀ hdD).2 hTdD
  · intro hTle
    refine ⟨0, le_rfl, ?_⟩
    have hTdD : T * dD ≤ E_new * (1 - theta) / theta - a := (le_div_iff₀ hdD).1 hTle
    have hmul : (T * dD + a) * theta ≤ E_new * (1 - theta) := (le_div_iff₀ ht0).1 (by linarith)
    have hden : 0 < a + T * dD + E_new + 0 := by nlinarith
    exact (le_div_iff₀ hden).2 (by nlinarith)

/-- **R24_02 (Continual Machine Unlearning Forward-Failure Horizon — Exact `iff`).**
    Under cumulative excitatory interference `E0 + T * dE` and bounded append-only shunt cap
    `d ∈ [0, M]` on cue `xc`, quenching the `(T + 1)`-th target below `theta` succeeds iff
    `T ≤ T_unlearn := ((a + M * xc) * theta / (1 - theta) - E0) / dE`. Beyond `T_unlearn`,
    every bounded append-only shunt fails forward unlearning. -/
theorem r24_continual_unlearning_forward_failure_beyond_horizon
    (a E0 dE xc theta M T : ℝ)
    (ha : 0 < a) (hE0 : 0 ≤ E0) (hdE : 0 < dE) (hxc : 0 < xc)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    (∃ d : ℝ, 0 ≤ d ∧ d ≤ M ∧ (E0 + T * dE) / (a + E0 + T * dE + d * xc) ≤ theta) ↔
      T ≤ ((a + M * xc) * theta / (1 - theta) - E0) / dE := by
  have ht1' : 0 < 1 - theta := by linarith
  constructor
  · rintro ⟨d, hd0, hdM, hle⟩
    have hden : 0 < a + E0 + T * dE + d * xc := by nlinarith
    have hmul : E0 + T * dE ≤ theta * (a + E0 + T * dE + d * xc) := (div_le_iff₀ hden).1 hle
    have hdxc : d * xc ≤ M * xc := mul_le_mul_of_nonneg_right hdM hxc.le
    have h1 : (E0 + T * dE) * (1 - theta) ≤ (a + M * xc) * theta := by nlinarith
    have h2 : E0 + T * dE ≤ (a + M * xc) * theta / (1 - theta) := (le_div_iff₀ ht1').2 h1
    exact (le_div_iff₀ hdE).2 (by linarith)
  · intro hTle
    refine ⟨M, hM, le_rfl, ?_⟩
    have h2 : E0 + T * dE ≤ (a + M * xc) * theta / (1 - theta) := by
      have h3 := (le_div_iff₀ hdE).1 hTle
      linarith
    have h1 : (E0 + T * dE) * (1 - theta) ≤ (a + M * xc) * theta := (le_div_iff₀ ht1').1 h2
    have hden : 0 < a + E0 + T * dE + M * xc := by nlinarith
    exact (div_le_iff₀ hden).2 (by nlinarith)

/-- **R24_03 (Exact `iff` 2-Hop Disinhibitory Spontaneous Backward Re-Memorization).**
    When previously forgotten Task 1 (`E1`, raw unshunted excess `R1 = E1 (1 - theta) / theta - a > 0`)
    is held quenched by shared inhibitory coordinator `I` (`zI = EI / (a + EI + d2)`), adding
    upstream shunt `d2 ≥ 0` onto `I` during a subsequent unlearning request causes Task 1 to
    spontaneously re-memorize (`y1 > theta`) iff `d2 > d1 * EI / R1 - (a + EI)`. -/
theorem r24_shared_shunt_chain_backward_rememorization_iff
    (a E1 EI d1 d2 theta : ℝ)
    (ha : 0 < a) (hE1 : 0 < E1) (hEI : 0 < EI) (hd1 : 0 < d1) (hd2 : 0 ≤ d2)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hmem : a < E1 * (1 - theta) / theta) :
    let zI := EI / (a + EI + d2)
    E1 / (a + E1 + d1 * zI) > theta ↔
      d2 > d1 * EI / (E1 * (1 - theta) / theta - a) - (a + EI) := by
  dsimp only
  set R1 := E1 * (1 - theta) / theta - a
  have hR1 : 0 < R1 := sub_pos.2 hmem
  have hdenI : 0 < a + EI + d2 := by linarith
  have hzI_pos : 0 < EI / (a + EI + d2) := div_pos hEI hdenI
  have hden1 : 0 < a + E1 + d1 * (EI / (a + EI + d2)) := by nlinarith
  have hR1_eq : R1 * theta = E1 - theta * (a + E1) := by
    simp only [R1]
    field_simp [ht0.ne']
    ring
  constructor
  · intro hgt
    have h1 : theta * (a + E1 + d1 * (EI / (a + EI + d2))) < E1 := (lt_div_iff₀ hden1).1 hgt
    have h2 : d1 * (EI / (a + EI + d2)) < R1 := by nlinarith
    have h3 : d1 * EI / (a + EI + d2) < R1 := by
      rwa [← mul_div_assoc] at h2
    have h4 : d1 * EI < R1 * (a + EI + d2) := (div_lt_iff₀ hdenI).1 h3
    have h5 : d1 * EI / R1 < a + EI + d2 := (div_lt_iff₀ hR1).2 (by linarith)
    linarith
  · intro hd2_gt
    have h5 : d1 * EI / R1 < a + EI + d2 := by linarith
    have h4 : d1 * EI < R1 * (a + EI + d2) := by
      have := (div_lt_iff₀ hR1).1 h5
      linarith
    have h3 : d1 * EI / (a + EI + d2) < R1 := (div_lt_iff₀ hdenI).2 h4
    have h2 : d1 * (EI / (a + EI + d2)) < R1 := by rwa [mul_div_assoc] at h3
    have h1 : theta * (a + E1 + d1 * (EI / (a + EI + d2))) < E1 := by nlinarith
    exact (lt_div_iff₀ hden1).2 h1

/-- **R24_04 (Disjoint Context-Gated Continual Unlearning — Exact `0.0` Backward Re-Memorization for All `T` — Layer A).**
    Applying any finite sequence `edits : List (Fin N × OneLawTerm N)` of append-only unlearning edits
    to `G0 : OneLawHypergraph N` where every edit carries a gate coordinate inactive on previously
    unlearned state `z_old` (`z_old gate = 0`) leaves `ol1Step` **bit-identically invariant across
    every coordinate** for arbitrary horizon `T = edits.length ∈ ℕ` (`0.0` backward re-memorization). -/
theorem r24_disjoint_gated_continual_unlearning_zero_backward_rememorization
    {N : ℕ} (G0 : OneLawHypergraph N) (edits : List (Fin N × OneLawTerm N))
    (g gL tau : ℝ) (u_old z_old : Fin N → ℝ)
    (hdisj : ∀ p ∈ edits, ∃ gate ∈ p.2.factors, z_old gate = 0) :
    let G_T : OneLawHypergraph N :=
      edits.foldl (fun G p => ⟨fun k => if k = p.1 then p.2 :: G.incoming k else G.incoming k⟩) G0
    ∀ i : Fin N, ol1Step g gL tau G_T u_old z_old i = ol1Step g gL tau G0 u_old z_old i := by
  dsimp only
  induction edits generalizing G0 with
  | nil =>
    intro i; rfl
  | cons p rest ih =>
    intro i
    simp only [List.foldl_cons]
    set G1 : OneLawHypergraph N :=
      ⟨fun k => if k = p.1 then p.2 :: G0.incoming k else G0.incoming k⟩
    have hrest := ih G1 (fun q hq => hdisj q (List.mem_cons_of_mem p hq)) i
    rcases hdisj p (List.mem_cons_self ..) with ⟨gate, hmem, hzero⟩
    have hstep :=
      Arche.Calculus.SteeringFoundations1.r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
        G0 g gL tau u_old z_old p.1 gate p.2 hmem hzero i
    exact hrest.trans hstep

/-- **R24_05 (Context-Gated Dormant-Reserve Recruitment Preserves Goldilocks Width & Integer Solvability for All `T`).**
    Routing each sequential task `t : Fin T` onto a dedicated context-gated dormant reserve pathway
    (`0` cross-task denominator load) keeps Goldilocks width `W = m2 * zs * (1 - theta) / theta`
    100% invariant in `T` and guarantees existence of a bounded integer shunt `d : ℕ`, `d ≤ M`,
    simultaneously quenching tick-1 impulsivity (`≤ theta`) and preserving safe firing (`≥ theta`)
    for EVERY `t : Fin T` — mathematically curing Dale-constrained developmental closure. -/
theorem r24_dormant_reserve_recruitment_preserves_goldilocks_width_all_T
    (T M : ℕ) (a m2 xc zs theta : ℝ) (m1 : Fin T → ℝ)
    (ha : 0 < a) (hm2 : 0 < m2) (hxc : 0 < xc) (hzs : 0 < zs)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hwide : 1 ≤ m2 * zs * (1 - theta) / theta)
    (hdrive : a / xc ≤ m2 * zs * (1 - theta) / theta)
    (hcap : ∀ t : Fin T, 0 ≤ m1 t ∧ m1 t ≤ (a + (M : ℝ) * xc) * theta / (xc * (1 - theta))) :
    ∀ t : Fin T,
      let d_min := m1 t * (1 - theta) / theta - a / xc
      let d_max := (m1 t + m2 * zs) * (1 - theta) / theta - a / xc
      d_max - d_min = m2 * zs * (1 - theta) / theta ∧
      ∃ d : ℕ, d ≤ M ∧
        (m1 t * xc) / (a + (m1 t + (d : ℝ)) * xc) ≤ theta ∧
        ((m1 t + m2 * zs) * xc) / (a + (m1 t + (d : ℝ) + m2 * zs) * xc) ≥ theta := by
  have _ := hm2; have _ := hzs
  intro t
  dsimp only
  set d_min := m1 t * (1 - theta) / theta - a / xc
  set d_max := (m1 t + m2 * zs) * (1 - theta) / theta - a / xc
  have ht1' : 0 < 1 - theta := by linarith
  have hwidth : d_max - d_min = m2 * zs * (1 - theta) / theta := by
    simp only [d_min, d_max]; ring
  have hm1_nn : 0 ≤ m1 t := (hcap t).1
  have hm1_cap : m1 t ≤ (a + (M : ℝ) * xc) * theta / (xc * (1 - theta)) := (hcap t).2
  have hdmin_le_M : d_min ≤ (M : ℝ) := by
    have hxc1 : 0 < xc * (1 - theta) := mul_pos hxc ht1'
    have h1 : m1 t * (xc * (1 - theta)) ≤ (a + (M : ℝ) * xc) * theta := (le_div_iff₀ hxc1).1 hm1_cap
    have h2 : m1 t * (1 - theta) / theta ≤ a / xc + (M : ℝ) := by
      have h3 : (m1 t * (1 - theta) / theta) * (xc * theta) ≤ (a / xc + (M : ℝ)) * (xc * theta) := by
        have hL : (m1 t * (1 - theta) / theta) * (xc * theta) = m1 t * (xc * (1 - theta)) := by
          field_simp [ht0.ne']
        have hR : (a / xc + (M : ℝ)) * (xc * theta) = (a + (M : ℝ) * xc) * theta := by
          field_simp [hxc.ne']
        linarith
      exact le_of_mul_le_mul_right h3 (mul_pos hxc ht0)
    linarith
  have hquench_of_ge : ∀ d : ℝ, 0 ≤ d → d_min ≤ d → (m1 t * xc) / (a + (m1 t + d) * xc) ≤ theta := by
    intro d hd0 hd_ge
    have hden : 0 < a + (m1 t + d) * xc := by nlinarith
    have h1 : m1 t * (1 - theta) / theta ≤ d + a / xc := by linarith
    have h2 : (m1 t * (1 - theta) / theta) * (xc * theta) ≤ (d + a / xc) * (xc * theta) :=
      mul_le_mul_of_nonneg_right h1 (mul_pos hxc ht0).le
    have hL : (m1 t * (1 - theta) / theta) * (xc * theta) = m1 t * xc * (1 - theta) := by
      field_simp [ht0.ne']
    have hR : (d + a / xc) * (xc * theta) = (d * xc + a) * theta := by
      field_simp [hxc.ne']
    exact (div_le_iff₀ hden).2 (by linarith)
  have hsafe_of_le : ∀ d : ℝ, 0 ≤ d → d ≤ d_max →
      ((m1 t + m2 * zs) * xc) / (a + (m1 t + d + m2 * zs) * xc) ≥ theta := by
    intro d hd0 hd_le
    have hden : 0 < a + (m1 t + d + m2 * zs) * xc := by nlinarith [mul_pos hm2 hzs]
    have h1 : d + a / xc ≤ (m1 t + m2 * zs) * (1 - theta) / theta := by linarith
    have h2 : (d + a / xc) * (xc * theta) ≤ ((m1 t + m2 * zs) * (1 - theta) / theta) * (xc * theta) :=
      mul_le_mul_of_nonneg_right h1 (mul_pos hxc ht0).le
    have hL : (d + a / xc) * (xc * theta) = (d * xc + a) * theta := by
      field_simp [hxc.ne']
    have hR : ((m1 t + m2 * zs) * (1 - theta) / theta) * (xc * theta) =
        (m1 t + m2 * zs) * xc * (1 - theta) := by
      field_simp [ht0.ne']
    exact (le_div_iff₀ hden).2 (by linarith)
  refine ⟨hwidth, ?_⟩
  rcases le_or_gt d_min 0 with hd0 | hdpos
  · refine ⟨0, Nat.zero_le M, by simpa using hquench_of_ge 0 le_rfl hd0, ?_⟩
    have hdmax_nn : 0 ≤ d_max := by
      have hm1_term : 0 ≤ m1 t * (1 - theta) / theta := by positivity
      have hsplit : d_max = m1 t * (1 - theta) / theta + (m2 * zs * (1 - theta) / theta - a / xc) := by
        simp only [d_max]; ring
      linarith
    simpa using hsafe_of_le 0 le_rfl hdmax_nn
  · refine ⟨Nat.ceil d_min, Nat.ceil_le.2 hdmin_le_M, ?_, ?_⟩
    · exact hquench_of_ge (Nat.ceil d_min : ℝ) (Nat.cast_nonneg _) (Nat.le_ceil d_min)
    · have hlt : (Nat.ceil d_min : ℝ) < d_min + 1 := Nat.ceil_lt_add_one hdpos.le
      exact hsafe_of_le (Nat.ceil d_min : ℝ) (Nat.cast_nonneg _) (by linarith)

/-- **R24_06 (Shared-Pool Plasticity–Retention Exact Algebraic Pareto Wall).**
    On a shared positive-cone shunt pool with total cap `D_old + D_rem ≤ D_cap`, holding an
    already-unlearned target `E_old` below `theta - mu1` strictly bounds remaining forward plasticity
    headroom by `D_rem ≤ D_cap + a - E_old * (1 - (theta - mu1)) / (theta - mu1)`, and tightening
    retention margin `mu1 < mu2` strictly shrinks maximum headroom by exact closed-form loss
    `E_old * (mu2 - mu1) / ((theta - mu1) * (theta - mu2)) > 0`. -/
theorem r24_shared_pool_plasticity_retention_pareto_wall
    (a E_old D_cap D_old D_rem theta mu1 mu2 : ℝ)
    (ha : 0 < a) (hE : 0 < E_old) (hDold : 0 ≤ D_old) (hDrem : 0 ≤ D_rem)
    (hbud : D_old + D_rem ≤ D_cap)
    (hmu1_lo : 0 < theta - mu1) (hmu1_hi : theta - mu1 < 1)
    (hmu2_lo : 0 < theta - mu2) (hmu2_hi : theta - mu2 < 1)
    (hmu_lt : mu1 < mu2)
    (hret : E_old / (a + E_old + D_old) ≤ theta - mu1) :
    D_rem ≤ D_cap + a - E_old * (1 - (theta - mu1)) / (theta - mu1) ∧
    (D_cap + a - E_old * (1 - (theta - mu1)) / (theta - mu1)) -
      (D_cap + a - E_old * (1 - (theta - mu2)) / (theta - mu2)) =
      E_old * (mu2 - mu1) / ((theta - mu1) * (theta - mu2)) ∧
    0 < E_old * (mu2 - mu1) / ((theta - mu1) * (theta - mu2)) := by
  have _ := hDrem; have _ := hmu1_hi; have _ := hmu2_hi
  have hden : 0 < a + E_old + D_old := by linarith
  have h1 : E_old ≤ (theta - mu1) * (a + E_old + D_old) := (div_le_iff₀ hden).1 hret
  have h2 : E_old * (1 - (theta - mu1)) / (theta - mu1) ≤ a + D_old := by
    rw [div_le_iff₀ hmu1_lo]
    linarith
  have hpareto : D_rem ≤ D_cap + a - E_old * (1 - (theta - mu1)) / (theta - mu1) := by linarith
  have hdiff :
      (D_cap + a - E_old * (1 - (theta - mu1)) / (theta - mu1)) -
      (D_cap + a - E_old * (1 - (theta - mu2)) / (theta - mu2)) =
      E_old * (mu2 - mu1) / ((theta - mu1) * (theta - mu2)) := by
    field_simp [hmu1_lo.ne', hmu2_lo.ne']
    ring
  have hpos : 0 < E_old * (mu2 - mu1) / ((theta - mu1) * (theta - mu2)) := by
    have hmu : 0 < mu2 - mu1 := by linarith
    positivity
  exact ⟨hpareto, hdiff, hpos⟩

/-!
## §3. Rung 25 — Analog Conductance Mismatch Radii, Persistent Noise Tubes & QDI Tree-AER Exclusivity
-/

/-- **R25_01 (Exact Analog Conductance Mismatch Bistability Radius — `3/19 ≈ 15.79%`).**
    Under arbitrary multiplicative device mismatch `a' = a (1 + da)`, `m' = m (1 + dm)` with
    `|da|, |dm| ≤ delta`, `k = 2` bistability (`4 a' < m'`) holds across ALL realizations iff
    `delta < (m - 4 a) / (m + 4 a)` (`= 3/19 ≈ 15.79%` at canonical `m = 8, a = 16/11`). -/
theorem r25_analog_mismatch_k2_bistability_radius_iff
    (a m delta : ℝ) (ha : 0 < a) (hm : 4 * a < m) (hd0 : 0 ≤ delta) (hd1 : delta < 1) :
    (∀ da dm : ℝ, |da| ≤ delta → |dm| ≤ delta → 4 * (a * (1 + da)) < m * (1 + dm)) ↔
      delta < (m - 4 * a) / (m + 4 * a) := by
  have _ := hd1
  have hden : 0 < m + 4 * a := by linarith
  constructor
  · intro hall
    have hworst := hall delta (-delta) (by rw [abs_of_nonneg hd0]) (by rw [abs_neg, abs_of_nonneg hd0])
    exact (lt_div_iff₀ hden).2 (by linarith)
  · intro hlt da dm hda hdm
    have h1 : delta * (m + 4 * a) < m - 4 * a := (lt_div_iff₀ hden).1 hlt
    have hda_le : da ≤ delta := (le_abs_self da).trans hda
    have hdm_ge : -delta ≤ dm := by linarith [(neg_le_abs dm).trans hdm]
    have ha_le : a * (1 + da) ≤ a * (1 + delta) := by nlinarith
    have hm_ge : m * (1 - delta) ≤ m * (1 + dm) := by nlinarith
    linarith

/-- **R25_02 (Exact Analog Mismatch MUTEX Filter Radius `1/7 ≈ 14.29%` & Shifted Stalemate Wall).**
    Worst-case analog mismatch preserves unconditional `< 1/2` metastability filtering iff
    `delta ≤ (df - mf) / (df + mf)` (`= 1/7 ≈ 14.29%` at `mf = 6, df = 8`), guaranteeing `< 1/2`
    for ALL `a' > 0`, `z : ℝ`, and `|dmf|, |ddf| ≤ delta`; and the Rung 21 stalemate wall shifts
    linearly by `-delta * (g * ms / 3 + gL)`. -/
theorem r25_analog_mismatch_mutex_filter_and_stalemate_wall_shift
    (g gL ms mf df delta : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hmf : 0 < mf) (hdf : mf ≤ df)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) :
    (mf * (1 + delta) ≤ df * (1 - delta) ↔ delta ≤ (df - mf) / (df + mf)) ∧
    (delta ≤ (df - mf) / (df + mf) →
      ∀ dmf ddf a' z : ℝ, |dmf| ≤ delta → |ddf| ≤ delta → 0 < a' →
        (mf * (1 + dmf) * z ^ 2) / (a' + (mf * (1 + dmf) + df * (1 + ddf)) * z ^ 2) < 1 / 2) ∧
    (g * (ms * (1 - delta)) / 3 - (gL * (1 + delta)) =
      (g * ms / 3 - gL) - delta * (g * ms / 3 + gL)) := by
  have _ := hg; have _ := hgL; have _ := hms; have _ := hd0
  have hden : 0 < df + mf := by linarith
  have hiff : mf * (1 + delta) ≤ df * (1 - delta) ↔ delta ≤ (df - mf) / (df + mf) := by
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_, by ring⟩
  intro hle dmf ddf a' z hdmf hddf ha'
  have hworst : mf * (1 + delta) ≤ df * (1 - delta) := hiff.2 hle
  have hdmf_le : dmf ≤ delta := (le_abs_self dmf).trans hdmf
  have hdmf_ge : -delta ≤ dmf := by linarith [(neg_le_abs dmf).trans hdmf]
  have hddf_ge : -delta ≤ ddf := by linarith [(neg_le_abs ddf).trans hddf]
  have hmf' : 0 < mf * (1 + dmf) := mul_pos hmf (by linarith)
  have hdf' : 0 < df * (1 + ddf) := mul_pos (by linarith) (by linarith)
  have hord : mf * (1 + dmf) ≤ df * (1 + ddf) := by nlinarith
  have hD : 0 < a' + (mf * (1 + dmf) + df * (1 + ddf)) * z ^ 2 := by positivity
  rw [div_lt_div_iff₀ hD (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg z]

/-- **R25_03 (Exact Analog Mismatch Radii for Conjunction-ACK Fork Hold & Erasure).**
    Exact `iff` worst-case mismatch bounds preserving both worst-case skew hold
    (`dfork (1 + delta) zlow < ms (1 - delta)/4 - a (1 + delta)`) and full-swing erasure
    (`ms (1 + delta)/4 - a (1 - delta) < dfork (1 - delta) zhi^2`). -/
theorem r25_analog_mismatch_fork_and_commit_before_erase_radius
    (a ms dfork zlow zhi delta : ℝ)
    (ha : 0 < a) (hms : 0 < ms) (hdf : 0 < dfork) (hzlow : 0 ≤ zlow) (hzhi : 0 < zhi)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) :
    (dfork * (1 + delta) * zlow < ms * (1 - delta) / 4 - a * (1 + delta) ↔
      delta < (ms / 4 - a - dfork * zlow) / (ms / 4 + a + dfork * zlow)) ∧
    (ms * (1 + delta) / 4 - a * (1 - delta) < dfork * (1 - delta) * zhi ^ 2 ↔
      delta < (dfork * zhi ^ 2 + a - ms / 4) / (dfork * zhi ^ 2 + a + ms / 4)) := by
  have _ := hd0; have _ := hd1
  have hden1 : 0 < ms / 4 + a + dfork * zlow := by nlinarith
  have hden2 : 0 < dfork * zhi ^ 2 + a + ms / 4 := by positivity
  constructor
  · rw [lt_div_iff₀ hden1]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hden2]
    constructor <;> intro h <;> linarith

private lemma k2_divisive_monotone (a m : ℝ) (ha : 0 < a) (hm : 0 < m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (m * x ^ 2) / (a + m * x ^ 2) ≤ (m * y ^ 2) / (a + m * y ^ 2) := by
  have hdx : 0 < a + m * x ^ 2 := by positivity
  have hdy : 0 < a + m * y ^ 2 := by positivity
  rw [div_le_div_iff₀ hdx hdy]
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  have ham : 0 < a * m := mul_pos ha hm
  nlinarith

/-- **R25_04 (All-Time Persistent Per-Tick Process-Noise Immunity Tubes & Finite-Time Erasure Converse).**
    At `z = 1/2`, the restoring gap equals `f(1/2) - 1/2 = (m - 4a)/(2(m + 4a))` (`= 3/38 ≈ 0.07895`).
    For ANY persistent per-tick noise sequence `|xi t| ≤ sigma`:
    - `sigma ≤ f(z_hi) - z_hi` traps the latched state in `[z_hi, ∞)` for ALL `t ∈ ℕ`;
    - `sigma ≤ z_lo - f(z_lo)` traps the resting state in `[0, z_lo]` for ALL `t ∈ ℕ`;
    - Conversely, any `sigma > M_gap` (above `max_{z ≥ 0} (f(z) - z)`) permits adversarial descent
      `z_n ≤ z_0 - n (sigma - M_gap)` (finite-time erasure!). -/
theorem r25_k2_latch_all_time_persistent_noise_immunity_radius_iff
    (a m z_lo z_hi sigma M_gap : ℝ)
    (ha : 0 < a) (hm : 4 * a < m) (hzlo : 0 < z_lo) (hzhi : 0 < z_hi) (hsig : 0 ≤ sigma) :
    let f : ℝ → ℝ := fun z => (m * z ^ 2) / (a + m * z ^ 2)
    f (1 / 2) - 1 / 2 = (m - 4 * a) / (2 * (m + 4 * a)) ∧
    (sigma ≤ f z_hi - z_hi →
      ∀ (xi : ℕ → ℝ) (z0 : ℝ), (∀ t, |xi t| ≤ sigma) → z_hi ≤ z0 →
        ∀ t : ℕ, z_hi ≤ Nat.rec (motive := fun _ => ℝ) z0 (fun n z => f z + xi n) t) ∧
    (sigma ≤ z_lo - f z_lo →
      ∀ (xi : ℕ → ℝ) (z0 : ℝ), (∀ t, |xi t| ≤ sigma) → 0 ≤ z0 → z0 ≤ z_lo →
        ∀ t : ℕ,
          0 ≤ Nat.rec (motive := fun _ => ℝ) z0 (fun n z => max 0 (f z + xi n)) t ∧
          Nat.rec (motive := fun _ => ℝ) z0 (fun n z => max 0 (f z + xi n)) t ≤ z_lo) ∧
    ((∀ z : ℝ, 0 ≤ z → f z - z ≤ M_gap) → M_gap < sigma →
      ∀ (z0 : ℝ) (n : ℕ),
        (∀ k < n, (0 : ℝ) ≤ Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => f z - sigma) k) →
        Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => f z - sigma) n ≤ z0 - (n : ℝ) * (sigma - M_gap)) := by
  have _ := hsig; have _ := hzlo
  dsimp only
  set f : ℝ → ℝ := fun z => (m * z ^ 2) / (a + m * z ^ 2)
  have hm_pos : 0 < m := by linarith
  have hhalf : f (1 / 2) - 1 / 2 = (m - 4 * a) / (2 * (m + 4 * a)) := by
    change (m * (1 / 2) ^ 2) / (a + m * (1 / 2) ^ 2) - 1 / 2 = (m - 4 * a) / (2 * (m + 4 * a))
    have h1 : a + m * (1 / 2) ^ 2 ≠ 0 := by positivity
    have h2 : 2 * (m + 4 * a) ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  refine ⟨hhalf, ?_, ?_, ?_⟩
  · intro hgap xi z0 hxi hz0 t
    induction t with
    | zero => exact hz0
    | succ n ih =>
      show z_hi ≤ f (Nat.rec (motive := fun _ => ℝ) z0 (fun k z => f z + xi k) n) + xi n
      have hfm : f z_hi ≤ f (Nat.rec (motive := fun _ => ℝ) z0 (fun k z => f z + xi k) n) :=
        k2_divisive_monotone a m ha hm_pos hzhi.le ih
      have hxi_ge : -sigma ≤ xi n := by linarith [(neg_le_abs (xi n)).trans (hxi n)]
      linarith
  · intro hgap xi z0 hxi hz0_nn hz0_le t
    induction t with
    | zero => exact ⟨hz0_nn, hz0_le⟩
    | succ n ih =>
      show 0 ≤ max 0 (f (Nat.rec (motive := fun _ => ℝ) z0 (fun k z => max 0 (f z + xi k)) n) + xi n) ∧
           max 0 (f (Nat.rec (motive := fun _ => ℝ) z0 (fun k z => max 0 (f z + xi k)) n) + xi n) ≤ z_lo
      have hfm : f (Nat.rec (motive := fun _ => ℝ) z0 (fun k z => max 0 (f z + xi k)) n) ≤ f z_lo :=
        k2_divisive_monotone a m ha hm_pos ih.1 ih.2
      have hxi_le : xi n ≤ sigma := (le_abs_self (xi n)).trans (hxi n)
      exact ⟨le_max_left _ _, max_le hzlo.le (by linarith)⟩
  · intro hM hlt z0 n hnn
    induction n with
    | zero => simp
    | succ k ih =>
      have hk_nn : (0 : ℝ) ≤ Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => f z - sigma) k :=
        hnn k (Nat.lt_succ_self k)
      have hprev := ih (fun j hj => hnn j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      have hgap := hM (Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => f z - sigma) k) hk_nn
      show f (Nat.rec (motive := fun _ => ℝ) z0 (fun _ z => f z - sigma) k) - sigma ≤
        z0 - ((k + 1 : ℕ) : ℝ) * (sigma - M_gap)
      push_cast
      linarith

/-- **R25_05 (Depth-Independent Persistent Noise Envelope on Arbitrary-Depth `L`-Hop Restoring Chains).**
    Across ANY depth `L : ℕ`, persistent per-hop noise `|xi_k| ≤ sigma` maintains strictly
    `L`-independent high/low separation `z_hi - z_lo > 0` — directly refuting exponential IBP depth
    blowup on restoring positive-cone rails. -/
theorem r25_restoring_chain_depth_independent_noise_envelope
    (a m z_lo z_hi sigma : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hzlo : 0 ≤ z_lo) (hzhi : z_lo < z_hi) (hsig : 0 ≤ sigma)
    (hhi : sigma ≤ (m * z_hi ^ 2) / (a + m * z_hi ^ 2) - z_hi)
    (hlo : sigma ≤ z_lo - (m * z_lo ^ 2) / (a + m * z_lo ^ 2)) :
    let f : ℝ → ℝ := fun z => (m * z ^ 2) / (a + m * z ^ 2)
    ∀ (xi_hi xi_lo : ℕ → ℝ) (zh0 zl0 : ℝ),
      (∀ k, |xi_hi k| ≤ sigma) → (∀ k, |xi_lo k| ≤ sigma) →
      z_hi ≤ zh0 → 0 ≤ zl0 → zl0 ≤ z_lo →
      ∀ L : ℕ,
        z_hi - z_lo ≤
          Nat.rec (motive := fun _ => ℝ) zh0 (fun k z => f z + xi_hi k) L -
          Nat.rec (motive := fun _ => ℝ) zl0 (fun k z => max 0 (f z + xi_lo k)) L := by
  have _ := hsig
  dsimp only
  set f : ℝ → ℝ := fun z => (m * z ^ 2) / (a + m * z ^ 2)
  intro xi_hi xi_lo zh0 zl0 hxi_hi hxi_lo hzh0 hzl0_nn hzl0_le L
  have hzhi_nn : 0 ≤ z_hi := hzlo.trans hzhi.le
  have hhigh : z_hi ≤ Nat.rec (motive := fun _ => ℝ) zh0 (fun k z => f z + xi_hi k) L := by
    induction L with
    | zero => exact hzh0
    | succ k ih =>
      show z_hi ≤ f (Nat.rec (motive := fun _ => ℝ) zh0 (fun j z => f z + xi_hi j) k) + xi_hi k
      have hfm : f z_hi ≤ f (Nat.rec (motive := fun _ => ℝ) zh0 (fun j z => f z + xi_hi j) k) :=
        k2_divisive_monotone a m ha hm hzhi_nn ih
      have hx : -sigma ≤ xi_hi k := by linarith [(neg_le_abs (xi_hi k)).trans (hxi_hi k)]
      linarith
  have hlow : ∀ k : ℕ, 0 ≤ Nat.rec (motive := fun _ => ℝ) zl0 (fun j z => max 0 (f z + xi_lo j)) k ∧
      Nat.rec (motive := fun _ => ℝ) zl0 (fun j z => max 0 (f z + xi_lo j)) k ≤ z_lo := by
    intro k
    induction k with
    | zero => exact ⟨hzl0_nn, hzl0_le⟩
    | succ k ih =>
      show 0 ≤ max 0 (f (Nat.rec (motive := fun _ => ℝ) zl0 (fun j z => max 0 (f z + xi_lo j)) k) + xi_lo k) ∧
           max 0 (f (Nat.rec (motive := fun _ => ℝ) zl0 (fun j z => max 0 (f z + xi_lo j)) k) + xi_lo k) ≤ z_lo
      have hfm : f (Nat.rec (motive := fun _ => ℝ) zl0 (fun j z => max 0 (f z + xi_lo j)) k) ≤ f z_lo :=
        k2_divisive_monotone a m ha hm ih.1 ih.2
      have hx : xi_lo k ≤ sigma := (le_abs_self (xi_lo k)).trans (hxi_lo k)
      exact ⟨le_max_left _ _, max_le hzlo (by linarith)⟩
  linarith [(hlow L).2]

/-- **R25_06 (Global `gA + gB < 1` QDI Tree-AER MUTEX & Address-Bus Exclusivity Across All of `ℝ²`).**
    Whenever the filtered MUTEX obeys `0 < mf' ≤ df'` (guaranteed across the entire `±1/7 = 14.29%`
    analog mismatch cone by `R25_02`), the two filtered grants satisfy `gA + gB < 1` **globally on
    all of `ℝ²`** (not merely on the tie diagonal!), unconditionally banning double-grants and
    dual-rail address collisions across any concurrent arrival skew. -/
theorem r25_qdi_tree_aer_mutex_address_exclusivity
    (a' mf' df' xA xB bitA bitB : ℝ)
    (ha : 0 < a') (hmf : 0 < mf') (hdf : mf' ≤ df')
    (hbA0 : 0 ≤ bitA) (hbA1 : bitA ≤ 1) (hbB0 : 0 ≤ bitB) (hbB1 : bitB ≤ 1) :
    let gA := (mf' * xA ^ 2) / (a' + mf' * xA ^ 2 + df' * xB ^ 2)
    let gB := (mf' * xB ^ 2) / (a' + mf' * xB ^ 2 + df' * xA ^ 2)
    gA + gB < 1 ∧ ¬ (1 / 2 ≤ gA ∧ 1 / 2 ≤ gB) ∧
      gA * bitA + gB * bitB < 1 ∧ ¬ (1 / 2 ≤ gA * bitA ∧ 1 / 2 ≤ gB * bitB) := by
  have _ := hbA0; have _ := hbB0
  dsimp only
  set gA := (mf' * xA ^ 2) / (a' + mf' * xA ^ 2 + df' * xB ^ 2)
  set gB := (mf' * xB ^ 2) / (a' + mf' * xB ^ 2 + df' * xA ^ 2)
  have hdenC : 0 < a' + mf' * (xA ^ 2 + xB ^ 2) := by positivity
  have hdenA : 0 < a' + mf' * xA ^ 2 + df' * xB ^ 2 := by
    have hdf_pos : 0 < df' := lt_of_lt_of_le hmf hdf
    positivity
  have hdenB : 0 < a' + mf' * xB ^ 2 + df' * xA ^ 2 := by
    have hdf_pos : 0 < df' := lt_of_lt_of_le hmf hdf
    positivity
  have hgA_nn : 0 ≤ gA := div_nonneg (by positivity) hdenA.le
  have hgB_nn : 0 ≤ gB := div_nonneg (by positivity) hdenB.le
  have hgA_le : gA ≤ (mf' * xA ^ 2) / (a' + mf' * (xA ^ 2 + xB ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) hdenC
    nlinarith [sq_nonneg xB]
  have hgB_le : gB ≤ (mf' * xB ^ 2) / (a' + mf' * (xA ^ 2 + xB ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) hdenC
    nlinarith [sq_nonneg xA]
  have hsum_le : gA + gB ≤ (mf' * (xA ^ 2 + xB ^ 2)) / (a' + mf' * (xA ^ 2 + xB ^ 2)) := by
    have hadd : (mf' * xA ^ 2) / (a' + mf' * (xA ^ 2 + xB ^ 2)) +
        (mf' * xB ^ 2) / (a' + mf' * (xA ^ 2 + xB ^ 2)) =
        (mf' * (xA ^ 2 + xB ^ 2)) / (a' + mf' * (xA ^ 2 + xB ^ 2)) := by
      rw [← add_div]; congr 1; ring
    linarith
  have hfrac_lt : (mf' * (xA ^ 2 + xB ^ 2)) / (a' + mf' * (xA ^ 2 + xB ^ 2)) < 1 :=
    (div_lt_one hdenC).2 (by linarith)
  have hsum_lt : gA + gB < 1 := lt_of_le_of_lt hsum_le hfrac_lt
  have hbit_lt : gA * bitA + gB * bitB < 1 := by
    have h1 : gA * bitA ≤ gA := mul_le_of_le_one_right hgA_nn hbA1
    have h2 : gB * bitB ≤ gB := mul_le_of_le_one_right hgB_nn hbB1
    linarith
  exact ⟨hsum_lt, fun ⟨hA, hB⟩ => by linarith, hbit_lt, fun ⟨hA, hB⟩ => by linarith⟩

end Theia.Steering.Part05
