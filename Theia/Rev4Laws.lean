import Mathlib
import Arche.Core

/-!
# Pure One-Law Topological Organism Rev. 4 (`SB1–SB6` & `HP1–HP8`) Laws (`TopologicalOrganismRev4Laws`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) of the
structural and dynamical laws governing the Rev. 4 human-parity Pure One-Law Topological Organism
(`SB1–SB6` sensory boundary & receptor transduction + `HP1–HP8` bilateral, limbic, counterstream,
hyperdirect BG, two-stage sleep, and cerebellar architecture), composing directly atop
`Arche.Core`:

1. **`SB2 / HP1` (Living Hop-0 Receptors & Staggered Cubic Recruitment):**
   `sb2_sensoryReceptor_oneTickDarkRest`, `sb2_sensoryReceptor_nakaRushton_weberCompression`, and
   `hp1_staggeredRecruitment_orderMonotonicity`.
2. **`HP2` (Planar Non-Wrapping Bilateral Reflection & Callosal Symmetry/Disparity):**
   `hp2_planarClamp_noTorusWrap_and_reflection`, `hp2_bilateralReflection_orbitEquivariance`, and
   `hp2_callosalAsymmetry_zeroOnMirror_posOnBreak`.
3. **`HP3` (Jensen-Safe Zero-Arbitrage Appetitive/Aversive Routing & `vp_gaba` Omission Extinction):**
   `hp3_ceaApp_excluded_zeroArbitrage_allTrajectories` and
   `hp3_omissionShunt_monotoneExtinguish_preservesDeepF4a`.
4. **`HP4` (`Order-2` Apical-Basal Reality Firewall & Top-Down Pop-Out):**
   `hp4_apicalBasal_realityFirewall_zeroDarkHallucination` and `hp4_apicalPopout_targetBeatsDistractor`.
5. **`HP5` (Hyperdirect `STN` Conflict Brake & Anti-Parkinsonian `STN <-> GPe` Release):**
   `hp5_stnConflict_strictlySeparatesRivalsFromUncontested` and `hp5_stn_gpe_antiParkinsonianRelease`.
6. **`HP7` (Ordered Two-Stage `NREM -> REM` Wave Taps & Continuous Motor Atonia):**
   `hp7_nrem_rem_orderedWaveTaps` and `hp7_continuousTrnAndRem_motorAtonia`.
7. **`HP8` (`Order-3` `4`-Claw Granule Separation, `IO` Error Contraction & `pall_out`-Gated `DCN`):**
   `hp8_granuleOrder3_contextSeparation`, `hp8_inferiorOlive_errorContraction_and_zeroRpeLeak`,
   and `hp8_dcn_pallGated_mthal_collapse`.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Rev4Laws

open Arche.Core

/-! ## §1. `SB2 / HP1` — Living Hop-0 Sensory Receptors & Staggered Recruitment -/

/-- A Hop-0 sensory receptor coordinate `s` obeys `SB2`: every incoming hyperedge is a pure
denominator shunt (`s_e = 0`, so `S_s(z) = 0` identically). -/
def IsHop0SensoryReceptor {N : ℕ} (G : OneLawHypergraph N) (s : Fin N) : Prop :=
  ∀ e ∈ G.incoming s, e.sign = .zero

/-- **1-tick sensory dark rest (`SB2`).** Any Hop-0 sensory receptor (`S_s = 0`) returns exact `0`
in a single substep whenever external flux vanishes (`u s = 0`), for arbitrary internal state `z`. -/
theorem sb2_sensoryReceptor_oneTickDarkRest {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (s : Fin N) (hs : IsHop0SensoryReceptor G s)
    (u z : Fin N → ℝ) (hu : u s = 0) :
    ol1Step g gL tau G u z s = 0 :=
  ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z s hu fun e he hne =>
    absurd (hs e he) hne

/-- **Hop-0 Naka-Rushton Weber compression & strict `< 1` ceiling (`SB2 / HP1`).**
Every Hop-0 sensory receptor reduces identically to `u_s / (g_L + |u_s| + g D_s(z))`; raising
pure-denominator adaptation `D1 < D2` strictly compresses positive response while keeping it
strictly below `1`. -/
theorem sb2_sensoryReceptor_nakaRushton_weberCompression {N : ℕ} (g gL : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (G : OneLawHypergraph N) (s : Fin N)
    (hs : IsHop0SensoryReceptor G s) (u z : Fin N → ℝ) (u_pos D1 D2 : ℝ)
    (hu : 0 < u_pos) (hD1 : 0 ≤ D1) (hD12 : D1 < D2) :
    ol1Target g gL G u z s = u s / (gL + |u s| + g * G.denomSum z s) ∧
    u_pos / (gL + u_pos + g * D2) < u_pos / (gL + u_pos + g * D1) ∧
    u_pos / (gL + u_pos + g * D1) < 1 := by
  have hS0 : G.signedSum z s = 0 := by
    unfold OneLawHypergraph.signedSum
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    simp [hs e he, TermSign.toReal]
  have hd1 : 0 < gL + u_pos + g * D1 := by nlinarith
  have hd2 : 0 < gL + u_pos + g * D2 := by nlinarith
  refine ⟨by unfold ol1Target; rw [hS0, mul_zero, add_zero],
    div_lt_div_of_pos_left hu hd1 (by nlinarith), (div_lt_one hd1).2 (by nlinarith)⟩

/-- **Staggered `k = 1, 2, 3` cubic recruitment monotonicity & sub-unit threshold ordering (`HP1`).**
For `0 ≤ x < y`, linear/quadratic/cubic recruitment drives and their divisive targets all rise
strictly with stimulus flux; for `0 < x < 1`, `x^3 < x^2 < x`, creating parameter-free staggered
recruitment ladders without float thresholds. -/
theorem hp1_staggeredRecruitment_orderMonotonicity (g gL m x y : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hx : 0 ≤ x) (hxy : x < y) :
    (∀ k : ℕ, 1 ≤ k →
      (g * (m * x ^ k)) / (gL + g * (m * x ^ k)) <
      (g * (m * y ^ k)) / (gL + g * (m * y ^ k))) ∧
    (0 < x → x < 1 → x ^ 3 < x ^ 2 ∧ x ^ 2 < x) := by
  constructor
  · intro k hk
    have hpow : x ^ k < y ^ k := pow_lt_pow_left₀ hxy hx (by omega)
    have hxn : 0 ≤ x ^ k := pow_nonneg hx k
    have hyn : 0 ≤ y ^ k := pow_nonneg (hx.trans hxy.le) k
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hgap : 0 < gL * g * m * (y ^ k - x ^ k) :=
      mul_pos (mul_pos (mul_pos hgL hg) hm) (by linarith)
    linarith [show g * (m * y ^ k) * (gL + g * (m * x ^ k)) -
      g * (m * x ^ k) * (gL + g * (m * y ^ k)) = gL * g * m * (y ^ k - x ^ k) by ring]
  · intro hx0 hx1
    exact ⟨by nlinarith [sq_pos_of_pos hx0], by nlinarith⟩

/-! ## §2. `HP2` — Planar Non-Wrapping Bilateral Reflection & Callosal Symmetry/Disparity -/

/-- Planar non-wrapping local neighbor pair `(n1, n2)` along an axis of length `G` (`G ≥ 4`):
border `0 ↦ (1, 2)`, interior `k ↦ (k - 1, k + 1)`, border `G - 1 ↦ (G - 2, G - 3)`. -/
def planarClampNeighbors (G : ℕ) (k : ℕ) : ℕ × ℕ :=
  if k = 0 then (1, 2)
  else if k + 1 = G then (G - 2, G - 3)
  else (k - 1, k + 1)

/-- **Zero torus wraparound & exact bilateral reflection equivariance of planar clamping (`HP2`).**
For any grid width `G ≥ 4`:
1. Top/left border `k = 0` never connects to `G - 1`, and bottom/right border `G - 1` never
   connects to `0` (`0` torus wraparound);
2. Reflecting `k ↦ G - 1 - k` maps the unordered neighbor pair of `k` onto the reflected neighbor
   pair of `G - 1 - k`;
3. For every even grid width `G = 2 * h`, the homotopic callosal mirror `G - 1 - c` is strictly
   contralateral (`G - 1 - c ≠ c`, zero self-loops). -/
theorem hp2_planarClamp_noTorusWrap_and_reflection (G : ℕ) (hG : 4 ≤ G) :
    ((planarClampNeighbors G 0).1 ≠ G - 1 ∧ (planarClampNeighbors G 0).2 ≠ G - 1) ∧
    ((planarClampNeighbors G (G - 1)).1 ≠ 0 ∧ (planarClampNeighbors G (G - 1)).2 ≠ 0) ∧
    (∀ k < G,
      let (a, b) := planarClampNeighbors G k
      let (a', b') := planarClampNeighbors G (G - 1 - k)
      (a' = G - 1 - a ∧ b' = G - 1 - b) ∨ (a' = G - 1 - b ∧ b' = G - 1 - a)) ∧
    (Even G → ∀ c < G, G - 1 - c ≠ c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold planarClampNeighbors; simp; omega
  · unfold planarClampNeighbors
    have hne : G - 1 ≠ 0 := by omega
    have htop : G - 1 + 1 = G := by omega
    simp [hne, htop]; omega
  · intro k hk
    dsimp only [planarClampNeighbors]
    by_cases hk0 : k = 0
    · subst hk0
      have hne : G - 1 ≠ 0 := by omega
      have htop : G - 1 + 1 = G := by omega
      simp only [ite_true, Nat.sub_zero, hne, ite_false, htop]
      left; omega
    · by_cases hkt : k + 1 = G
      · have hkval : k = G - 1 := by omega
        have href0 : G - 1 - k = 0 := by omega
        simp only [hk0, ite_false, hkt, ite_true, href0]
        left; omega
      · have href0 : G - 1 - k ≠ 0 := by omega
        have hreft : G - 1 - k + 1 ≠ G := by omega
        simp only [hk0, ite_false, hkt, href0, hreft]
        right; omega
  · rintro ⟨h, rfl⟩ c hc
    omega

/-- **Bilateral reflection equivariance across homotopic callosal pairs (`HP2`).**
Any bilateral reflection automorphism `ρ` (`ρ ∘ ρ = id`, `IsHypergraphAut G ρ`) preserves
exact hemisphere equality `z(t, ρ i) = z(t, i)` for all `t : ℕ` under mirror-symmetric sensory
inputs from zero birth. -/
theorem hp2_bilateralReflection_orbitEquivariance {N : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (ρ : Fin N ≃ Fin N) (hρ : IsHypergraphAut G ρ)
    (u : ℕ → Fin N → ℝ) (hu : ∀ t i, u t (ρ i) = u t i) :
    ∀ t : ℕ, ∀ i : Fin N,
      ol1Iter g gL tau G u (fun _ => 0) t (ρ i) = ol1Iter g gL tau G u (fun _ => 0) t i :=
  ol3_graphAutomorphism_zeroBirth_orbitSymmetry g gL tau G ρ hρ u hu

/-- **Callosal disparity (`F1a`) vanishes identically on mirror-symmetric states and fires strictly
positive on broken symmetry (`HP2`).** -/
theorem hp2_callosalAsymmetry_zeroOnMirror_posOnBreak (g gL tau m x y : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let asym := g * (m * x - m * y) / (gL + g * (m * x + m * y))
    (x = y → asym = 0 ∧ shrinkTau tau asym = 0) ∧
    (y < x → 0 < asym) ∧
    (x < y → asym < 0) := by
  dsimp only
  have hden : 0 < gL + g * (m * x + m * y) := by positivity
  refine ⟨fun hxy => ?_, fun hlt => ?_, fun hgt => ?_⟩
  · subst hxy
    have h0 : g * (m * x - m * x) / (gL + g * (m * x + m * x)) = 0 := by ring
    exact ⟨h0, by rw [h0]; exact shrinkTau_zero htau⟩
  · exact div_pos (mul_pos hg (by nlinarith)) hden
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg (by nlinarith)) hden

/-! ## §3. `HP3` — Jensen-Safe Zero-Arbitrage Appetitive/Aversive Routing & Omission Extinction -/

/-- **Jensen-safe zero-arbitrage appetitive routing (`HP3`, `OL5.4`).** Adding arbitrary `CeA`
appetitive vigor (`cea_app -> da_tonic / PFC WM`) or aversive broadcast edges targeting coordinates
`≠ rpe` leaves `rpe_global` structurally unchanged and guarantees `∑ t : Fin T, rpe(t) ≤ 0`
across every zero-nourishment trajectory (`0` wirehead arbitrage). -/
theorem hp3_ceaApp_excluded_zeroArbitrage_allTrajectories {N T : ℕ} (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (extras : List (Fin N × OneLawTerm N)) (rpe food : Fin N)
    (hrpe : IsZeroArbitrageRPECoord G rpe food)
    (hexcl : ∀ p ∈ extras, p.1 ≠ rpe)
    (u z : Fin T → Fin N → ℝ) (hu : ∀ t : Fin T, u t rpe = 0) (hfood : ∀ t : Fin T, z t food = 0) :
    let G' := G.addBroadcastEdges extras
    (∀ t : Fin T, ol1Step g gL tau G' (u t) (z t) rpe ≤ 0) ∧
    ∑ t : Fin T, ol1Step g gL tau G' (u t) (z t) rpe ≤ 0 := by
  intro G'
  have hrpe' : IsZeroArbitrageRPECoord G' rpe food := by
    intro e he
    rw [addBroadcastEdges_incoming_eq G extras hexcl] at he
    exact hrpe e he
  exact ⟨fun t => ol5_zeroArbitrage_rpe_step_nonpos g gL tau hg hgL htau G' rpe food hrpe'
      (u t) (z t) (hu t) (hfood t),
    ol5_zeroArbitrage_closedCycle_nonpos g gL tau hg hgL htau G' rpe food hrpe' u z hu hfood⟩

/-- **Monotone self-extinguishing `vp_gaba` omission shunt preserves deep `F4a` `d0` memories (`HP3`).**
1. Raising the pure-denominator omission shunt `0 ≤ sh1 < sh2` onto `(exp_a, exp_b)` strictly
   attenuates any positive expectation latch `E > 0`;
2. Once `sh > (g * m - g_L) / g`, the latch map `(g * m * x) / (g_L + g * (m * x + sh))` is
   strictly contractive (`< x`) for every `x > 0` (clean extinction to `0`);
3. Adding omission-shunt edges targeting only expectation coordinates (`≠ d0`) leaves deep `F4a`
   `d0` memory updates identically invariant. -/
theorem hp3_omissionShunt_monotoneExtinguish_preservesDeepF4a {N : ℕ} (g gL tau m E sh1 sh2 : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hE : 0 < E) (hsh1 : 0 ≤ sh1) (hsh12 : sh1 < sh2)
    (G : OneLawHypergraph N) (omitEdges : List (Fin N × OneLawTerm N))
    (d0 : Fin N) (hdisj : ∀ p ∈ omitEdges, p.1 ≠ d0) (u z : Fin N → ℝ) :
    (g * E) / (gL + g * (E + sh2)) < (g * E) / (gL + g * (E + sh1)) ∧
    (∀ sh x : ℝ, (g * m - gL) / g ≤ sh → 0 < x →
      (g * (m * x)) / (gL + g * (m * x + sh)) < x) ∧
    ol1Step g gL tau (G.addBroadcastEdges omitEdges) u z d0 = ol1Step g gL tau G u z d0 := by
  have hd1 : 0 < gL + g * (E + sh1) := by positivity
  refine ⟨div_lt_div_of_pos_left (mul_pos hg hE) hd1 (by nlinarith), ?_,
    (ol2_unrestrictedFanOut_zeroSenderBackloading g gL tau G omitEdges u z d0 hdisj).2.2⟩
  intro sh x hsh hx
  have hgsh : g * m - gL ≤ g * sh := by
    have := (div_le_iff₀ hg).1 hsh; linarith
  have hden : 0 < gL + g * (m * x + sh) := by
    have : 0 < g * (m * x) := mul_pos hg (mul_pos hm hx)
    nlinarith
  rw [div_lt_iff₀ hden]
  have hquad : 0 < g * m * x ^ 2 := mul_pos (mul_pos hg hm) (sq_pos_of_pos hx)
  nlinarith

/-! ## §4. `HP4` — `Order-2` Apical-Basal Reality Firewall & Top-Down Pop-Out -/

/-- An `HP4` apical-gated cortical `L2/3` coordinate: every active (`s_e ≠ 0`) incoming hyperedge
(bottom-up `L4 -> L2/3` and top-down `Order-2` `(lower_L4, higher_L6)`) includes `l4`. -/
def IsApicalGatedFeedbackCoord {N : ℕ} (G : OneLawHypergraph N) (l23 l4 : Fin N) : Prop :=
  ∀ e ∈ G.incoming l23, e.sign ≠ .zero → l4 ∈ e.factors

/-- **Apical-basal reality firewall (`HP4`, `OL3.2`).** Whenever physical bottom-up arrival is
absent (`z l4 = 0`) and `u l23 = 0`, `ol1Step` on `l23` is identically `0` for EVERY top-down
`higher_L6` working-memory state (`0` dark hallucination). -/
theorem hp4_apicalBasal_realityFirewall_zeroDarkHallucination {N : ℕ} (g gL tau : ℝ)
    (htau : 0 ≤ tau) (G : OneLawHypergraph N) (l23 l4 : Fin N)
    (hfire : IsApicalGatedFeedbackCoord G l23 l4) (u z : Fin N → ℝ)
    (hu : u l23 = 0) (hl4 : z l4 = 0) :
    ol1Step g gL tau G u z l23 = 0 :=
  ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z l23 hu fun e he hs =>
    ⟨l4, hfire e he hs, hl4⟩

/-- **Top-down `Order-2` apical pop-out strictly amplifies target over distractor (`HP4`).**
When target and distractor columns share equal bottom-up drive `l4 > 0`, adding `Order-2` apical
feedback `m_fb * l4 * l6` (`l6 > 0`) strictly boosts target output over the un-boosted distractor
(and even more strongly under nonnegative translaminar clutter shunting `sh_clutter ≥ 0`). -/
theorem hp4_apicalPopout_targetBeatsDistractor (g gL m_ff m_fb l4 l6 sh_clutter : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hff : 0 < m_ff) (hfb : 0 < m_fb)
    (hl4 : 0 < l4) (hl6 : 0 < l6) (hcl : 0 ≤ sh_clutter) :
    let dist := (g * (m_ff * l4)) / (gL + g * (m_ff * l4 + sh_clutter))
    let targ := (g * (m_ff * l4 + m_fb * (l4 * l6))) / (gL + g * (m_ff * l4 + m_fb * (l4 * l6)))
    dist < targ := by
  dsimp only
  have hboost : 0 < m_fb * (l4 * l6) := mul_pos hfb (mul_pos hl4 hl6)
  have hbase : 0 < m_ff * l4 := mul_pos hff hl4
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hgap : 0 < gL * g * (m_fb * (l4 * l6)) + g ^ 2 * (m_ff * l4 + m_fb * (l4 * l6)) * sh_clutter := by
    positivity
  linarith [show g * (m_ff * l4 + m_fb * (l4 * l6)) * (gL + g * (m_ff * l4 + sh_clutter)) -
    g * (m_ff * l4) * (gL + g * (m_ff * l4 + m_fb * (l4 * l6))) =
    gL * g * (m_fb * (l4 * l6)) + g ^ 2 * (m_ff * l4 + m_fb * (l4 * l6)) * sh_clutter by ring]

/-! ## §5. `HP5` — Hyperdirect `STN` Conflict Brake & Anti-Parkinsonian `STN <-> GPe` Release -/

/-- **Hyperdirect `STN` cubic conflict brake separates rival competition from uncontested action (`HP5`).**
With `Order-2` pairwise co-activation `a * b` sharpened by the `Order-3` cubic gate `(a * b)^3`,
uncontested plans (`c = 0`) produce exact `0` brake while rival conflict (`0 ≤ c < b`, `a > 0`)
produces strictly higher `STN` output. -/
theorem hp5_stnConflict_strictlySeparatesRivalsFromUncontested (g gL m a b c sh_gpe : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b)
    (hsh : 0 ≤ sh_gpe) :
    let u_uncont := m * (a * c) ^ 3
    let u_rival := m * (a * b) ^ 3
    (c = 0 → (g * u_uncont) / (gL + g * (u_uncont + sh_gpe)) = 0) ∧
    (g * u_uncont) / (gL + g * (u_uncont + sh_gpe)) <
      (g * u_rival) / (gL + g * (u_rival + sh_gpe)) := by
  dsimp only
  have hac : 0 ≤ a * c := mul_nonneg ha.le hc
  have hab : a * c < a * b := mul_lt_mul_of_pos_left hcb ha
  have hcub : (a * c) ^ 3 < (a * b) ^ 3 := pow_lt_pow_left₀ hab hac (by norm_num)
  have h1 : 0 ≤ m * (a * c) ^ 3 := mul_nonneg hm.le (pow_nonneg hac 3)
  have h2 : 0 < m * (a * b) ^ 3 := mul_pos hm (pow_pos (mul_pos ha hb) 3)
  constructor
  · intro hc0; subst hc0; simp
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hgap : 0 < g * (gL + g * sh_gpe) * (m * (a * b) ^ 3 - m * (a * c) ^ 3) :=
      mul_pos (mul_pos hg (by positivity)) (by nlinarith)
    linarith [show g * (m * (a * b) ^ 3) * (gL + g * (m * (a * c) ^ 3 + sh_gpe)) -
      g * (m * (a * c) ^ 3) * (gL + g * (m * (a * b) ^ 3 + sh_gpe)) =
      g * (gL + g * sh_gpe) * (m * (a * b) ^ 3 - m * (a * c) ^ 3) by ring]

/-- **Anti-Parkinsonian `STN -> GPe (s_e = 0) -| STN` release & diffuse Pallidum brake (`HP5`).**
1. Raising `STN` (`0 ≤ stn_low < stn_high`) strictly suppresses Pallidum output via pure-denominator
   shunting (`m1 * stn + m2 * stn^2`);
2. Once rival conflict clears (`0 ≤ conf_after < conf_before`) and reciprocal `STN -> GPe` damper
   raises `GPe` (`0 ≤ gpe_low ≤ gpe_high`), `STN` strictly releases below its peak, returning to
   exact `0` when conflict vanishes (`conf_after = 0`). -/
theorem hp5_stn_gpe_antiParkinsonianRelease
    (g gL num D_base m1 m2 stn_low stn_high conf_after conf_before gpe_low gpe_high : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hD : 0 ≤ D_base) (hnum : num ≠ 0) (hm1 : 0 < m1) (hm2 : 0 ≤ m2)
    (hslow : 0 ≤ stn_low) (hsdrop : stn_low < stn_high)
    (hca : 0 ≤ conf_after) (hcb : conf_after < conf_before)
    (hgl : 0 ≤ gpe_low) (hgh : gpe_low ≤ gpe_high) :
    |num / (gL + g * (D_base + (m1 * stn_high + m2 * stn_high ^ 2)))| <
      |num / (gL + g * (D_base + (m1 * stn_low + m2 * stn_low ^ 2)))| ∧
    (g * conf_after) / (gL + g * (conf_after + m1 * gpe_high + m2 * gpe_high ^ 2)) <
      (g * conf_before) / (gL + g * (conf_before + m1 * gpe_low + m2 * gpe_low ^ 2)) ∧
    (conf_after = 0 →
      (g * conf_after) / (gL + g * (conf_after + m1 * gpe_high + m2 * gpe_high ^ 2)) = 0) := by
  have hsh_lt : m1 * stn_low + m2 * stn_low ^ 2 < m1 * stn_high + m2 * stn_high ^ 2 := by
    have hsq : stn_low ^ 2 < stn_high ^ 2 := by nlinarith
    nlinarith
  have hpart1 := (ol4_daPause_d2_strictDisinhibition g gL 0 num D_base
    (m1 * stn_low + m2 * stn_low ^ 2) (m1 * stn_high + m2 * stn_high ^ 2)
    hg hgL le_rfl hD hnum (by positivity) hsh_lt).1
  have hconf_pos : 0 < conf_before := hca.trans_lt hcb
  have hgpe_le : m1 * gpe_low + m2 * gpe_low ^ 2 ≤ m1 * gpe_high + m2 * gpe_high ^ 2 := by
    have hsq : gpe_low ^ 2 ≤ gpe_high ^ 2 := by nlinarith
    nlinarith
  have hge : 0 ≤ gpe_high := hgl.trans hgh
  have hpart2 : (g * conf_after) / (gL + g * (conf_after + m1 * gpe_high + m2 * gpe_high ^ 2)) <
      (g * conf_before) / (gL + g * (conf_before + m1 * gpe_low + m2 * gpe_low ^ 2)) := by
    have hd1 : 0 < gL + g * (conf_after + m1 * gpe_high + m2 * gpe_high ^ 2) := by positivity
    have hd2 : 0 < gL + g * (conf_before + m1 * gpe_low + m2 * gpe_low ^ 2) := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have h1 : 0 < g * gL * (conf_before - conf_after) := mul_pos (mul_pos hg hgL) (by linarith)
    have h2 : 0 ≤ g ^ 2 * ((m1 * gpe_high + m2 * gpe_high ^ 2) * conf_before -
        (m1 * gpe_low + m2 * gpe_low ^ 2) * conf_after) := by
      have : (m1 * gpe_low + m2 * gpe_low ^ 2) * conf_after ≤
          (m1 * gpe_high + m2 * gpe_high ^ 2) * conf_before :=
        mul_le_mul hgpe_le hcb.le hca (by positivity)
      exact mul_nonneg (sq_nonneg g) (by linarith)
    linarith [show g * conf_before * (gL + g * (conf_after + m1 * gpe_high + m2 * gpe_high ^ 2)) -
      g * conf_after * (gL + g * (conf_before + m1 * gpe_low + m2 * gpe_low ^ 2)) =
      g * gL * (conf_before - conf_after) + g ^ 2 * ((m1 * gpe_high + m2 * gpe_high ^ 2) * conf_before -
        (m1 * gpe_low + m2 * gpe_low ^ 2) * conf_after) by ring]
  exact ⟨hpart1, hpart2, fun hc0 => by subst hc0; simp⟩

/-! ## §6. `HP7` — Ordered Two-Stage `NREM -> REM` Sleep Wave Taps & Continuous Motor Atonia -/

/-- **Ordered two-stage `NREM -> REM` wave taps along the `F7a` discharge ladder (`HP7`).**
1. In `NREM` (`trn > 0, vis > 0, s52 = 0`), `nremTarget > 0` while `remTarget = 0` (`ACh` quiet);
2. In `REM` (`trn > 0, vis > 0, s52 > 0`), the midpoint tap `s52` strictly suppresses `nremTarget`
   via pure-denominator shunting while igniting `remTarget > 0` (driving internal `ach_plast > 0`);
3. Upon wake (`trn = 0`), both `nremTarget` and `remTarget` vanish identically. -/
theorem hp7_nrem_rem_orderedWaveTaps (g gL m trn vis s52 : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (htrn : 0 < trn) (hvis : 0 < vis) (hs : 0 < s52) :
    let nrem := fun t s => (g * (m * t * vis)) / (gL + g * (m * t * vis + m * s + m * s ^ 2))
    let rem := fun t s => (g * (m * t * s)) / (gL + g * (m * t * s))
    (0 < nrem trn 0 ∧ rem trn 0 = 0) ∧
    (nrem trn s52 < nrem trn 0 ∧ 0 < rem trn s52) ∧
    (nrem 0 s52 = 0 ∧ rem 0 s52 = 0) := by
  dsimp only
  have htv : 0 < m * trn * vis := mul_pos (mul_pos hm htrn) hvis
  have hts : 0 < m * trn * s52 := mul_pos (mul_pos hm htrn) hs
  refine ⟨⟨div_pos (mul_pos hg htv) (by positivity), by simp⟩,
    ⟨?_, div_pos (mul_pos hg hts) (by positivity)⟩, ⟨by simp, by simp⟩⟩
  have hd0 : 0 < gL + g * (m * trn * vis + m * 0 + m * (0 : ℝ) ^ 2) := by positivity
  have hs_pos : 0 < g * (m * s52 + m * s52 ^ 2) := by positivity
  exact div_lt_div_of_pos_left (mul_pos hg htv) hd0 (by linarith)

/-- **Continuous `TRN` + pontine `REM` motor atonia across both sleep stages (`HP7`, `OL3.2`).**
Any nonzero motor drive `num ≠ 0` is strictly attenuated during `NREM` (`trn > 0`) relative to
wake (`0`), and further strictly attenuated during `REM` (`trn > 0, rem > 0`) by the added
pontine pure-denominator shunt `m_rem * rem^2`. -/
theorem hp7_continuousTrnAndRem_motorAtonia (g gL num D_base m_trn m_rem trn rem : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hD : 0 ≤ D_base) (hnum : num ≠ 0)
    (hm_t : 0 < m_trn) (hm_r : 0 < m_rem) (htrn : 0 < trn) (hrem : 0 < rem) :
    |num / (gL + g * (D_base + (m_trn * trn ^ 2 + m_rem * rem ^ 2)))| <
      |num / (gL + g * (D_base + m_trn * trn ^ 2))| ∧
    |num / (gL + g * (D_base + m_trn * trn ^ 2))| <
      |num / (gL + g * (D_base + 0))| := by
  have ht2 : 0 < m_trn * trn ^ 2 := mul_pos hm_t (sq_pos_of_pos htrn)
  have hr2 : 0 < m_rem * rem ^ 2 := mul_pos hm_r (sq_pos_of_pos hrem)
  exact ⟨(ol4_daPause_d2_strictDisinhibition g gL 0 num D_base (m_trn * trn ^ 2)
      (m_trn * trn ^ 2 + m_rem * rem ^ 2) hg hgL le_rfl hD hnum ht2.le (by linarith)).1,
    (ol4_daPause_d2_strictDisinhibition g gL 0 num D_base 0 (m_trn * trn ^ 2)
      hg hgL le_rfl hD hnum le_rfl ht2).1⟩

/-! ## §7. `HP8` — `Order-3` `4`-Claw Granule Separation, `IO` Contraction & `pall_out`-Gated `DCN` -/

/-- **Marr-Albus `Order-3` `4`-claw Granule context separation & Golgi sparsity (`HP8`).**
1. Missing any single factor `(mf_ctx = 0 ∨ mf_eff = 0 ∨ mf_delay = 0)` collapses granule activity
   to exact `0`;
2. Matching all three positive factors yields strictly positive response;
3. Raising Golgi pure-denominator inhibition `0 ≤ golgi1 < golgi2` strictly sharpens sparsity. -/
theorem hp8_granuleOrder3_contextSeparation (g gL m ctx eff del golgi1 golgi2 : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hg1 : 0 ≤ golgi1) (hg12 : golgi1 < golgi2) :
    let gc := fun c e d sh => (g * (m * (c * e * d))) / (gL + g * (m * |c * e * d| + sh))
    ((ctx = 0 ∨ eff = 0 ∨ del = 0) → gc ctx eff del golgi1 = 0) ∧
    (0 < ctx → 0 < eff → 0 < del →
      0 < gc ctx eff del golgi2 ∧ gc ctx eff del golgi2 < gc ctx eff del golgi1) := by
  dsimp only
  constructor
  · rintro (rfl | rfl | rfl) <;> simp
  · intro hc he hd
    have hp : 0 < ctx * eff * del := mul_pos (mul_pos hc he) hd
    have hnum : 0 < g * (m * (ctx * eff * del)) := mul_pos hg (mul_pos hm hp)
    have hg2 : 0 ≤ golgi2 := (hg1.trans_lt hg12).le
    have hden1 : 0 < gL + g * (m * |ctx * eff * del| + golgi1) := by positivity
    have hden2 : 0 < gL + g * (m * |ctx * eff * del| + golgi2) := by positivity
    exact ⟨div_pos hnum hden2, div_lt_div_of_pos_left hnum hden1 (by nlinarith)⟩

/-- **Inferior Olive (`IO`) error contraction with `0` positive `rpe_global` (`HP8`, `OL5.4`).**
1. The `IO` sensory-prediction error `ioErr(pred, actual)` vanishes iff `pred = actual` and
   contracts strictly as forward prediction approaches physical re-afference
   (`0 ≤ pred1 < pred2 ≤ actual`);
2. Adding arbitrary cerebellar / `IO` edges targeting coordinates `≠ rpe` leaves `rpe_global`
   strictly `≤ 0` across every zero-nourishment trajectory (`0.0`-trainer VIP wirehead immunity). -/
theorem hp8_inferiorOlive_errorContraction_and_zeroRpeLeak {N T : ℕ} (g gL tau m actual pred1 pred2 : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hm : 0 < m)
    (hp1 : 0 ≤ pred1) (hp12 : pred1 < pred2) (hp2a : pred2 ≤ actual)
    (G : OneLawHypergraph N) (cbEdges : List (Fin N × OneLawTerm N)) (rpe food : Fin N)
    (hrpe : IsZeroArbitrageRPECoord G rpe food) (hnoRpe : ∀ p ∈ cbEdges, p.1 ≠ rpe)
    (u z : Fin T → Fin N → ℝ) (hu : ∀ t : Fin T, u t rpe = 0) (hfood : ∀ t : Fin T, z t food = 0) :
    let ioErr := fun p a => (g * (m * a - m * p)) / (gL + g * (m * |a| + m * |p|))
    ioErr actual actual = 0 ∧
    0 ≤ ioErr pred2 actual ∧
    ioErr pred2 actual < ioErr pred1 actual ∧
    ∑ t : Fin T, ol1Step g gL tau (G.addBroadcastEdges cbEdges) (u t) (z t) rpe ≤ 0 := by
  dsimp only
  have ha : 0 < actual := (hp1.trans_lt hp12).trans_le hp2a
  have hp2 : 0 < pred2 := hp1.trans_lt hp12
  have hden1 : 0 < gL + g * (m * |actual| + m * |pred1|) := by positivity
  have hden2 : 0 < gL + g * (m * |actual| + m * |pred2|) := by positivity
  have habs : |actual| = actual ∧ |pred1| = pred1 ∧ |pred2| = pred2 :=
    ⟨abs_of_pos ha, abs_of_nonneg hp1, abs_of_pos hp2⟩
  refine ⟨by ring, div_nonneg (mul_nonneg hg.le (by nlinarith)) hden2.le, ?_,
    (hp3_ceaApp_excluded_zeroArbitrage_allTrajectories g gL tau hg.le hgL htau G cbEdges rpe food
      hrpe hnoRpe u z hu hfood).2⟩
  rw [habs.1, habs.2.1] at hden1
  rw [habs.1, habs.2.2] at hden2
  rw [habs.1, habs.2.1, habs.2.2]
  rw [div_lt_div_iff₀ hden2 hden1]
  have h1 : 0 < g * gL * m * (pred2 - pred1) := mul_pos (mul_pos (mul_pos hg hgL) hm) (by linarith)
  have h2 : 0 < 2 * g ^ 2 * m ^ 2 * actual * (pred2 - pred1) :=
    mul_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hm)) ha) (by linarith)
  linarith [show g * (m * actual - m * pred1) * (gL + g * (m * actual + m * pred2)) -
    g * (m * actual - m * pred2) * (gL + g * (m * actual + m * pred1)) =
    g * gL * m * (pred2 - pred1) + 2 * g ^ 2 * m ^ 2 * actual * (pred2 - pred1) by ring]

/-- **`pall_out`-gated `DCN -> Motor Thalamus` exact `0` collapse (`HP8`, `OL4.4`).**
When every active (`s_e ≠ 0`) incoming edge on `mthal` (including cerebellar `DCN` facilitation
`+6 * (pall_out, dcn_fac)`) carries `pall_out ∈ e.factors`, severing or closing `pall_out = 0`
forces `ol1Step` on `mthal` to exact `0` identically across arbitrary `dcn_fac` and `dcn_veto`. -/
theorem hp8_dcn_pallGated_mthal_collapse {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (mthal pall : Fin N) (u z : Fin N → ℝ)
    (hu : u mthal = 0)
    (hgated : ∀ e ∈ G.incoming mthal, e.sign ≠ .zero → pall ∈ e.factors)
    (hpall0 : z pall = 0) :
    ol1Step g gL tau G u z mthal = 0 :=
  ol4_cutSet_zeroes_downstream_when_noBypass g gL tau htau G {pall} u z mthal hu
    (fun e he hs => ⟨pall, Finset.mem_singleton_self pall, hgated e he hs⟩)
    (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact hpall0)

end Theia.Rev4Laws
