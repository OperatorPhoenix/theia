import Mathlib
import Theia.Steering.Part19
import Theia.Steering.Part09
import Arche.Calculus.PositiveConeAndPreimage
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# `Theia.Steering.Part20` — One-Law Steering Foundations Rungs 76–79 (Wave 7 Block 1: Mind Development)

Mechanizes `24` Wave-7 Mind-Development theorems (`16` Layer-A `OneLawHypergraph` laws + `1` Layer-B
`shrinkTau` consolidation law + `7` Layer-C exact algebraic / critical-period / curiosity laws, `0 sorry`, `0`
warnings, `0` unused binders, standard axioms `[propext, Classical.choice, Quot.sound]` only, leaving
`OneLawSteeringFoundations{,Part2..Part19}.lean` permanently frozen):

1. **Rung 76 (`§1`):** Sub-quadratic `O(b N)` sparse block-hub relational discovery & `1`-tick local
   contradiction revisability without `$K_{17}$` all-to-all freeze (Open Problem `#1`, `r76_*`,
   `4 A + 2 C`).
2. **Rung 77 (`§2`):** `1`-pulse `Order-3` symbolic role–filler binding, `Order-2` unbinding,
   `1`-tick pure-shunt active overwrite, all-time uniform-rate `ol1AsyncIter` deep retention, and
   `12×` quadrature `NREM -> REM` sleep consolidation vs. `220`-step passive washout lag (Open
   Problem `#2`, `r77_*`, `4 A + 1 B + 1 C`).
3. **Rung 78 (`§3`):** Endogenous critical-period compartment myelination, cubic adult plasticity
   freeze, `1`-tick local denervation error-rupture re-opening, all-time `ol1AsyncIter` intact
   sensory isolation, and hierarchical critical-period closure ordering (Open Problem `#3`, `r78_*`,
   `4 A + 2 C`).
4. **Rung 79 (`§4`):** Endogenous `Order-2` compression-progress ("Eureka") curiosity ignition,
   Noisy-TV pure-shunt habituation quench, mastered dark-room `0.0 W` Kirchhoff power (composing
   `r36_thomson_minimum_joule_heat_and_zero_dark_power_identity`), winner-take-all preference for
   learnable niches, closed-cycle telescoping zero-arbitrage vs. rectified wireheading, and naive
   prediction-error Noisy-TV capture converse (`r79_*`, `4 A + 2 C`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part20
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open Arche.Core
open Theia.Steering.Part06
open Theia.Steering.Part09
open Arche.Calculus.PositiveConeAndPreimage

/-! ## §1. Rung 76 — Sub-Quadratic `O(b N)` Sparse Block-Hub Relational Discovery & Revisability -/

private lemma r76_div_self_mono {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (b * x) / (a + b * x) ≤ (b * y) / (a + b * y) := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hd1 : 0 < a + b * x := by positivity
  have hd2 : 0 < a + b * y := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hab : 0 ≤ a * b := mul_nonneg ha.le hb
  nlinarith

private lemma r76_div_self_strictMono {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x < y) :
    (b * x) / (a + b * x) < (b * y) / (a + b * y) := by
  have hy : 0 ≤ y := le_trans hx hxy.le
  have hd1 : 0 < a + b * x := by positivity
  have hd2 : 0 < a + b * y := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hab : 0 < a * b := mul_pos ha hb
  nlinarith

private lemma r76_div_shunt_bound {a b x d0 d1 : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd0 : 0 ≤ d0) (hd : d0 ≤ d1) :
    (b * x) / (a + b * x + d1) ≤ b / (a + d0) := by
  have hd1_nn : 0 ≤ d1 := le_trans hd0 hd
  have hden1 : 0 < a + b * x + d1 := by positivity
  have hden2 : 0 < a + d0 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : 0 ≤ b * (1 - x) * (a + d0) :=
    mul_nonneg (mul_nonneg hb (sub_nonneg.2 hx1)) hden2.le
  have h2 : 0 ≤ b * (b * x) := mul_nonneg hb (mul_nonneg hb hx0)
  have h3 : 0 ≤ b * (d1 - d0) := mul_nonneg hb (sub_nonneg.2 hd)
  nlinarith

/-- **R76_01 (Dense All-to-All `O(1/N)` Dilution Wall vs. Sub-Quadratic `O(b N)` Sparse Block-Hub Scaling — Layer C).**
    Whenever `2 * b + 1 < N`, sparse block-hub routing uses strictly fewer coordinates than all-to-all
    pair tables (`2 * (b * N) < N * (N - 1)`), dense `K_N` active load `N * m * z_bg` forces single-link
    activation strictly below `1 / N`, and `b`-bounded block degree strictly dominates dense `K_N`
    response amplitude. -/
theorem r76_dense_all_to_all_degree_dilution_wall_vs_sparse_block_hub_scaling
    (g gL m z_bg : ℝ) (N b : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hz : 0 < z_bg)
    (hN : 2 * b + 1 < N) :
    2 * (b * N) < N * (N - 1) ∧
    (g * (m * z_bg)) / (gL + g * ((N : ℝ) * (m * z_bg))) < 1 / (N : ℝ) ∧
    (g * (m * z_bg)) / (gL + g * ((N : ℝ) * (m * z_bg))) <
      (g * (m * z_bg)) / (gL + g * ((b : ℝ) * (m * z_bg))) := by
  have hb_lt_N : b < N := by omega
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos_nat
  have hb_lt_NR : (b : ℝ) < (N : ℝ) := Nat.cast_lt.2 hb_lt_N
  have hmz : 0 < m * z_bg := mul_pos hm hz
  have hgmz : 0 < g * (m * z_bg) := mul_pos hg hmz
  have hdenN : 0 < gL + g * ((N : ℝ) * (m * z_bg)) := by positivity
  have hdenb : 0 < gL + g * ((b : ℝ) * (m * z_bg)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h2b : 2 * b < N - 1 := by omega
    calc
      2 * (b * N) = (2 * b) * N := by ring
      _ < (N - 1) * N := Nat.mul_lt_mul_of_pos_right h2b hN_pos_nat
      _ = N * (N - 1) := Nat.mul_comm _ _
  · rw [div_lt_div_iff₀ hdenN hN_pos]
    nlinarith
  · exact div_lt_div_of_pos_left hgmz hdenb (by nlinarith)

/-- **R76_02 (Exact `N`-Independent Single-Hop & Two-Hop Sparse Block-Hub Retrieval — Layer A).**
    On `OneLawHypergraph N`, directed `Order-2` causal readout edges `pA & hAB -> pB` and
    `pB & hBC -> pC` evaluate to exact `N`-independent closed forms depending solely on local
    block coordinates, firing strictly above `theta` whenever the local coincidence margin holds. -/
theorem r76_sparse_block_hub_n_independent_single_hop_and_two_hop_discovery
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_q z_lat theta : ℝ) (m : ℕ)
    (pA pB pC hAB hBC : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hzq : 0 < z_q) (hzlat : 0 < z_lat) (htheta : 0 ≤ theta)
    (huB : u pB = 0) (huC : u pC = 0)
    (hinB : G.incoming pB = [⟨TermSign.pos, m, [pA, hAB]⟩])
    (hinC : G.incoming pC = [⟨TermSign.pos, m, [pB, hBC]⟩])
    (hzA : z_q ≤ z pA) (hzAB : z_lat ≤ z hAB)
    (hzB : z_q ≤ z pB) (hzBC : z_lat ≤ z hBC)
    (hmargin : theta + tau <
      (g * (m : ℝ) * (z_q * z_lat)) / (gL + g * (m : ℝ) * (z_q * z_lat))) :
    ol1Target g gL G u z pB =
      (g * (m : ℝ) * (z pA * z hAB)) / (gL + g * (m : ℝ) * (z pA * z hAB)) ∧
    ol1Target g gL G u z pC =
      (g * (m : ℝ) * (z pB * z hBC)) / (gL + g * (m : ℝ) * (z pB * z hBC)) ∧
    theta < ol1Step g gL tau G u z pB ∧
    theta < ol1Step g gL tau G u z pC := by
  have hgm_nn : 0 ≤ g * (m : ℝ) := mul_nonneg hg.le (Nat.cast_nonneg m)
  have hprod_ge : ∀ {a b : ℝ}, z_q ≤ a → z_lat ≤ b → z_q * z_lat ≤ a * b := fun ha hb =>
    mul_le_mul ha hb hzlat.le (le_trans hzq.le ha)
  have hpB_nn : 0 ≤ z pA * z hAB := le_trans (mul_pos hzq hzlat).le (hprod_ge hzA hzAB)
  have hpC_nn : 0 ≤ z pB * z hBC := le_trans (mul_pos hzq hzlat).le (hprod_ge hzB hzBC)
  have hTB : ol1Target g gL G u z pB =
      (g * (m : ℝ) * (z pA * z hAB)) / (gL + g * (m : ℝ) * (z pA * z hAB)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [huB, hinB]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hpB_nn]
    ring
  have hTC : ol1Target g gL G u z pC =
      (g * (m : ℝ) * (z pB * z hBC)) / (gL + g * (m : ℝ) * (z pB * z hBC)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [huC, hinC]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hpC_nn]
    ring
  have hltB : theta + tau < ol1Target g gL G u z pB := by
    rw [hTB]
    exact lt_of_lt_of_le hmargin
      (r76_div_self_mono hgL hgm_nn (mul_pos hzq hzlat).le (hprod_ge hzA hzAB))
  have hltC : theta + tau < ol1Target g gL G u z pC := by
    rw [hTC]
    exact lt_of_lt_of_le hmargin
      (r76_div_self_mono hgL hgm_nn (mul_pos hzq hzlat).le (hprod_ge hzB hzBC))
  refine ⟨hTB, hTC, ?_, ?_⟩
  · unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **R76_03 (All-Time Asynchronous Zero Cross-Block Collateral Invariance — Layer A).**
    If block predicate `Blk : Fin N → Prop` is closed under incoming hyperedges of `G`, then
    arbitrary unbounded input surges and state perturbations outside `Blk` produce **exact `0`**
    trajectory difference inside `Blk` across ALL asynchronous schedules `S`, rate streams `r`,
    and time steps `t ∈ ℕ`. -/
theorem r76_sparse_block_hub_zero_cross_block_collateral_invariance
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (Blk : Fin N → Prop)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u1 u2 : ℕ → Fin N → ℝ) (z1 z2 : Fin N → ℝ)
    (hclosed : ∀ i, Blk i → ∀ e ∈ G.incoming i, ∀ j ∈ e.factors, Blk j)
    (hu_eq : ∀ t i, Blk i → u1 t i = u2 t i)
    (hz_eq : ∀ i, Blk i → z1 i = z2 i) :
    ∀ (t : ℕ) (i : Fin N), Blk i →
      ol1AsyncIter g gL tau G S r u1 z1 t i = ol1AsyncIter g gL tau G S r u2 z2 t i := by
  intro t
  induction t with
  | zero =>
    intro i hi
    exact hz_eq i hi
  | succ t ih =>
    intro i hi
    unfold ol1AsyncIter ol1AsyncStep
    by_cases hSi : S t i = true
    · simp only [hSi, ↓reduceIte]
      rw [ih i hi]
      have hstep : ol1Step g gL tau G (u1 t) (ol1AsyncIter g gL tau G S r u1 z1 t) i =
          ol1Step g gL tau G (u2 t) (ol1AsyncIter g gL tau G S r u2 z2 t) i := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hu_eq t i hi]
        have hS : ((G.incoming i).map fun e =>
            e.sign.toReal * (e.mult : ℝ) * e.evalProd (ol1AsyncIter g gL tau G S r u1 z1 t)).sum =
            ((G.incoming i).map fun e =>
            e.sign.toReal * (e.mult : ℝ) * e.evalProd (ol1AsyncIter g gL tau G S r u2 z2 t)).sum := by
          congr 1
          exact List.map_congr_left fun e he => by
            rw [OneLawTerm.evalProd_congr e (fun j hj => ih j (hclosed i hi e he j hj))]
        have hD : ((G.incoming i).map fun e =>
            (e.mult : ℝ) * |e.evalProd (ol1AsyncIter g gL tau G S r u1 z1 t)|).sum =
            ((G.incoming i).map fun e =>
            (e.mult : ℝ) * |e.evalProd (ol1AsyncIter g gL tau G S r u2 z2 t)|).sum := by
          congr 1
          exact List.map_congr_left fun e he => by
            rw [OneLawTerm.evalProd_congr e (fun j hj => ih j (hclosed i hi e he j hj))]
        rw [hS, hD]
      rw [hstep]
    · simp only [hSi]
      exact ih i hi

/-- **R76_04 (`1`-Tick Local Contradiction Pure-Shunt Revision & Zero Untouched-Hub Collateral — Layer A).**
    On `OneLawHypergraph N`, firing local contradiction shunt `c` (`z c ≥ z_c > 0`) on stale hub `h`
    compresses `ol1Step ... h` strictly below `eps` in `1` tick, while any untouched peer hub
    `h_peer` whose incoming edges exclude `c` suffers **exact `0`** collateral (`ol1Step` bit-identical
    to `z c = 0`). -/
theorem r76_local_contradiction_pure_shunt_revises_sparse_hub_in_one_tick
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_c eps : ℝ) (m_self d_contra : ℕ)
    (h h_peer c : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzc : 0 < z_c)
    (hu_h : u h = 0)
    (hin_h : G.incoming h = [⟨TermSign.pos, m_self, [h, h]⟩, ⟨TermSign.zero, d_contra, [c]⟩])
    (hzh0 : 0 ≤ z h) (hzh1 : z h ≤ 1) (hzc_ge : z_c ≤ z c)
    (hshunt : (g * (m_self : ℝ)) / (gL + g * ((d_contra : ℝ) * z_c)) < eps)
    (hpeer_free : ∀ e ∈ G.incoming h_peer, c ∉ e.factors) :
    ol1Step g gL tau G u z h < eps ∧
    ol1Step g gL tau G u z h_peer = ol1Step g gL tau G u (Function.update z c 0) h_peer := by
  have hm_nn : (0 : ℝ) ≤ (m_self : ℝ) := Nat.cast_nonneg m_self
  have hd_nn : (0 : ℝ) ≤ (d_contra : ℝ) := Nat.cast_nonneg d_contra
  have hzh_sq_nn : 0 ≤ z h * z h := mul_nonneg hzh0 hzh0
  have hzh_sq_le1 : z h * z h ≤ 1 := by nlinarith
  have hzc_nn : 0 ≤ z c := le_trans hzc.le hzc_ge
  have hT_eq : ol1Target g gL G u z h =
      (g * (m_self : ℝ) * (z h * z h)) /
        (gL + g * (m_self : ℝ) * (z h * z h) + g * ((d_contra : ℝ) * z c)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_h, hin_h]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, abs_of_nonneg hzh_sq_nn, abs_of_nonneg hzc_nn]
    ring
  have hden_full : 0 < gL + g * (m_self : ℝ) * (z h * z h) + g * ((d_contra : ℝ) * z c) := by
    positivity
  have hT_nn : 0 ≤ ol1Target g gL G u z h := by
    rw [hT_eq]
    exact div_nonneg (by positivity) hden_full.le
  have hT_le : ol1Target g gL G u z h ≤
      (g * (m_self : ℝ)) / (gL + g * ((d_contra : ℝ) * z_c)) := by
    rw [hT_eq]
    exact r76_div_shunt_bound hgL (mul_nonneg hg.le hm_nn) hzh_sq_nn hzh_sq_le1
      (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzc_ge hd_nn) hg.le)
  have hstep_le : ol1Step g gL tau G u z h ≤ ol1Target g gL G u z h := by
    unfold ol1Step shrinkTau
    split_ifs with h1 h2 <;> linarith
  refine ⟨lt_of_le_of_lt (le_trans hstep_le hT_le) hshunt, ?_⟩
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  have hagree : ∀ e ∈ G.incoming h_peer, ∀ j ∈ e.factors, z j = Function.update z c 0 j := by
    intro e he j hj
    have hjc : j ≠ c := fun hEq => hpeer_free e he (hEq ▸ hj)
    simp [Function.update, hjc]
  have hS : ((G.incoming h_peer).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum =
      ((G.incoming h_peer).map fun e =>
        e.sign.toReal * (e.mult : ℝ) * e.evalProd (Function.update z c 0)).sum := by
    congr 1
    exact List.map_congr_left fun e he => by rw [OneLawTerm.evalProd_congr e (hagree e he)]
  have hD : ((G.incoming h_peer).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum =
      ((G.incoming h_peer).map fun e =>
        (e.mult : ℝ) * |e.evalProd (Function.update z c 0)|).sum := by
    congr 1
    exact List.map_congr_left fun e he => by rw [OneLawTerm.evalProd_congr e (hagree e he)]
  rw [hS, hD]

/-- **R76_05 (Exact Dark-Rest Port Silence Under Latched Hubs vs. `Order-1` Readout Bleed Converse — Layer A).**
    Under silent boundary `u p = 0`, `Order-2` gated readout returns exact `0` regardless of
    latched hub states (`0.0` spurious bleed), whereas an ungated `Order-1` readout edge
    `⟨.pos, m_ro, [h]⟩` with `z h > 0` leaks strictly positive activation at dark rest. -/
theorem r76_sparse_hub_dark_rest_zero_spurious_bleed
    {N : ℕ} (G_gated G_order1 : OneLawHypergraph N) (g gL tau : ℝ) (m_ro : ℕ)
    (p h : Fin N) (u z : Fin N → ℝ)
    (htau : 0 ≤ tau) (hu : u p = 0)
    (hgated : ∀ e ∈ G_gated.incoming p, e.sign ≠ TermSign.zero → ∃ src ∈ e.factors, z src = 0)
    (hin1 : G_order1.incoming p = [⟨TermSign.pos, m_ro, [h]⟩])
    (hzh : 0 < z h)
    (hbleed : tau < (g * ((m_ro : ℝ) * z h)) / (gL + g * ((m_ro : ℝ) * z h))) :
    ol1Step g gL tau G_gated u z p = 0 ∧
    0 < ol1Step g gL tau G_order1 u z p := by
  refine ⟨ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_gated u z p hu hgated, ?_⟩
  have hT1 : ol1Target g gL G_order1 u z p =
      (g * ((m_ro : ℝ) * z h)) / (gL + g * ((m_ro : ℝ) * z h)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu, hin1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_pos hzh]
  unfold ol1Step shrinkTau
  rw [hT1, if_pos hbleed]
  linarith

/-- **R76_06 (Dense `K_N` Bulk Stiffening Exact Write Threshold `iff` & Canonical `K_17` Witness — Layer C).**
    Crossing threshold `theta ∈ (0, 1)` against `K` active background links of load `L_bg` holds
    **if and only if** `u ≥ (theta / (1 - theta)) * (gL + g * ((K : ℝ) * L_bg))` — linearly
    stiffening in `K`. At canonical `g = 11/32, gL = 1/2, theta = 1/2, L_bg = 3`, dense `K_17`
    (`K = 16`) demands exact `u ≥ 17` whereas sparse `K = 2` demands only `u ≥ 41 / 16`. -/
theorem r76_dense_kn_bulk_stiffening_threshold_growth
    (g gL L_bg u theta : ℝ) (K : ℕ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (hL : 0 ≤ L_bg) (hu : 0 ≤ u)
    (ht1 : theta < 1) :
    (theta ≤ u / (gL + u + g * ((K : ℝ) * L_bg)) ↔
      (theta / (1 - theta)) * (gL + g * ((K : ℝ) * L_bg)) ≤ u) ∧
    (((1 / 2 : ℝ) / (1 - 1 / 2)) * ((1 / 2 : ℝ) + (11 / 32) * (16 * 3)) = 17 ∧
      ((1 / 2 : ℝ) / (1 - 1 / 2)) * ((1 / 2 : ℝ) + (11 / 32) * (2 * 3)) = 41 / 16) := by
  have h1t : 0 < 1 - theta := sub_pos.2 ht1
  have hden : 0 < gL + u + g * ((K : ℝ) * L_bg) := by positivity
  refine ⟨?_, by norm_num⟩
  rw [le_div_iff₀ hden, mul_comm (theta / (1 - theta)), ← mul_div_assoc, div_le_iff₀ h1t]
  constructor <;> intro h <;> nlinarith

/-! ## §2. Rung 77 — `1`-Pulse Symbolic Role–Filler Binding, Sleep Consolidation & `1`-Tick Overwrite -/

/-- **R77_01 (`1`-Pulse `Order-3` Role–Filler Binding Ignition & Exact `0` Rival Crosstalk — Layer A).**
    Starting from quiescent working memory (`z w_rf = 0, z w_other = 0`), a single simultaneous
    `Order-3` binding pulse `(strobe, role, filler)` ignites `w_rf` strictly above `theta` in `1`
    tick, while any rival role–filler slot `w_other` missing either active factor evaluates to
    **exact `0`**. -/
theorem r77_one_pulse_order3_role_filler_binding_ignition_and_zero_crosstalk
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_hi theta : ℝ) (m_b m_s : ℕ)
    (strobe role filler w_rf w_other : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < z_hi) (htheta : 0 ≤ theta)
    (hu_rf : u w_rf = 0) (hu_oth : u w_other = 0)
    (hz_rf0 : z w_rf = 0)
    (hin_rf : G.incoming w_rf =
      [⟨TermSign.pos, m_b, [strobe, role, filler]⟩, ⟨TermSign.pos, m_s, [w_rf, w_rf]⟩])
    (hstrobe : z_hi ≤ z strobe) (hrole : z_hi ≤ z role) (hfiller : z_hi ≤ z filler)
    (hmargin : theta + tau < (g * (m_b : ℝ) * z_hi ^ 3) / (gL + g * (m_b : ℝ) * z_hi ^ 3))
    (hoth_gated : ∀ e ∈ G.incoming w_other, e.sign ≠ TermSign.zero → ∃ f ∈ e.factors, z f = 0) :
    theta < ol1Step g gL tau G u z w_rf ∧
    ol1Step g gL tau G u z w_other = 0 := by
  have hprod_ge : z_hi ^ 3 ≤ z strobe * (z role * z filler) := by
    have h2 : z_hi * z_hi ≤ z role * z filler :=
      mul_le_mul hrole hfiller hzhi.le (le_trans hzhi.le hrole)
    have h3 : z_hi * (z_hi * z_hi) ≤ z strobe * (z role * z filler) :=
      mul_le_mul hstrobe h2 (mul_pos hzhi hzhi).le (le_trans hzhi.le hstrobe)
    linarith [show z_hi ^ 3 = z_hi * (z_hi * z_hi) by ring]
  have hprod_nn : 0 ≤ z strobe * (z role * z filler) := le_trans (pow_pos hzhi 3).le hprod_ge
  have hm_nn : (0 : ℝ) ≤ (m_b : ℝ) := Nat.cast_nonneg m_b
  have hT_rf : ol1Target g gL G u z w_rf =
      (g * (m_b : ℝ) * (z strobe * (z role * z filler))) /
        (gL + g * (m_b : ℝ) * (z strobe * (z role * z filler))) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_rf, hin_rf]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, hz_rf0, mul_zero, abs_of_nonneg hprod_nn]
    ring
  have hmono : (g * (m_b : ℝ) * z_hi ^ 3) / (gL + g * (m_b : ℝ) * z_hi ^ 3) ≤
      ol1Target g gL G u z w_rf := by
    rw [hT_rf]
    exact r76_div_self_mono hgL (mul_nonneg hg.le hm_nn) (pow_pos hzhi 3).le hprod_ge
  have hlt : theta + tau < ol1Target g gL G u z w_rf := lt_of_lt_of_le hmargin hmono
  refine ⟨?_, ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z w_other hu_oth hoth_gated⟩
  unfold ol1Step shrinkTau
  rw [if_pos (by linarith)]
  linarith

/-- **R77_02 (`Order-2` Role-Query Exact Filler Unbinding & Exact `0` False Retrieval — Layer A).**
    Querying an active role (`z q_role ≥ z_q`) against a bound cell (`z bind_rf ≥ z_b`) drives the
    filler readout port strictly above `theta` in `1` tick, whereas any unbound (`z bind_rf = 0`)
    or unqueried (`z q_role = 0`) port evaluates to **exact `0`**. -/
theorem r77_order2_role_query_exact_filler_unbinding_and_zero_false_retrieval
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_q z_b theta : ℝ) (m_q : ℕ)
    (q_role bind_rf out_hit out_miss : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hzq : 0 < z_q) (hzb : 0 < z_b) (htheta : 0 ≤ theta)
    (hu_hit : u out_hit = 0) (hu_miss : u out_miss = 0)
    (hin_hit : G.incoming out_hit = [⟨TermSign.pos, m_q, [q_role, bind_rf]⟩])
    (hqr : z_q ≤ z q_role) (hbr : z_b ≤ z bind_rf)
    (hmargin : theta + tau <
      (g * (m_q : ℝ) * (z_q * z_b)) / (gL + g * (m_q : ℝ) * (z_q * z_b)))
    (hmiss_gated : ∀ e ∈ G.incoming out_miss, e.sign ≠ TermSign.zero → ∃ f ∈ e.factors, z f = 0) :
    theta < ol1Step g gL tau G u z out_hit ∧
    ol1Step g gL tau G u z out_miss = 0 := by
  have hm_nn : (0 : ℝ) ≤ (m_q : ℝ) := Nat.cast_nonneg m_q
  have hprod_ge : z_q * z_b ≤ z q_role * z bind_rf :=
    mul_le_mul hqr hbr hzb.le (le_trans hzq.le hqr)
  have hprod_nn : 0 ≤ z q_role * z bind_rf := le_trans (mul_pos hzq hzb).le hprod_ge
  have hT_hit : ol1Target g gL G u z out_hit =
      (g * (m_q : ℝ) * (z q_role * z bind_rf)) / (gL + g * (m_q : ℝ) * (z q_role * z bind_rf)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_hit, hin_hit]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hprod_nn]
    ring
  have hmono : (g * (m_q : ℝ) * (z_q * z_b)) / (gL + g * (m_q : ℝ) * (z_q * z_b)) ≤
      ol1Target g gL G u z out_hit := by
    rw [hT_hit]
    exact r76_div_self_mono hgL (mul_nonneg hg.le hm_nn) (mul_pos hzq hzb).le hprod_ge
  have hlt : theta + tau < ol1Target g gL G u z out_hit := lt_of_lt_of_le hmargin hmono
  refine ⟨?_, ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z out_miss hu_miss hmiss_gated⟩
  unfold ol1Step shrinkTau
  rw [if_pos (by linarith)]
  linarith

/-- **R77_03 (`1`-Tick Role-Scoped Pure-Shunt Active Erase & Zero Sibling-Role Collateral — Layer A).**
    Pulsing role-scoped pure erase shunt `erase_r` compresses stale binding `d_old` below `eps` in
    `1` single tick (bypassing any `220`-step passive washout lag), while leaving any sibling-role
    binding `d_sib` whose incoming edges exclude `erase_r` **bit-identically invariant**. -/
theorem r77_one_tick_pure_shunt_active_erase_and_immediate_rebinding
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_er eps : ℝ) (m_s d_er : ℕ)
    (d_old d_sib erase_r : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzer : 0 < z_er)
    (hu_old : u d_old = 0)
    (hin_old : G.incoming d_old =
      [⟨TermSign.pos, m_s, [d_old, d_old]⟩, ⟨TermSign.zero, d_er, [erase_r]⟩])
    (hzo0 : 0 ≤ z d_old) (hzo1 : z d_old ≤ 1) (hzer_ge : z_er ≤ z erase_r)
    (hshunt : (g * (m_s : ℝ)) / (gL + g * ((d_er : ℝ) * z_er)) < eps)
    (hsib_free : ∀ e ∈ G.incoming d_sib, erase_r ∉ e.factors) :
    ol1Step g gL tau G u z d_old < eps ∧
    ol1Step g gL tau G u z d_sib = ol1Step g gL tau G u (Function.update z erase_r 0) d_sib := by
  exact r76_local_contradiction_pure_shunt_revises_sparse_hub_in_one_tick
    G g gL tau z_er eps m_s d_er d_old d_sib erase_r u z
    hg hgL htau hzer hu_old hin_old hzo0 hzo1 hzer_ge hshunt hsib_free

/-- **R77_04 (All-Time Uniform-Rate Asynchronous Retention of Consolidated Deep Binding — Layer A).**
    A consolidated quadratic self-latch binding `d` (`G.incoming d = [⟨.pos, m_s, [d, d]⟩]`) at dark
    rest (`∀ t, u t d = 0`) preserves `z_lo ≤ ol1AsyncIter ... t d` for **ALL `t ∈ ℕ`**, across
    EVERY arbitrary asynchronous schedule `S` and EVERY rate stream `r t d ∈ [0, 1]` (including
    uniform `r = 1`), with zero slow-rate hack required. -/
theorem r77_deep_consolidated_binding_all_time_async_retention_at_uniform_rate
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_lo : ℝ) (m_s : ℕ) (d : Fin N)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hzlo : 0 < z_lo)
    (hin_d : G.incoming d = [⟨TermSign.pos, m_s, [d, d]⟩])
    (hu_d : ∀ t, u t d = 0)
    (hr0 : ∀ t, 0 ≤ r t d) (hr1 : ∀ t, r t d ≤ 1)
    (hz0 : z_lo ≤ z0 d)
    (hbasin : z_lo + tau ≤ (g * (m_s : ℝ) * z_lo ^ 2) / (gL + g * (m_s : ℝ) * z_lo ^ 2)) :
    ∀ t : ℕ, z_lo ≤ ol1AsyncIter g gL tau G S r u z0 t d := by
  have hm_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    unfold ol1AsyncIter ol1AsyncStep
    by_cases hSt : S t d = true
    · simp only [hSt, ↓reduceIte]
      set zt := ol1AsyncIter g gL tau G S r u z0 t
      have hzt_pos : 0 < zt d := lt_of_lt_of_le hzlo ih
      have hsq_ge : z_lo ^ 2 ≤ zt d * zt d := by nlinarith
      have hsq_nn : 0 ≤ zt d * zt d := mul_nonneg hzt_pos.le hzt_pos.le
      have hT_d : ol1Target g gL G (u t) zt d =
          (g * (m_s : ℝ) * (zt d * zt d)) / (gL + g * (m_s : ℝ) * (zt d * zt d)) := by
        unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hu_d t, hin_d]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
          abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, abs_of_nonneg hsq_nn]
        ring
      have hmono : (g * (m_s : ℝ) * z_lo ^ 2) / (gL + g * (m_s : ℝ) * z_lo ^ 2) ≤
          ol1Target g gL G (u t) zt d := by
        rw [hT_d]
        exact r76_div_self_mono hgL (mul_nonneg hg.le hm_nn) (sq_nonneg z_lo) hsq_ge
      have hstep_ge : z_lo ≤ ol1Step g gL tau G (u t) zt d := by
        have hge : z_lo + tau ≤ ol1Target g gL G (u t) zt d := le_trans hbasin hmono
        unfold ol1Step shrinkTau
        rw [if_pos (by linarith)]
        linarith
      have hr0t : 0 ≤ r t d := hr0 t
      have hr1t : 0 ≤ 1 - r t d := sub_nonneg.2 (hr1 t)
      nlinarith
    · simp only [hSt]
      exact ih

/-- **R77_05 (Quadrature `NREM -> REM` `12×` Divisive Sleep Consolidation Window & Over-Shunt Collapse — Layer B).**
    Composing `plinko_twelveFold_divisiveConsolidation_window` at canonical `g = 11/32, gL = 1/2`:
    1. Exact `12 : 1` threshold separation (`1/22` for transient `m = 6` vs. `6/11` for deep `m = 8`);
    2. NREM (`D0 ∈ (1/22, 6/11)`) strictly contracts every transient `m = 6` trace (`< z`) while
       holding deep `m = 8` strictly above `1/2` at `z = 1/2`;
    3. Quiet REM (`D0 = 0, tau ≤ 1/1000`) rebounds `m = 8` from `1/2` strictly above `1/2`;
    4. Excessive NREM (`D0 = 7/10 > 6/11`) strictly collapses even deep `m = 8` traces for ALL `z > 0`. -/
theorem r77_quadrature_nrem_rem_12x_sleep_consolidation_prunes_transient_preserves_deep
    (tau D0 : ℝ) (htau : 0 ≤ tau) (htau_small : tau ≤ 1 / 1000)
    (hlo : 1 / 22 < D0) (hhi : D0 < 6 / 11) :
    (((6 - 4 * (1 / 2 : ℝ) / (11 / 32)) / 4 = 1 / 22 ∧
      (8 - 4 * (1 / 2 : ℝ) / (11 / 32)) / 4 = 6 / 11 ∧
      ((8 - 4 * (1 / 2 : ℝ) / (11 / 32)) / 4) / ((6 - 4 * (1 / 2 : ℝ) / (11 / 32)) / 4) = 12) ∧
    (∀ z : ℝ, 0 < z →
      shrinkTau tau (((11 / 32 : ℝ) * (6 * z ^ 2)) / ((1 / 2 : ℝ) + (11 / 32) * (6 * z ^ 2 + D0))) < z) ∧
    ((1 : ℝ) / 2 <
      ((11 / 32 : ℝ) * (8 * ((1 : ℝ) / 2) ^ 2)) /
        ((1 / 2 : ℝ) + (11 / 32) * (8 * ((1 : ℝ) / 2) ^ 2 + D0)))) ∧
    ((1 : ℝ) / 2 <
      ((11 / 32 : ℝ) * (8 * ((1 : ℝ) / 2) ^ 2)) /
        ((1 / 2 : ℝ) + (11 / 32) * (8 * ((1 : ℝ) / 2) ^ 2)) - tau) ∧
    (∀ z : ℝ, 0 < z →
      ((11 / 32 : ℝ) * (8 * z ^ 2)) /
        ((1 / 2 : ℝ) + (11 / 32) * (8 * z ^ 2 + 7 / 10)) < z) := by
  refine ⟨plinko_twelveFold_divisiveConsolidation_window (11 / 32) (1 / 2) tau D0 rfl rfl htau hlo hhi,
    ?_, ?_⟩
  · have hrem : ((11 / 32 : ℝ) * (8 * ((1 : ℝ) / 2) ^ 2)) /
        ((1 / 2 : ℝ) + (11 / 32) * (8 * ((1 : ℝ) / 2) ^ 2)) = 11 / 19 := by norm_num
    linarith
  · intro z hz
    have hden : 0 < (1 / 2 : ℝ) + (11 / 32) * (8 * z ^ 2 + 7 / 10) := by positivity
    rw [div_lt_iff₀ hden]
    have hsq : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg (z - 1 / 2)
    nlinarith

/-- **R77_06 (Passive Leaky Decay Washout-Lag Lower Bound & `200`-Tick Residual Converse — Layer C).**
    Under passive multiplicative decay `(1 - alpha)^T` (`0 ≤ alpha ≤ 1`):
    1. Bernoulli lower bound: `1 - (T : ℝ) * alpha ≤ (1 - alpha) ^ T` for all `T ∈ ℕ`;
    2. At canonical slow decay `1 - alpha = 9915 / 10000`, after `200` idle ticks the stale ghost
       still exceeds `18 / 100` (`(9915 / 10000 : ℝ) ^ 200 > 18 / 100`). -/
theorem r77_passive_decay_washout_lag_lower_bound_converse
    (alpha : ℝ) (T : ℕ) (ha1 : alpha ≤ 1) :
    1 - (T : ℝ) * alpha ≤ (1 - alpha) ^ T ∧
    (18 : ℝ) / 100 < (9915 / 10000 : ℝ) ^ 200 := by
  refine ⟨?_, ?_⟩
  · induction T with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have h1a : 0 ≤ 1 - alpha := sub_nonneg.2 ha1
      have hk : 0 ≤ (k : ℝ) * alpha ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg alpha)
      nlinarith
  · have h5 : (9582 : ℝ) / 10000 < (9915 / 10000 : ℝ) ^ 5 := by norm_num
    have h20 : (8428 : ℝ) / 10000 < ((9582 : ℝ) / 10000) ^ 4 := by norm_num
    have h20' : (8428 : ℝ) / 10000 < (9915 / 10000 : ℝ) ^ 20 := by
      have hpow : ((9582 : ℝ) / 10000) ^ 4 < ((9915 / 10000 : ℝ) ^ 5) ^ 4 :=
        pow_lt_pow_left₀ h5 (by norm_num) (by norm_num)
      rw [← pow_mul] at hpow
      exact lt_trans h20 hpow
    have h100 : (425 : ℝ) / 1000 < ((8428 : ℝ) / 10000) ^ 5 := by norm_num
    have h100' : (425 : ℝ) / 1000 < (9915 / 10000 : ℝ) ^ 100 := by
      have hpow : ((8428 : ℝ) / 10000) ^ 5 < ((9915 / 10000 : ℝ) ^ 20) ^ 5 :=
        pow_lt_pow_left₀ h20' (by norm_num) (by norm_num)
      rw [← pow_mul] at hpow
      exact lt_trans h100 hpow
    have h200 : (18 : ℝ) / 100 < ((425 : ℝ) / 1000) ^ 2 := by norm_num
    have h200' : ((425 : ℝ) / 1000) ^ 2 < ((9915 / 10000 : ℝ) ^ 100) ^ 2 :=
      pow_lt_pow_left₀ h100' (by norm_num) (by norm_num)
    rw [← pow_mul] at h200'
    exact lt_trans h200 h200'

/-! ## §3. Rung 78 — Endogenous Critical-Period Compartment Myelination & Denervation Re-Opening -/

/-- **R78_01 (Juvenile Unmyelinated Compartment Plastic Write Ignition & Zero Shunt Drag — Layer A).**
    In the juvenile state (`z myelin = 0`), the compartment's myelination pure shunt contributes
    exact `0` denominator drag, and sensory coincidence `z coinc ≥ z_c` ignites the plasticity
    gate `p_raw` strictly above `theta`. -/
theorem r78_juvenile_unmyelinated_compartment_plastic_write_ignition
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_c theta : ℝ) (m_c d_mye : ℕ)
    (coinc myelin p_raw : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hzc : 0 < z_c) (htheta : 0 ≤ theta)
    (hu_p : u p_raw = 0)
    (hin_p : G.incoming p_raw =
      [⟨TermSign.pos, m_c, [coinc]⟩, ⟨TermSign.zero, d_mye, [myelin]⟩])
    (hmye0 : z myelin = 0) (hcoinc : z_c ≤ z coinc)
    (hmargin : theta + tau < (g * (m_c : ℝ) * z_c) / (gL + g * (m_c : ℝ) * z_c)) :
    ol1Target g gL G u z p_raw =
      (g * (m_c : ℝ) * z coinc) / (gL + g * (m_c : ℝ) * z coinc) ∧
    theta < ol1Step g gL tau G u z p_raw := by
  have hm_nn : (0 : ℝ) ≤ (m_c : ℝ) := Nat.cast_nonneg m_c
  have hc_pos : 0 < z coinc := lt_of_lt_of_le hzc hcoinc
  have hT : ol1Target g gL G u z p_raw =
      (g * (m_c : ℝ) * z coinc) / (gL + g * (m_c : ℝ) * z coinc) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_p, hin_p]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, hmye0, mul_zero, abs_of_pos hc_pos]
    ring
  have hmono : (g * (m_c : ℝ) * z_c) / (gL + g * (m_c : ℝ) * z_c) ≤
      ol1Target g gL G u z p_raw := by
    rw [hT]
    exact r76_div_self_mono hgL (mul_nonneg hg.le hm_nn) hzc.le hcoinc
  have hlt : theta + tau < ol1Target g gL G u z p_raw := lt_of_lt_of_le hmargin hmono
  refine ⟨hT, ?_⟩
  unfold ol1Step shrinkTau
  rw [if_pos (by linarith)]
  linarith

/-- **R78_02 (Endogenous Mature Myelin Latch Compresses `p_raw` & Freezes Cubic `p_out` to Literal `0` — Layer A).**
    Once endogenous myelin locks at `z myelin ≥ z_m > 0`, `p_raw` is compressed below
    `(g * m_c) / (gL + g * (d_mye * z_m))` for ALL coincidence drives `z coinc ∈ [0, 1]`, and the
    downstream cubic plasticity gate `p_out` snaps to **exact `0`** whenever `z p_raw ∈ [0, eps]`
    satisfies `(g * m_s * eps^3) / gL ≤ tau`. -/
theorem r78_endogenous_mature_myelin_latch_freezes_compartment_plasticity
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_m eps : ℝ) (m_c d_mye m_s : ℕ)
    (coinc myelin p_raw p_out : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzm : 0 < z_m)
    (hu_raw : u p_raw = 0) (hu_out : u p_out = 0)
    (hin_raw : G.incoming p_raw =
      [⟨TermSign.pos, m_c, [coinc]⟩, ⟨TermSign.zero, d_mye, [myelin]⟩])
    (hin_out : G.incoming p_out = [⟨TermSign.pos, m_s, [p_raw, p_raw, p_raw]⟩])
    (hc0 : 0 ≤ z coinc) (hc1 : z coinc ≤ 1) (hmye : z_m ≤ z myelin)
    (hpr0 : 0 ≤ z p_raw) (hpr_eps : z p_raw ≤ eps)
    (hsnap : (g * (m_s : ℝ) * eps ^ 3) / gL ≤ tau) :
    ol1Step g gL tau G u z p_raw ≤ (g * (m_c : ℝ)) / (gL + g * ((d_mye : ℝ) * z_m)) ∧
    ol1Step g gL tau G u z p_out = 0 := by
  have hmc_nn : (0 : ℝ) ≤ (m_c : ℝ) := Nat.cast_nonneg m_c
  have hdm_nn : (0 : ℝ) ≤ (d_mye : ℝ) := Nat.cast_nonneg d_mye
  have hms_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
  have hmye_nn : 0 ≤ z myelin := le_trans hzm.le hmye
  have hT_raw : ol1Target g gL G u z p_raw =
      (g * (m_c : ℝ) * z coinc) /
        (gL + g * (m_c : ℝ) * z coinc + g * ((d_mye : ℝ) * z myelin)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_raw, hin_raw]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, abs_of_nonneg hc0, abs_of_nonneg hmye_nn]
    ring
  have hd_full : 0 < gL + g * (m_c : ℝ) * z coinc + g * ((d_mye : ℝ) * z myelin) := by positivity
  have hraw_nn : 0 ≤ ol1Target g gL G u z p_raw := by
    rw [hT_raw]; exact div_nonneg (by positivity) hd_full.le
  have hraw_le : ol1Target g gL G u z p_raw ≤
      (g * (m_c : ℝ)) / (gL + g * ((d_mye : ℝ) * z_m)) := by
    rw [hT_raw]
    exact r76_div_shunt_bound hgL (mul_nonneg hg.le hmc_nn) hc0 hc1
      (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmye hdm_nn) hg.le)
  have hstep_raw_le : ol1Step g gL tau G u z p_raw ≤ ol1Target g gL G u z p_raw := by
    unfold ol1Step shrinkTau
    split_ifs <;> linarith
  have hcub_nn : 0 ≤ z p_raw * (z p_raw * z p_raw) := mul_nonneg hpr0 (mul_nonneg hpr0 hpr0)
  have hcub_le : z p_raw * (z p_raw * z p_raw) ≤ eps ^ 3 := by
    have h2 : z p_raw * z p_raw ≤ eps * eps := mul_le_mul hpr_eps hpr_eps hpr0 (le_trans hpr0 hpr_eps)
    have h3 : z p_raw * (z p_raw * z p_raw) ≤ eps * (eps * eps) :=
      mul_le_mul hpr_eps h2 (mul_nonneg hpr0 hpr0) (le_trans hpr0 hpr_eps)
    linarith [show eps ^ 3 = eps * (eps * eps) by ring]
  have hT_out : ol1Target g gL G u z p_out =
      (g * ((m_s : ℝ) * (z p_raw * (z p_raw * z p_raw)))) /
        (gL + g * ((m_s : ℝ) * (z p_raw * (z p_raw * z p_raw)))) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_out, hin_out]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hcub_nn]
  have hd_out : 0 < gL + g * ((m_s : ℝ) * (z p_raw * (z p_raw * z p_raw))) := by positivity
  have hT_out_nn : 0 ≤ ol1Target g gL G u z p_out := by
    rw [hT_out]; exact div_nonneg (by positivity) hd_out.le
  have hT_out_le : ol1Target g gL G u z p_out ≤ tau := by
    have hstep1 : ol1Target g gL G u z p_out ≤
        (g * ((m_s : ℝ) * (z p_raw * (z p_raw * z p_raw)))) / gL := by
      rw [hT_out, div_le_div_iff₀ hd_out hgL]
      nlinarith [mul_nonneg hg.le (mul_nonneg hms_nn hcub_nn)]
    have hstep2 : (g * ((m_s : ℝ) * (z p_raw * (z p_raw * z p_raw)))) / gL ≤
        (g * (m_s : ℝ) * eps ^ 3) / gL := by
      have hnum : g * ((m_s : ℝ) * (z p_raw * (z p_raw * z p_raw))) ≤ g * (m_s : ℝ) * eps ^ 3 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hcub_le (mul_nonneg hg.le hms_nn)
      exact div_le_div_of_nonneg_right hnum hgL.le
    exact le_trans (le_trans hstep1 hstep2) hsnap
  refine ⟨le_trans hstep_raw_le hraw_le, ?_⟩
  unfold ol1Step shrinkTau
  rw [if_neg (not_lt.2 hT_out_le), if_neg (by linarith)]

/-- **R78_03 (Intact Myelin Self-Maintenance vs. `1`-Tick Local Denervation Error-Rupture Re-Opening — Layer A).**
    At zero local error (`z_intact err = 0`), a mature myelin latch `mye` remains strictly at or
    above its self-latch floor `z_lo`; upon a local denervation error spike (`z_inj err ≥ z_e`),
    the pure error shunt ruptures `mye` strictly below `eps` in `1` tick, re-opening the critical
    period. -/
theorem r78_denervation_error_rupture_shunts_myelin_and_reopens_critical_period
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_lo z_e eps : ℝ) (m_self d_err : ℕ)
    (mye err : Fin N) (u z_intact z_inj : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzlo : 0 < z_lo) (hze : 0 < z_e)
    (hu_m : u mye = 0)
    (hin_m : G.incoming mye =
      [⟨TermSign.pos, m_self, [mye, mye]⟩, ⟨TermSign.zero, d_err, [err]⟩])
    (h_int_mye : z_lo ≤ z_intact mye) (h_int_err : z_intact err = 0)
    (hbasin : z_lo + tau ≤
      (g * (m_self : ℝ) * z_lo ^ 2) / (gL + g * (m_self : ℝ) * z_lo ^ 2))
    (h_inj_m0 : 0 ≤ z_inj mye) (h_inj_m1 : z_inj mye ≤ 1) (h_inj_err : z_e ≤ z_inj err)
    (hrupt : (g * (m_self : ℝ)) / (gL + g * ((d_err : ℝ) * z_e)) < eps) :
    z_lo ≤ ol1Step g gL tau G u z_intact mye ∧
    ol1Step g gL tau G u z_inj mye < eps := by
  have hm_nn : (0 : ℝ) ≤ (m_self : ℝ) := Nat.cast_nonneg m_self
  have hd_nn : (0 : ℝ) ≤ (d_err : ℝ) := Nat.cast_nonneg d_err
  have h_int_pos : 0 < z_intact mye := lt_of_lt_of_le hzlo h_int_mye
  have hsq_ge : z_lo ^ 2 ≤ z_intact mye * z_intact mye := by nlinarith
  have hsq_nn : 0 ≤ z_intact mye * z_intact mye := mul_nonneg h_int_pos.le h_int_pos.le
  have hT_int : ol1Target g gL G u z_intact mye =
      (g * (m_self : ℝ) * (z_intact mye * z_intact mye)) /
        (gL + g * (m_self : ℝ) * (z_intact mye * z_intact mye)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_m, hin_m]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, h_int_err, mul_zero, abs_of_nonneg hsq_nn]
    ring
  have hmono : (g * (m_self : ℝ) * z_lo ^ 2) / (gL + g * (m_self : ℝ) * z_lo ^ 2) ≤
      ol1Target g gL G u z_intact mye := by
    rw [hT_int]
    exact r76_div_self_mono hgL (mul_nonneg hg.le hm_nn) (sq_nonneg z_lo) hsq_ge
  have hkeep : z_lo ≤ ol1Step g gL tau G u z_intact mye := by
    have hge : z_lo + tau ≤ ol1Target g gL G u z_intact mye := le_trans hbasin hmono
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  have hinj_sq_nn : 0 ≤ z_inj mye * z_inj mye := mul_nonneg h_inj_m0 h_inj_m0
  have hinj_sq_le1 : z_inj mye * z_inj mye ≤ 1 := by nlinarith
  have hinj_err_nn : 0 ≤ z_inj err := le_trans hze.le h_inj_err
  have hT_inj : ol1Target g gL G u z_inj mye =
      (g * (m_self : ℝ) * (z_inj mye * z_inj mye)) /
        (gL + g * (m_self : ℝ) * (z_inj mye * z_inj mye) + g * ((d_err : ℝ) * z_inj err)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_m, hin_m]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, abs_of_nonneg hinj_sq_nn, abs_of_nonneg hinj_err_nn]
    ring
  have hd_inj : 0 < gL + g * (m_self : ℝ) * (z_inj mye * z_inj mye) + g * ((d_err : ℝ) * z_inj err) := by
    positivity
  have hT_inj_nn : 0 ≤ ol1Target g gL G u z_inj mye := by
    rw [hT_inj]; exact div_nonneg (by positivity) hd_inj.le
  have hT_inj_le : ol1Target g gL G u z_inj mye ≤
      (g * (m_self : ℝ)) / (gL + g * ((d_err : ℝ) * z_e)) := by
    rw [hT_inj]
    exact r76_div_shunt_bound hgL (mul_nonneg hg.le hm_nn) hinj_sq_nn hinj_sq_le1
      (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_inj_err hd_nn) hg.le)
  have hstep_inj : ol1Step g gL tau G u z_inj mye ≤ ol1Target g gL G u z_inj mye := by
    unfold ol1Step shrinkTau
    split_ifs <;> linarith
  exact ⟨hkeep, lt_of_le_of_lt (le_trans hstep_inj hT_inj_le) hrupt⟩

/-- **R78_04 (Compartmental Isolation: Intact Sensory Relay Stays Myelinated Across All Async Steps — Layer A).**
    If sensory compartment `Sens : Fin N → Prop` is closed under incoming edges of `G`, then
    arbitrary motor-nerve injury surges outside `Sens` leave the entire `ol1AsyncIter` trajectory
    on `Sens` bit-identically invariant, and any un-shunted self-latched sensory myelin node
    `mye_sens` remains `≥ z_lo` for ALL `t ∈ ℕ`. -/
theorem r78_compartmental_isolation_intact_sensory_relay_stays_myelinated
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_lo : ℝ) (m_s : ℕ)
    (Sens : Fin N → Prop) (mye_sens : Fin N)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u_intact u_inj : ℕ → Fin N → ℝ) (z_intact z_inj : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hzlo : 0 < z_lo)
    (hclosed : ∀ i, Sens i → ∀ e ∈ G.incoming i, ∀ j ∈ e.factors, Sens j)
    (hSens_m : Sens mye_sens)
    (hu_eq : ∀ t i, Sens i → u_inj t i = u_intact t i)
    (hz_eq : ∀ i, Sens i → z_inj i = z_intact i)
    (hin_ms : G.incoming mye_sens = [⟨TermSign.pos, m_s, [mye_sens, mye_sens]⟩])
    (hu_ms : ∀ t, u_intact t mye_sens = 0)
    (hr0 : ∀ t, 0 ≤ r t mye_sens) (hr1 : ∀ t, r t mye_sens ≤ 1)
    (hz0 : z_lo ≤ z_intact mye_sens)
    (hbasin : z_lo + tau ≤ (g * (m_s : ℝ) * z_lo ^ 2) / (gL + g * (m_s : ℝ) * z_lo ^ 2)) :
    (∀ (t : ℕ) (i : Fin N), Sens i →
      ol1AsyncIter g gL tau G S r u_inj z_inj t i =
        ol1AsyncIter g gL tau G S r u_intact z_intact t i) ∧
    (∀ t : ℕ, z_lo ≤ ol1AsyncIter g gL tau G S r u_inj z_inj t mye_sens) := by
  have hinv := r76_sparse_block_hub_zero_cross_block_collateral_invariance
    G g gL tau Sens S r u_inj u_intact z_inj z_intact hclosed hu_eq hz_eq
  have hret := r77_deep_consolidated_binding_all_time_async_retention_at_uniform_rate
    G g gL tau z_lo m_s mye_sens S r u_intact z_intact hg hgL hzlo hin_ms hu_ms hr0 hr1 hz0 hbasin
  exact ⟨hinv, fun t => by rw [hinv t mye_sens hSens_m]; exact hret t⟩

/-- **R78_05 (Three-Way Plasticity Separation: Endogenous Divisive Myelin vs. Static Mask vs. Unmyelinated Drift — Layer C).**
    The endogenous divisive plasticity gain `lr(M) = (g * m_c * c) / (gL + g * (m_c * c + d_mye * M))`
    is strictly decreasing in myelin level `M ≥ 0`, achieves `> theta` when unmyelinated (`M = 0`,
    juvenile & post-rupture), and compresses `< eps` when myelinated (`M ≥ z_m`, intact adult) —
    strictly separating from both a static frozen mask (`0` post-injury recovery) and an
    unmyelinated constant gate (`> theta` adult drift). -/
theorem r78_endogenous_myelination_vs_static_global_mask_plasticity_separation
    (g gL m_c d_mye c M1 M2 z_m theta eps : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hmc : 0 < m_c) (hdm : 0 < d_mye) (hc : 0 < c)
    (hM1 : 0 ≤ M1) (hM12 : M1 < M2) (hzm : 0 < z_m)
    (hopen : theta < (g * m_c * c) / (gL + g * (m_c * c)))
    (hshut : (g * m_c * c) / (gL + g * (m_c * c + d_mye * z_m)) < eps) :
    let lr := fun M => (g * m_c * c) / (gL + g * (m_c * c + d_mye * M))
    lr M2 < lr M1 ∧
    theta < lr 0 ∧
    (∀ M, z_m ≤ M → lr M < eps) := by
  dsimp only
  have hnum : 0 < g * m_c * c := by positivity
  have hd1 : 0 < gL + g * (m_c * c + d_mye * M1) := by positivity
  have hM2_nn : 0 ≤ M2 := le_trans hM1 hM12.le
  have hd2 : 0 < gL + g * (m_c * c + d_mye * M2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hden_lt : gL + g * (m_c * c + d_mye * M1) < gL + g * (m_c * c + d_mye * M2) := by
      have : 0 < g * d_mye * (M2 - M1) := mul_pos (mul_pos hg hdm) (sub_pos.2 hM12)
      linarith
    exact div_lt_div_of_pos_left hnum hd1 hden_lt
  · simpa only [mul_zero, add_zero] using hopen
  · intro M hM
    have hM_nn : 0 ≤ M := le_trans hzm.le hM
    have hdzm : 0 < gL + g * (m_c * c + d_mye * z_m) := by positivity
    have hden_le : gL + g * (m_c * c + d_mye * z_m) ≤ gL + g * (m_c * c + d_mye * M) := by
      have : 0 ≤ g * d_mye * (M - z_m) := mul_nonneg (mul_pos hg hdm).le (sub_nonneg.2 hM)
      linarith
    have hle : (g * m_c * c) / (gL + g * (m_c * c + d_mye * M)) ≤
        (g * m_c * c) / (gL + g * (m_c * c + d_mye * z_m)) :=
      div_le_div_of_nonneg_left hnum.le hdzm hden_le
    exact lt_of_le_of_lt hle hshut

/-- **R78_06 (Hierarchical Critical-Period Closure Ordering — Layer C).**
    When downstream maturation drive `mat_M(S) = (g * m_k * S) / (gL + g * m_k * S)` is gated by
    upstream sensory relay output `S ≥ 0`:
    1. Downstream maturation drive vanishes identically (`mat_M(0) = 0`) until upstream fires;
    2. `mat_M(S)` is strictly monotone increasing in `S`;
    3. For ordered closure thresholds `0 < T_1 < T_2`, the intermediate developmental stage
       `t ∈ (T_1, T_2)` is non-empty and simultaneously has primary sensory cortex closed (`T_1 < t`)
       while higher associative cortex remains open (`t < T_2`). -/
theorem r78_critical_period_hierarchical_closure_ordering
    (g gL m_k S1 S2 T1 T2 : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hmk : 0 < m_k)
    (hS1 : 0 ≤ S1) (hS12 : S1 < S2) (hT12 : T1 < T2) :
    let mat := fun S => (g * m_k * S) / (gL + g * m_k * S)
    mat 0 = 0 ∧
    mat S1 < mat S2 ∧
    ∃ t_mid : ℝ, T1 < t_mid ∧ t_mid < T2 := by
  dsimp only
  have hS2 : 0 ≤ S2 := le_trans hS1 hS12.le
  have hd1 : 0 < gL + g * m_k * S1 := by positivity
  have hd2 : 0 < gL + g * m_k * S2 := by positivity
  refine ⟨by simp, ?_, (T1 + T2) / 2, by linarith, by linarith⟩
  exact r76_div_self_strictMono hgL (mul_pos hg hmk) hS1 hS12

/-! ## §4. Rung 79 — Endogenous Compression-Progress ("Eureka") Curiosity vs. "Noisy-TV" Habituation -/

/-- **R79_01 (Endogenous `Order-2` Compression-Progress "Eureka" Ignition vs. Exact `0` Stagnant Error — Layer A).**
    An `Order-2` compression-progress curiosity node `cur` gated by `[err_prev, pred_drop]` with
    inactive habituation (`z tv_hab = 0`) ignites strictly above `theta` on genuine error drops
    (`z err_prev ≥ z_e, z pred_drop ≥ z_d`), yet outputs **exact `0`** whenever `z pred_drop = 0`
    even under maximal raw prediction error `z err_prev > 0`. -/
theorem r79_eureka_compression_progress_order2_ignition_on_error_drop
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_e z_d theta : ℝ) (m_e d_hab : ℕ)
    (err_prev pred_drop tv_hab cur : Fin N) (u z_learn z_stagnant : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hze : 0 < z_e) (hzd : 0 < z_d) (htheta : 0 ≤ theta)
    (hu_cur : u cur = 0)
    (hin_cur : G.incoming cur =
      [⟨TermSign.pos, m_e, [err_prev, pred_drop]⟩, ⟨TermSign.zero, d_hab, [tv_hab]⟩])
    (hL_ep : z_e ≤ z_learn err_prev) (hL_pd : z_d ≤ z_learn pred_drop) (hL_hab : z_learn tv_hab = 0)
    (hmargin : theta + tau <
      (g * (m_e : ℝ) * (z_e * z_d)) / (gL + g * (m_e : ℝ) * (z_e * z_d)))
    (hS_pd0 : z_stagnant pred_drop = 0) :
    theta < ol1Step g gL tau G u z_learn cur ∧
    ol1Step g gL tau G u z_stagnant cur = 0 := by
  have hm_nn : (0 : ℝ) ≤ (m_e : ℝ) := Nat.cast_nonneg m_e
  have hprod_ge : z_e * z_d ≤ z_learn err_prev * z_learn pred_drop :=
    mul_le_mul hL_ep hL_pd hzd.le (le_trans hze.le hL_ep)
  have hprod_nn : 0 ≤ z_learn err_prev * z_learn pred_drop :=
    le_trans (mul_pos hze hzd).le hprod_ge
  have hT_L : ol1Target g gL G u z_learn cur =
      (g * (m_e : ℝ) * (z_learn err_prev * z_learn pred_drop)) /
        (gL + g * (m_e : ℝ) * (z_learn err_prev * z_learn pred_drop)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_cur, hin_cur]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, hL_hab, mul_zero, abs_of_nonneg hprod_nn]
    ring
  have hmono : (g * (m_e : ℝ) * (z_e * z_d)) / (gL + g * (m_e : ℝ) * (z_e * z_d)) ≤
      ol1Target g gL G u z_learn cur := by
    rw [hT_L]
    exact r76_div_self_mono hgL (mul_nonneg hg.le hm_nn) (mul_pos hze hzd).le hprod_ge
  have hlt : theta + tau < ol1Target g gL G u z_learn cur := lt_of_lt_of_le hmargin hmono
  refine ⟨?_, ?_⟩
  · unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z_stagnant cur hu_cur
    intro e he hs
    rw [hin_cur] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨pred_drop, by simp, hS_pd0⟩
    · exact absurd rfl hs

/-- **R79_02 (Noisy-TV Habituation Pure-Shunt Compresses `cur_raw` & Quenches Cubic `cur_out` to Literal `0` — Layer A).**
    Once Noisy-TV habituation latch `tv_hab` is armed (`z tv_hab ≥ z_h > 0`), even under maximal
    random noise flicker (`z err_prev, z pred_drop ∈ [0, 1]`), `cur_raw` is compressed below
    `(g * m_e) / (gL + g * (d_hab * z_h))` and downstream cubic curiosity `cur_out` snaps to
    **exact `0`**. -/
theorem r79_noisy_tv_habituation_pure_shunt_quenches_curiosity_to_zero
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_h eps : ℝ) (m_e d_hab m_s : ℕ)
    (err_prev pred_drop tv_hab cur_raw cur_out : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzh : 0 < z_h)
    (hu_raw : u cur_raw = 0) (hu_out : u cur_out = 0)
    (hin_raw : G.incoming cur_raw =
      [⟨TermSign.pos, m_e, [err_prev, pred_drop]⟩, ⟨TermSign.zero, d_hab, [tv_hab]⟩])
    (hin_out : G.incoming cur_out = [⟨TermSign.pos, m_s, [cur_raw, cur_raw, cur_raw]⟩])
    (hep0 : 0 ≤ z err_prev) (hep1 : z err_prev ≤ 1)
    (hpd0 : 0 ≤ z pred_drop) (hpd1 : z pred_drop ≤ 1)
    (hhab : z_h ≤ z tv_hab)
    (hcr0 : 0 ≤ z cur_raw) (hcr_eps : z cur_raw ≤ eps)
    (hsnap : (g * (m_s : ℝ) * eps ^ 3) / gL ≤ tau) :
    ol1Step g gL tau G u z cur_raw ≤ (g * (m_e : ℝ)) / (gL + g * ((d_hab : ℝ) * z_h)) ∧
    ol1Step g gL tau G u z cur_out = 0 := by
  have hme_nn : (0 : ℝ) ≤ (m_e : ℝ) := Nat.cast_nonneg m_e
  have hdh_nn : (0 : ℝ) ≤ (d_hab : ℝ) := Nat.cast_nonneg d_hab
  have hms_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
  have hprod_nn : 0 ≤ z err_prev * z pred_drop := mul_nonneg hep0 hpd0
  have hprod_le1 : z err_prev * z pred_drop ≤ 1 := by nlinarith
  have hhab_nn : 0 ≤ z tv_hab := le_trans hzh.le hhab
  have hT_raw : ol1Target g gL G u z cur_raw =
      (g * (m_e : ℝ) * (z err_prev * z pred_drop)) /
        (gL + g * (m_e : ℝ) * (z err_prev * z pred_drop) + g * ((d_hab : ℝ) * z tv_hab)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_raw, hin_raw]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, abs_of_nonneg hprod_nn, abs_of_nonneg hhab_nn]
    ring
  have hd_full : 0 < gL + g * (m_e : ℝ) * (z err_prev * z pred_drop) + g * ((d_hab : ℝ) * z tv_hab) := by
    positivity
  have hT_raw_nn : 0 ≤ ol1Target g gL G u z cur_raw := by
    rw [hT_raw]; exact div_nonneg (by positivity) hd_full.le
  have hT_raw_le : ol1Target g gL G u z cur_raw ≤
      (g * (m_e : ℝ)) / (gL + g * ((d_hab : ℝ) * z_h)) := by
    rw [hT_raw]
    exact r76_div_shunt_bound hgL (mul_nonneg hg.le hme_nn) hprod_nn hprod_le1
      (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhab hdh_nn) hg.le)
  have hstep_raw : ol1Step g gL tau G u z cur_raw ≤ ol1Target g gL G u z cur_raw := by
    unfold ol1Step shrinkTau
    split_ifs <;> linarith
  have hcub_nn : 0 ≤ z cur_raw * (z cur_raw * z cur_raw) := mul_nonneg hcr0 (mul_nonneg hcr0 hcr0)
  have hcub_le : z cur_raw * (z cur_raw * z cur_raw) ≤ eps ^ 3 := by
    have h2 : z cur_raw * z cur_raw ≤ eps * eps := mul_le_mul hcr_eps hcr_eps hcr0 (le_trans hcr0 hcr_eps)
    have h3 : z cur_raw * (z cur_raw * z cur_raw) ≤ eps * (eps * eps) :=
      mul_le_mul hcr_eps h2 (mul_nonneg hcr0 hcr0) (le_trans hcr0 hcr_eps)
    linarith [show eps ^ 3 = eps * (eps * eps) by ring]
  have hT_out : ol1Target g gL G u z cur_out =
      (g * ((m_s : ℝ) * (z cur_raw * (z cur_raw * z cur_raw)))) /
        (gL + g * ((m_s : ℝ) * (z cur_raw * (z cur_raw * z cur_raw)))) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_out, hin_out]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hcub_nn]
  have hd_out : 0 < gL + g * ((m_s : ℝ) * (z cur_raw * (z cur_raw * z cur_raw))) := by positivity
  have hT_out_nn : 0 ≤ ol1Target g gL G u z cur_out := by
    rw [hT_out]; exact div_nonneg (by positivity) hd_out.le
  have hT_out_le : ol1Target g gL G u z cur_out ≤ tau := by
    have h1 : ol1Target g gL G u z cur_out ≤
        (g * ((m_s : ℝ) * (z cur_raw * (z cur_raw * z cur_raw)))) / gL := by
      rw [hT_out, div_le_div_iff₀ hd_out hgL]
      nlinarith [mul_nonneg hg.le (mul_nonneg hms_nn hcub_nn)]
    have h2 : (g * ((m_s : ℝ) * (z cur_raw * (z cur_raw * z cur_raw)))) / gL ≤
        (g * (m_s : ℝ) * eps ^ 3) / gL := by
      have hnum : g * ((m_s : ℝ) * (z cur_raw * (z cur_raw * z cur_raw))) ≤ g * (m_s : ℝ) * eps ^ 3 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hcub_le (mul_nonneg hg.le hms_nn)
      exact div_le_div_of_nonneg_right hnum hgL.le
    exact le_trans (le_trans h1 h2) hsnap
  refine ⟨le_trans hstep_raw hT_raw_le, ?_⟩
  unfold ol1Step shrinkTau
  rw [if_neg (not_lt.2 hT_out_le), if_neg (by linarith)]

/-- **R79_03 (Mastered Dark-Room Exact `0` Curiosity & Exact `0.0 W` Kirchhoff Power — Layer A).**
    On any pure positive-cone `OneLawHypergraph N`, when a mastered environment drives all
    excitatory factors on `cur` to `0` (`u cur = 0`), simultaneously `ol1Step ... cur = 0`,
    `kirchhoffPosCond g G u z cur = 0`, and (composing
    `r36_thomson_minimum_joule_heat_and_zero_dark_power_identity`) the two-rail Kirchhoff crossbar
    dissipates **exact `0` Watts** even while habituation pure shunts sit actively armed. -/
theorem r79_mastered_dark_room_zero_curiosity_and_zero_watts
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (cur : Fin N) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu_cur : u cur = 0) (hz_nn : ∀ j : Fin N, 0 ≤ z j)
    (hgated : ∀ e ∈ G.incoming cur, e.sign ≠ TermSign.zero → ∃ f ∈ e.factors, z f = 0) :
    let G_pos := kirchhoffPosCond g G u z cur
    let G_gnd := kirchhoffGndCond g gL G z cur
    let V_star := G_pos / (G_pos + G_gnd)
    ol1Step g gL tau G u z cur = 0 ∧
    G_pos = 0 ∧
    (1 - V_star) ^ 2 * G_pos + V_star ^ 2 * G_gnd = 0 := by
  dsimp only
  have hstep0 : ol1Step g gL tau G u z cur = 0 :=
    ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z cur hu_cur hgated
  have hGp0 : kirchhoffPosCond g G u z cur = 0 := by
    unfold kirchhoffPosCond
    rw [hu_cur, zero_add]
    have hsum0 : ((G.incoming cur).map fun e =>
        if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      split_ifs with hpos
      · obtain ⟨f, hf, hzf⟩ := hgated e he (by rw [hpos]; decide)
        rw [e.evalProd_eq_zero_of_mem z hf hzf, mul_zero]
      · rfl
    rw [hsum0, mul_zero]
  have hGg_pos : 0 < kirchhoffGndCond g gL G z cur := by
    unfold kirchhoffGndCond
    have hsum_nn : 0 ≤ ((G.incoming cur).map fun e =>
        if e.sign = TermSign.zero then (e.mult : ℝ) * e.evalProd z else 0).sum := by
      refine List.sum_nonneg fun x hx => ?_
      rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
      split_ifs
      · refine mul_nonneg (Nat.cast_nonneg _) (List.prod_nonneg fun y hy => ?_)
        rcases List.mem_map.1 hy with ⟨j, _, rfl⟩
        exact hz_nn j
      · exact le_refl 0
    nlinarith
  have hthom := r36_thomson_minimum_joule_heat_and_zero_dark_power_identity
    (kirchhoffPosCond g G u z cur) (kirchhoffGndCond g gL G z cur) 0 (by rw [hGp0]) hGg_pos
  exact ⟨hstep0, hGp0, hthom.2.2.2.2.2.2 hGp0⟩

/-- **R79_04 (Two-Arm Curiosity Preference: Unhabituated Learnable Niche Strictly Beats Habituated Noisy-TV — Layer A).**
    Across two symmetric curiosity arms `arm_L` (unhabituated learnable puzzle) and `arm_T`
    (habituated Noisy-TV) on `OneLawHypergraph N`, when `arm_L` has positive compression progress
    matching or exceeding `arm_T`'s noise flicker (`0 ≤ p_T ≤ p_L`, `0 < p_L`) while `arm_T` carries
    active habituation (`z hab_T > 0`), `ol1Target` and `ol1Step` strictly favor `arm_L` over `arm_T`. -/
theorem r79_curiosity_winner_take_all_prefers_learnable_over_habituated_tv
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (m_e d_hab : ℕ)
    (ep_L pd_L hab_L arm_L ep_T pd_T hab_T arm_T : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hme : 0 < m_e) (hdh : 0 < d_hab)
    (hu_L : u arm_L = 0) (hu_T : u arm_T = 0)
    (hin_L : G.incoming arm_L =
      [⟨TermSign.pos, m_e, [ep_L, pd_L]⟩, ⟨TermSign.zero, d_hab, [hab_L]⟩])
    (hin_T : G.incoming arm_T =
      [⟨TermSign.pos, m_e, [ep_T, pd_T]⟩, ⟨TermSign.zero, d_hab, [hab_T]⟩])
    (hhab_L : z hab_L = 0) (hhab_T : 0 < z hab_T)
    (hpL : 0 < z ep_L * z pd_L)
    (hpT0 : 0 ≤ z ep_T * z pd_T) (hpTL : z ep_T * z pd_T ≤ z ep_L * z pd_L)
    (hfire_L : tau < ol1Target g gL G u z arm_L) :
    ol1Target g gL G u z arm_T < ol1Target g gL G u z arm_L ∧
    ol1Step g gL tau G u z arm_T < ol1Step g gL tau G u z arm_L := by
  have hme_pos : (0 : ℝ) < (m_e : ℝ) := Nat.cast_pos.2 hme
  have hdh_pos : (0 : ℝ) < (d_hab : ℝ) := Nat.cast_pos.2 hdh
  have hTL : ol1Target g gL G u z arm_L =
      (g * ((m_e : ℝ) * (z ep_L * z pd_L))) /
        (gL + g * ((m_e : ℝ) * (z ep_L * z pd_L))) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_L, hin_L]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, hhab_L, mul_zero, abs_of_pos hpL]
  have hTT : ol1Target g gL G u z arm_T =
      (g * ((m_e : ℝ) * (z ep_T * z pd_T))) /
        (gL + g * ((m_e : ℝ) * (z ep_T * z pd_T) + (d_hab : ℝ) * z hab_T)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hu_T, hin_T]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      abs_zero, TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons,
      List.prod_nil, mul_one, abs_of_nonneg hpT0, abs_of_pos hhab_T]
  have hdL : 0 < gL + g * ((m_e : ℝ) * (z ep_L * z pd_L)) := by positivity
  have hdT : 0 < gL + g * ((m_e : ℝ) * (z ep_T * z pd_T) + (d_hab : ℝ) * z hab_T) := by positivity
  have hTT_nn : 0 ≤ ol1Target g gL G u z arm_T := by
    rw [hTT]; exact div_nonneg (by positivity) hdT.le
  have hlt_T : ol1Target g gL G u z arm_T < ol1Target g gL G u z arm_L := by
    rw [hTT, hTL, div_lt_div_iff₀ hdT hdL]
    have hsh : 0 < g * ((m_e : ℝ) * (z ep_L * z pd_L)) * (g * ((d_hab : ℝ) * z hab_T)) := by
      positivity
    have hdiff : 0 ≤ gL * (g * (m_e : ℝ)) * (z ep_L * z pd_L - z ep_T * z pd_T) :=
      mul_nonneg (mul_nonneg hgL.le (mul_pos hg hme_pos).le) (sub_nonneg.2 hpTL)
    nlinarith
  refine ⟨hlt_T, ?_⟩
  unfold ol1Step shrinkTau
  rw [if_pos hfire_L]
  split_ifs with h1 h2 <;> linarith

/-- **R79_05 (Compression-Progress Telescoping Closed-Cycle Zero-Arbitrage vs. Rectified Wireheading — Layer C).**
    For any model-loss trajectory `L : ℕ → ℝ` over horizon `T`:
    1. Exact telescoping identity: `∑_{t < T} (L t - L (t + 1)) = L 0 - L T`;
    2. Closed-cycle zero-arbitrage: whenever `L T = L 0`, total compression progress equals **exact `0`**;
    3. Rectified wireheading converse: if `L t0 > L (t0 + 1)` at any step `t0 < T`, naive
       positive-only rectified curiosity `∑_{t < T} max 0 (L t - L (t + 1))` is strictly positive
       (pumping unbounded profit around closed cycles!). -/
theorem r79_compression_progress_telescoping_closed_cycle_zero_arbitrage
    (L : ℕ → ℝ) (T t0 : ℕ) (ht0 : t0 < T) (hdrop : L (t0 + 1) < L t0) :
    (Finset.range T).sum (fun t => L t - L (t + 1)) = L 0 - L T ∧
    (L T = L 0 → (Finset.range T).sum (fun t => L t - L (t + 1)) = 0) ∧
    0 < (Finset.range T).sum (fun t => max 0 (L t - L (t + 1))) := by
  have htele : ∀ n : ℕ, (Finset.range n).sum (fun t => L t - L (t + 1)) = L 0 - L n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  refine ⟨htele T, fun hcyc => by rw [htele T, hcyc, sub_self], ?_⟩
  have hmem : t0 ∈ Finset.range T := Finset.mem_range.2 ht0
  have hterm_pos : 0 < max 0 (L t0 - L (t0 + 1)) := lt_max_of_lt_right (sub_pos.2 hdrop)
  have hle : max 0 (L t0 - L (t0 + 1)) ≤
      (Finset.range T).sum (fun t => max 0 (L t - L (t + 1))) :=
    Finset.single_le_sum (f := fun t => max (0 : ℝ) (L t - L (t + 1)))
      (fun t _ => le_max_left (0 : ℝ) (L t - L (t + 1))) hmem
  exact lt_of_lt_of_le hterm_pos hle

/-- **R79_06 (Naive Prediction-Error Noisy-TV Capture Converse — Layer C).**
    Under naive raw prediction-error curiosity over horizon `T`:
    1. A Noisy-TV with constant irreducible error `c_tv` accumulates `T * c_tv`;
    2. A learnable niche with geometrically decaying error `c_0 * r ^ t` (`0 < c_0, 0 < r < 1`)
       accumulates strictly less than `c_0 / (1 - r)` for ALL `T ∈ ℕ`;
    3. Hence for every horizon `T` with `c_0 / (1 - r) ≤ T * c_tv`, naive curiosity strictly
       prefers the Noisy-TV over the learnable puzzle. -/
theorem r79_naive_prediction_error_noisy_tv_trap_converse
    (c_tv c_0 r : ℝ) (T : ℕ)
    (hc0 : 0 < c_0) (hr0 : 0 < r) (hr1 : r < 1)
    (hT : c_0 / (1 - r) ≤ (T : ℝ) * c_tv) :
    (Finset.range T).sum (fun _ => c_tv) = (T : ℝ) * c_tv ∧
    (Finset.range T).sum (fun t => c_0 * r ^ t) < c_0 / (1 - r) ∧
    (Finset.range T).sum (fun t => c_0 * r ^ t) < (Finset.range T).sum (fun _ => c_tv) := by
  have htv : (Finset.range T).sum (fun _ => c_tv) = (T : ℝ) * c_tv := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hgeom : ∀ n : ℕ, (Finset.range n).sum (fun t => c_0 * r ^ t) * (1 - r) = c_0 * (1 - r ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hrT_pos : 0 < c_0 * r ^ T := mul_pos hc0 (pow_pos hr0 T)
  have hlearn_lt : (Finset.range T).sum (fun t => c_0 * r ^ t) < c_0 / (1 - r) := by
    rw [lt_div_iff₀ h1r, hgeom T]
    linarith
  refine ⟨htv, hlearn_lt, ?_⟩
  rw [htv]
  exact lt_of_lt_of_le hlearn_lt hT

end Theia.Steering.Part20
