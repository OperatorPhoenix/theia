import Mathlib
import Theia.Steering.Part15
import Arche.Core.Async
import Arche.Phase.MinskyISA

set_option autoImplicit false

/-!
# `OneLawSteeringFoundationsPart16` — Wave 6 Batch 1 Frontier Rungs 64–67 (`24` Theorems)

Mechanizes Rungs 64–67 of the One-Law Steering Foundations series (`0 sorry`, `0` warnings,
`[propext, Classical.choice, Quot.sound]` only; **`14` Layer-A `OneLawHypergraph` + `1` Layer-B
`shrinkTau` + `9` Layer-C** theorems):

- **§1 (`Rung 64`, `R64_01–R64_06`):** Tanner-graph `LDPC` iterative dual-rail parity belief-flipping
  & multi-error expander recovery — Gallager (1962); Sipser & Spielman (1996); Zhao, Xiong, Ye & Yan
  (`arXiv:2604.12332`); Moradi, Kim & Chou (`arXiv:2610.01068`). Credits and invokes
  `TopologicalOrganismRev3Laws.ol4_cutSet_zeroes_downstream_when_noBypass`.
- **§2 (`Rung 65`, `R65_01–R65_06`):** Positive-cone stochastic thermodynamics: detailed-balance
  symmetry vs. directed phase-ratchet entropy production — Schnakenberg (1976); Mohite & Rieger
  (`arXiv:2504.10515`); Metzger, Ro & Tailleur (`arXiv:2412.07851`); Artini, Lo Monaco, Imparato,
  Paternostro & Donadi (`arXiv:2507.23322`). Credits `AtlasTheory.Hodge.CostHolonomyAndArbitrage`
  (`edge_entropy_production_nonneg_and_eq_zero_iff`) and `OneLawSteeringFoundationsPart9` (`R36_01`).
- **§3 (`Rung 66`, `R66_01–R66_06`):** Huygens in-phase oscillator synchronization vs. mutual
  phase-shunt anti-phase `M`-slot TDMA multiplexing — Huygens (1673); Suman & Jalan
  (`arXiv:2612.21711`); Veenstra, van Roij & Dijkstra (`arXiv:2612.13522`); de Wolff, Chakraborty,
  Kiss, Bick & Rink (`arXiv:2510.27524`).
- **§4 (`Rung 67`, `R67_01–R67_06`):** Positive-cone `Order-3` explaining-away compressed sensing /
  non-negative sparse recovery — Donoho (2006); Bian, Sun, Zhao, Zhou & Meng (`arXiv:2602.15880`);
  Yu & Huang (`arXiv:2605.25397`); Li & Mazumdar (`arXiv:2511.10777`). Credits and invokes
  `OneLawSteeringFoundationsPart10.r40_positive_cone_order3_kv_attention_zero_distractor_invariance`.
-/

namespace Theia.Steering.Part16
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open scoped BigOperators
open Arche.Core
open Theia.Steering.Part06
open Theia.Steering.Part09

/-! ## §1. Rung 64: Tanner-Graph `LDPC` Iterative Dual-Rail Parity Belief-Flipping & Expander Recovery -/

/-- **R64_01 (Tanner-Graph Clean Codeword Zero-Flip-Trigger & Dual-Rail Preservation on `OneLawHypergraph` — Layer A).**
    On a dual-rail Tanner-graph `LDPC` `OneLawHypergraph N` over parity-check structure
    `varsOf : Fin M → Finset (Fin N_var)` with syndrome coordinates `synNode : Fin M → Fin N`,
    flip-trigger coordinate `flipNode : Fin N`, and conditional-flipper false rail `outFalse : Fin N`
    (`G.incoming outFalse = [⟨.pos, m_r, [vFalse, holdNode]⟩, ⟨.pos, m_r, [vTrue, flipNode]⟩]`):
    whenever `cw : Fin N_var → Bool` is a valid even-parity codeword across all incident checks
    `c ∈ checks_v` (`((varsOf c).filter fun v => cw v = true).card % 2 = 0`), even check parity zeroes
    the syndrome rail (`z (synNode c) = 0`), and every active quorum hyperedge into `flipNode` gates on
    at least one incident check in `checks_v`:
    1. Every incident syndrome rail vanishes (`∀ c ∈ checks_v, z (synNode c) = 0`);
    2. `ol1Step g gL tau G u z flipNode = 0` (reusing `ol4_cutSet_zeroes_downstream_when_noBypass`);
    3. At `z flipNode = 0` and clean false input rail `z vFalse = 0` (`u outFalse = 0`), the dual-rail
       conditional flipper preserves `0.0` on the false output rail (`ol1Step g gL tau G u z outFalse = 0`). -/
theorem r64_tanner_clean_codeword_zero_flip_trigger_on_hypergraph
    {M N_var N : ℕ} (G : OneLawHypergraph N)
    (varsOf : Fin M → Finset (Fin N_var)) (cw : Fin N_var → Bool)
    (synNode : Fin M → Fin N) (checks_v : Finset (Fin M)) (m_r : ℕ)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (vFalse vTrue holdNode flipNode outFalse : Fin N)
    (hu_flip : u flipNode = 0) (hu_out : u outFalse = 0)
    (hcw : ∀ c ∈ checks_v, ((varsOf c).filter fun v => cw v = true).card % 2 = 0)
    (hsyn : ∀ c ∈ checks_v, ((varsOf c).filter fun v => cw v = true).card % 2 = 0 → z (synNode c) = 0)
    (hquorum : ∀ e ∈ G.incoming flipNode, e.sign ≠ TermSign.zero → ∃ c ∈ checks_v, synNode c ∈ e.factors)
    (hout_inc : G.incoming outFalse = [⟨.pos, m_r, [vFalse, holdNode]⟩, ⟨.pos, m_r, [vTrue, flipNode]⟩])
    (hz_vFalse : z vFalse = 0) (hz_flip : z flipNode = 0) :
    (∀ c ∈ checks_v, z (synNode c) = 0) ∧
    ol1Step g gL tau G u z flipNode = 0 ∧
    ol1Step g gL tau G u z outFalse = 0 := by
  have hclean : ∀ c ∈ checks_v, z (synNode c) = 0 := fun c hc => hsyn c hc (hcw c hc)
  have hflip0 : ol1Step g gL tau G u z flipNode = 0 :=
    ol4_cutSet_zeroes_downstream_when_noBypass g gL tau htau G (checks_v.image synNode) u z flipNode hu_flip
      (fun e he hs => by
        obtain ⟨c, hc_mem, hc_fac⟩ := hquorum e he hs
        exact ⟨synNode c, Finset.mem_image_of_mem synNode hc_mem, hc_fac⟩)
      (fun s hs => by
        rcases Finset.mem_image.1 hs with ⟨c, hc_mem, rfl⟩
        exact hclean c hc_mem)
  have hout0 : ol1Step g gL tau G u z outFalse = 0 :=
    ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z outFalse hu_out (fun e he _hs => by
      rw [hout_inc] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h1 | h2
      · rw [h1]; exact ⟨vFalse, by simp, hz_vFalse⟩
      · rw [h2]; exact ⟨flipNode, by simp, hz_flip⟩)
  exact ⟨hclean, hflip0, hout0⟩

/-- **R64_02 (Unique-Neighbor Expander Tanner Bit-Flip Exact Syndrome-Weight Lyapunov Descent — Layer C).**
    On any bipartite Tanner parity-check matrix `H : Fin M → Fin N_var → Bool`, flipping variable `v_star`
    toggles the syndrome vector `syn` to `syn' c = xor (syn c) (H c v_star)`. With column degree
    `d_v = |{c | H c v_star}|` and unsatisfied incident check count `unsat = |{c | H c v_star ∧ syn c}|`:
    1. **Exact Syndrome-Weight Balance:** `|{c | syn' c}| + 2 * unsat = |{c | syn c}| + d_v`;
    2. **Strict Expander Lyapunov Descent:** Whenever `d_v < 2 * unsat` (`> 1/2` of `v_star`'s checks are
       unsatisfied), flipping `v_star` **strictly reduces total syndrome weight** `|{c | syn' c}| < |{c | syn c}|`. -/
theorem r64_unique_neighbor_expander_bitflip_strict_syndrome_lyapunov_descent
    {M N_var : ℕ} (H : Fin M → Fin N_var → Bool) (syn : Fin M → Bool) (v_star : Fin N_var) :
    let syn' : Fin M → Bool := fun c => xor (syn c) (H c v_star)
    let d_v : ℕ := (Finset.univ.filter fun c => H c v_star = true).card
    let unsat : ℕ := (Finset.univ.filter fun c => H c v_star = true ∧ syn c = true).card
    let wt : (Fin M → Bool) → ℕ := fun s => (Finset.univ.filter fun c => s c = true).card
    wt syn' + 2 * unsat = wt syn + d_v ∧
    (d_v < 2 * unsat → wt syn' < wt syn) := by
  dsimp only
  set U := Finset.univ.filter fun c : Fin M => H c v_star = true ∧ syn c = true
  set S := Finset.univ.filter fun c : Fin M => H c v_star = true ∧ syn c = false
  set O := Finset.univ.filter fun c : Fin M => H c v_star = false ∧ syn c = true
  have hdisj_US : Disjoint U S := Finset.disjoint_filter.2 (fun c _ h1 h2 => by rw [h1.2] at h2; exact Bool.noConfusion h2.2)
  have hdisj_UO : Disjoint U O := Finset.disjoint_filter.2 (fun c _ h1 h2 => by rw [h1.1] at h2; exact Bool.noConfusion h2.1)
  have hdisj_SO : Disjoint S O := Finset.disjoint_filter.2 (fun c _ h1 h2 => by rw [h1.1] at h2; exact Bool.noConfusion h2.1)
  have hdv_eq : (Finset.univ.filter fun c : Fin M => H c v_star = true) = U ∪ S := by
    ext c; simp only [U, S, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases syn c <;> simp
  have hwt_old : (Finset.univ.filter fun c : Fin M => syn c = true) = U ∪ O := by
    ext c; simp only [U, O, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases H c v_star <;> simp
  have hwt_new : (Finset.univ.filter fun c : Fin M => xor (syn c) (H c v_star) = true) = S ∪ O := by
    ext c; simp only [S, O, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases H c v_star <;> cases syn c <;> simp
  have hcard_dv : (Finset.univ.filter fun c : Fin M => H c v_star = true).card = U.card + S.card := by
    rw [hdv_eq, Finset.card_union_of_disjoint hdisj_US]
  have hcard_old : (Finset.univ.filter fun c : Fin M => syn c = true).card = U.card + O.card := by
    rw [hwt_old, Finset.card_union_of_disjoint hdisj_UO]
  have hcard_new : (Finset.univ.filter fun c : Fin M => xor (syn c) (H c v_star) = true).card = S.card + O.card := by
    rw [hwt_new, Finset.card_union_of_disjoint hdisj_SO]
  refine ⟨by omega, fun hlt => by omega⟩

/-- **R64_03 (Girth-`≥ 6` `4`-Regular Tanner Graph Exact `1`- and `2`-Bit Error `3`-of-`4` Quorum Isolation — Layer C).**
    In ANY `4`-variable-regular Tanner graph (`(checksOf v).card = 4`) with girth `≥ 6` (zero 4-cycles:
    `∀ v1 ≠ v2, (checksOf v1 ∩ checksOf v2).card ≤ 1`):
    1. **Single-Bit Error `{e1}`:** `e1` has `4 ≥ 3` unsatisfied checks while every healthy `v ≠ e1` has `≤ 1 < 3`;
    2. **Double-Bit Error `{e1, e2}` (`e1 ≠ e2`, where `[7, 4, 3]` Hamming aliases!):** with active syndrome
       set `symmDiff (checksOf e1) (checksOf e2)`, **both** corrupted bits satisfy `3 ≤ (checksOf e_i ∩ syn2).card`
       while **every** healthy bit `v ∉ {e1, e2}` satisfies `(checksOf v ∩ syn2).card ≤ 2 < 3`! -/
theorem r64_girth6_four_regular_tanner_one_and_two_bit_error_quorum_isolation
    {M N_var : ℕ} (checksOf : Fin N_var → Finset (Fin M))
    (hreg : ∀ v : Fin N_var, (checksOf v).card = 4)
    (hgirth6 : ∀ v1 v2 : Fin N_var, v1 ≠ v2 → (checksOf v1 ∩ checksOf v2).card ≤ 1)
    (e1 e2 : Fin N_var) (he12 : e1 ≠ e2) :
    let syn1 := checksOf e1
    let syn2 := (checksOf e1 \ checksOf e2) ∪ (checksOf e2 \ checksOf e1)
    (checksOf e1 ∩ syn1).card = 4 ∧
    (∀ v : Fin N_var, v ≠ e1 → (checksOf v ∩ syn1).card ≤ 1) ∧
    3 ≤ (checksOf e1 ∩ syn2).card ∧
    3 ≤ (checksOf e2 ∩ syn2).card ∧
    (∀ v : Fin N_var, v ≠ e1 → v ≠ e2 → (checksOf v ∩ syn2).card ≤ 2) := by
  dsimp only
  have he1_self : (checksOf e1 ∩ checksOf e1).card = 4 := by rw [Finset.inter_self, hreg e1]
  have hov12 : (checksOf e1 ∩ checksOf e2).card ≤ 1 := hgirth6 e1 e2 he12
  have hs1_eq : checksOf e1 ∩ ((checksOf e1 \ checksOf e2) ∪ (checksOf e2 \ checksOf e1)) =
      checksOf e1 \ (checksOf e1 ∩ checksOf e2) := by
    ext c; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hs2_eq : checksOf e2 ∩ ((checksOf e1 \ checksOf e2) ∪ (checksOf e2 \ checksOf e1)) =
      checksOf e2 \ (checksOf e1 ∩ checksOf e2) := by
    ext c; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hc1 : 3 ≤ (checksOf e1 \ (checksOf e1 ∩ checksOf e2)).card := by
    have hsub : checksOf e1 ∩ checksOf e2 ⊆ checksOf e1 := Finset.inter_subset_left
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rw [hreg e1] at hsd
    omega
  have hc2 : 3 ≤ (checksOf e2 \ (checksOf e1 ∩ checksOf e2)).card := by
    have hsub : checksOf e1 ∩ checksOf e2 ⊆ checksOf e2 := Finset.inter_subset_right
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rw [hreg e2] at hsd
    omega
  refine ⟨he1_self, fun v hv => hgirth6 v e1 hv, by rwa [hs1_eq], by rwa [hs2_eq], fun v hv1 hv2 => ?_⟩
  have hsub_v : checksOf v ∩ ((checksOf e1 \ checksOf e2) ∪ (checksOf e2 \ checksOf e1)) ⊆
      (checksOf v ∩ checksOf e1) ∪ (checksOf v ∩ checksOf e2) := by
    intro c; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  calc (checksOf v ∩ ((checksOf e1 \ checksOf e2) ∪ (checksOf e2 \ checksOf e1))).card
      ≤ ((checksOf v ∩ checksOf e1) ∪ (checksOf v ∩ checksOf e2)).card := Finset.card_le_card hsub_v
    _ ≤ (checksOf v ∩ checksOf e1).card + (checksOf v ∩ checksOf e2).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hgirth6 v e1 hv1) (hgirth6 v e2 hv2)
    _ = 2 := rfl

/-- **R64_04 (Positive-Cone `Order-3` `3`-of-`4` Check-Syndrome Quorum Exact Threshold Gate on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph 5` where flip-trigger coordinate `4` receives the `4` pure-excitatory `Order-3`
    check triples `[⟨.pos, m_q, [0,1,2]⟩, ⟨.pos, m_q, [0,1,3]⟩, ⟨.pos, m_q, [0,2,3]⟩, ⟨.pos, m_q, [1,2,3]⟩]`
    (`u = 0`, `0 < g, 0 < gL, 0 ≤ tau, 0 < z_hi, 1 ≤ m_q`, `tau < (g * m_q * z_hi^3) / (gL + g * m_q * z_hi^3)`),
    across ALL `16` Boolean check patterns `(b0, b1, b2, b3)`:
    1. When `≤ 2` checks are unsatisfied, `ol1Step g gL tau G 0 z 4 = 0` (**exact `0.0`**);
    2. When `≥ 3` checks are unsatisfied, `0 < ol1Step g gL tau G 0 z 4` (**exact flip trigger**). -/
theorem r64_order3_three_of_four_syndrome_quorum_exact_threshold_on_hypergraph
    (m_q : ℕ) (g gL tau z_hi : ℝ) (b0 b1 b2 b3 : Bool)
    (hmq : 1 ≤ m_q) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < z_hi)
    (hign : tau < (g * (m_q : ℝ) * z_hi ^ 3) / (gL + g * (m_q : ℝ) * z_hi ^ 3)) :
    let G : OneLawHypergraph 5 :=
      ⟨fun i => if i = (4 : Fin 5) then
        [⟨.pos, m_q, [0, 1, 2]⟩, ⟨.pos, m_q, [0, 1, 3]⟩,
         ⟨.pos, m_q, [0, 2, 3]⟩, ⟨.pos, m_q, [1, 2, 3]⟩] else []⟩
    let z : Fin 5 → ℝ := fun k =>
      if k = 0 then (if b0 then z_hi else 0)
      else if k = 1 then (if b1 then z_hi else 0)
      else if k = 2 then (if b2 then z_hi else 0)
      else if k = 3 then (if b3 then z_hi else 0)
      else 0
    let u0 : Fin 5 → ℝ := fun _ => 0
    let cnt := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
    (cnt ≤ 2 → ol1Step g gL tau G u0 z 4 = 0) ∧
    (3 ≤ cnt → 0 < ol1Step g gL tau G u0 z 4) := by
  have hmq_pos : (0 : ℝ) < (m_q : ℝ) := Nat.cast_pos.2 (by omega)
  have hz3_pos : 0 < z_hi * (z_hi * z_hi) := by positivity
  have h1_lt_4 : (g * (m_q : ℝ) * z_hi ^ 3) / (gL + g * (m_q : ℝ) * z_hi ^ 3) ≤
      (g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) /
        (gL + g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) := by
    have hd1 : 0 < gL + g * (m_q : ℝ) * z_hi ^ 3 := by positivity
    have hd4 : 0 < gL + g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi)))) := by positivity
    rw [div_le_div_iff₀ hd1 hd4]
    have hdiff4 : g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi)))) * (gL + g * (m_q : ℝ) * z_hi ^ 3) -
        g * (m_q : ℝ) * z_hi ^ 3 * (gL + g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) =
        3 * g * gL * (m_q : ℝ) * (z_hi * (z_hi * z_hi)) := by ring
    have hpos4 : 0 < 3 * g * gL * (m_q : ℝ) * (z_hi * (z_hi * z_hi)) := by positivity
    linarith
  have hign1 : tau < (g * ((m_q : ℝ) * (z_hi * (z_hi * z_hi)))) /
      (gL + g * ((m_q : ℝ) * (z_hi * (z_hi * z_hi)))) := by
    convert hign using 2 <;> ring
  have hign4 : tau < (g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) /
      (gL + g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) := lt_of_lt_of_le hign h1_lt_4
  have hsh0 : shrinkTau tau 0 = 0 := shrinkTau_zero htau
  have hsh1 : 0 < shrinkTau tau ((g * ((m_q : ℝ) * (z_hi * (z_hi * z_hi)))) /
      (gL + g * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) := by
    unfold shrinkTau; rw [if_pos hign1]; linarith
  have hsh4 : 0 < shrinkTau tau ((g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))))) /
      (gL + g * (4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi)))))) := by
    unfold shrinkTau; rw [if_pos hign4]; linarith
  dsimp only
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, abs_of_pos hz3_pos]
    exact hsh1
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, abs_of_pos hz3_pos]
    exact hsh1
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, hsh0]
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, abs_of_pos hz3_pos]
    exact hsh1
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, abs_of_pos hz3_pos]
    exact hsh1
  · simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, abs_of_pos hz3_pos]
    have h4a : (m_q : ℝ) * (z_hi * (z_hi * z_hi)) + ((m_q : ℝ) * (z_hi * (z_hi * z_hi)) +
        ((m_q : ℝ) * (z_hi * (z_hi * z_hi)) + (m_q : ℝ) * (z_hi * (z_hi * z_hi)))) =
        4 * ((m_q : ℝ) * (z_hi * (z_hi * z_hi))) := by ring
    rw [h4a]
    exact hsh4

/-- **R64_05 (Dual-Rail Positive-Cone Conditional Bit-Flipper Hold & Invert Routing on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph 6` (`0 = V0, 1 = V1, 2 = Hold, 3 = Flip, 4 = Out0, 5 = Out1`, pure-excitatory `s = +1`:
    `Out0` receives `[(.pos, m_r, [0, 2]), (.pos, m_r, [1, 3])]`;
    `Out1` receives `[(.pos, m_r, [1, 2]), (.pos, m_r, [0, 3])]`), across all `b, doFlip : Bool`,
    `ol1Step` outputs exact 1-hot `(xor b doFlip)` (`0.0` on the false rail, `> 0` on the true rail). -/
theorem r64_dual_rail_positive_cone_conditional_bitflipper_hold_and_invert
    (m_r : ℕ) (g gL tau z_hi : ℝ) (b doFlip : Bool)
    (_hmr : 1 ≤ m_r) (_hg : 0 < g) (_hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < z_hi)
    (hign : tau < (g * (m_r : ℝ) * z_hi ^ 2) / (gL + g * (m_r : ℝ) * z_hi ^ 2)) :
    let G : OneLawHypergraph 6 :=
      ⟨fun i =>
        if i = (4 : Fin 6) then [⟨.pos, m_r, [0, 2]⟩, ⟨.pos, m_r, [1, 3]⟩]
        else if i = (5 : Fin 6) then [⟨.pos, m_r, [1, 2]⟩, ⟨.pos, m_r, [0, 3]⟩]
        else []⟩
    let z : Fin 6 → ℝ := fun k =>
      if k = 0 then (if b then 0 else z_hi)
      else if k = 1 then (if b then z_hi else 0)
      else if k = 2 then (if doFlip then 0 else z_hi)
      else if k = 3 then (if doFlip then z_hi else 0)
      else 0
    let u0 : Fin 6 → ℝ := fun _ => 0
    ((0 < ol1Step g gL tau G u0 z 5 ∧ ol1Step g gL tau G u0 z 4 = 0) ↔ xor b doFlip = true) ∧
    ((0 < ol1Step g gL tau G u0 z 4 ∧ ol1Step g gL tau G u0 z 5 = 0) ↔ xor b doFlip = false) := by
  have hz2_pos : 0 < z_hi * z_hi := mul_pos hzhi hzhi
  have hign2 : tau < (g * ((m_r : ℝ) * (z_hi * z_hi))) / (gL + g * ((m_r : ℝ) * (z_hi * z_hi))) := by
    convert hign using 2 <;> ring
  have hsh0 : shrinkTau tau 0 = 0 := shrinkTau_zero htau
  have hsh_pos : 0 < shrinkTau tau ((g * ((m_r : ℝ) * (z_hi * z_hi))) / (gL + g * ((m_r : ℝ) * (z_hi * z_hi)))) := by
    unfold shrinkTau; rw [if_pos hign2]; linarith
  dsimp only
  cases b <;> cases doFlip <;>
    simp [ol1Step, ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum,
      OneLawTerm.evalProd, TermSign.toReal, abs_of_pos hz2_pos, hsh0, hsh_pos]

/-- **R64_06 (Even-Intersection Stopping / Trapping Set Zero-Syndrome Stagnation Converse — Layer C).**
    Conversely, if a non-empty error support `S : Finset (Fin N_var)` (`S.Nonempty`) intersects every
    Tanner parity check `c : Fin M` in an even number of variables (`(varsOf c ∩ S).card % 2 = 0`), then
    every check parity vanishes identically (`0` unsatisfied checks despite `1 ≤ S.card`), permanently
    stalling any syndrome-driven decoder with `0` bit flips! -/
theorem r64_even_intersection_stopping_set_zero_syndrome_trapping_converse
    {M N_var : ℕ} (varsOf : Fin M → Finset (Fin N_var)) (S : Finset (Fin N_var))
    (hnonempty : S.Nonempty)
    (heven : ∀ c : Fin M, (varsOf c ∩ S).card % 2 = 0) :
    1 ≤ S.card ∧
    (Finset.univ.filter fun c : Fin M => (varsOf c ∩ S).card % 2 = 1).card = 0 := by
  refine ⟨Finset.Nonempty.card_pos hnonempty, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hodd
  rw [heven c] at hodd
  omega

/-! ## §2. Rung 65: Positive-Cone Stochastic Thermodynamics: Detailed Balance vs. Directed Ratchet -/

/-- **R65_01 (Detailed-Balance Zero Probability Flux, Kolmogorov Cycle Unity & Zero Schnakenberg Entropy — Layer C).**
    For any finite Markov state network `Fin S` with positive equilibrium `p i > 0` and transition rates `W`
    satisfying Detailed Balance `p i * W i j = p j * W j i`:
    1. Every pairwise probability current `p i * W i j - p j * W j i = 0`;
    2. Around every 3-cycle `(i, j, k)`, Kolmogorov forward and reverse rate products match (`W i j * W j k * W k i = W i k * W k j * W j i`);
    3. Total Schnakenberg entropy production `(1/2) * ∑_i ∑_j (p i * W i j - p j * W j i) * log ((p i * W i j) / (p j * W j i)) = 0`. -/
theorem r65_detailed_balance_zero_flux_kolmogorov_cycle_and_zero_entropy
    {S : ℕ} (p : Fin S → ℝ) (W : Fin S → Fin S → ℝ)
    (hp : ∀ i : Fin S, 0 < p i)
    (hdb : ∀ i j : Fin S, p i * W i j = p j * W j i) :
    (∀ i j : Fin S, p i * W i j - p j * W j i = 0) ∧
    (∀ i j k : Fin S, W i j * W j k * W k i = W i k * W k j * W j i) ∧
    (1 / 2 : ℝ) * (∑ i : Fin S, ∑ j : Fin S,
      (p i * W i j - p j * W j i) * Real.log ((p i * W i j) / (p j * W j i))) = 0 := by
  have hflux : ∀ i j : Fin S, p i * W i j - p j * W j i = 0 := fun i j => sub_eq_zero.2 (hdb i j)
  refine ⟨hflux, fun i j k => ?_, ?_⟩
  · have hprod_p : 0 < p i * p j * p k := mul_pos (mul_pos (hp i) (hp j)) (hp k)
    have hmul_eq : (p i * p j * p k) * (W i j * W j k * W k i) =
        (p i * p j * p k) * (W i k * W k j * W j i) := by
      calc (p i * p j * p k) * (W i j * W j k * W k i)
          = (p i * W i j) * (p j * W j k) * (p k * W k i) := by ring
        _ = (p j * W j i) * (p k * W k j) * (p i * W i k) := by rw [hdb i j, hdb j k, hdb k i]
        _ = (p i * p j * p k) * (W i k * W k j * W j i) := by ring
    exact mul_left_cancel₀ hprod_p.ne' hmul_eq
  · have hsum0 : (∑ i : Fin S, ∑ j : Fin S,
        (p i * W i j - p j * W j i) * Real.log ((p i * W i j) / (p j * W j i))) = 0 :=
      Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by rw [hflux i j, zero_mul]))
    rw [hsum0, mul_zero]

/-- **R65_02 (Broken Detailed Balance Strictly Positive Schnakenberg Entropy Production `iff` — Layer C).**
    For any pair of positive forward and reverse transition fluxes `0 < f_fwd`, `0 < f_rev`
    (cf. `AtlasTheory.Hodge.CostHolonomyAndArbitrage.edge_entropy_production_nonneg_and_eq_zero_iff`):
    1. Non-negativity (Second Law): `0 ≤ (f_fwd - f_rev) * Real.log (f_fwd / f_rev)`;
    2. Strict Entropy Production `iff` Broken Detailed Balance:
       `0 < (f_fwd - f_rev) * Real.log (f_fwd / f_rev) ↔ f_fwd ≠ f_rev`. -/
theorem r65_broken_detailed_balance_strictly_positive_schnakenberg_entropy_iff
    (f_fwd f_rev : ℝ) (hfwd : 0 < f_fwd) (hrev : 0 < f_rev) :
    0 ≤ (f_fwd - f_rev) * Real.log (f_fwd / f_rev) ∧
    (0 < (f_fwd - f_rev) * Real.log (f_fwd / f_rev) ↔ f_fwd ≠ f_rev) := by
  have hstrict : f_fwd ≠ f_rev → 0 < (f_fwd - f_rev) * Real.log (f_fwd / f_rev) := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hrat : 1 < f_rev / f_fwd := (one_lt_div hfwd).2 hlt
      have hlog_pos : 0 < Real.log (f_rev / f_fwd) := Real.log_pos hrat
      have hlog_inv : Real.log (f_fwd / f_rev) = -Real.log (f_rev / f_fwd) := by
        rw [Real.log_div hfwd.ne' hrev.ne', Real.log_div hrev.ne' hfwd.ne']; ring
      rw [hlog_inv]
      have : (f_fwd - f_rev) * (-Real.log (f_rev / f_fwd)) = (f_rev - f_fwd) * Real.log (f_rev / f_fwd) := by ring
      rw [this]
      exact mul_pos (by linarith) hlog_pos
    · have hrat : 1 < f_fwd / f_rev := (one_lt_div hrev).2 hgt
      exact mul_pos (by linarith) (Real.log_pos hrat)
  refine ⟨?_, ?_⟩
  · by_cases heq : f_fwd = f_rev
    · subst heq; simp
    · exact (hstrict heq).le
  · refine ⟨fun hpos heq => ?_, hstrict⟩
    subst heq; simp at hpos

/-- **R65_03 (Symmetric Mutual-Shunt Ring Zero Cyclic Flux & Spatial-Reversal Equivariance on `OneLawHypergraph` — Layer A).**
    On the symmetric 3-node mutual-shunt positive-cone `OneLawHypergraph 3` (`0 ← shunts 1,2`; `1 ← shunts 2,0`;
    `2 ← shunts 0,1`), every uniform state `z_eq` has `0.0` pairwise cyclic flux `z i * ol1Target j - z j * ol1Target i = 0`,
    and spatial reflection `rev (1 ↔ 2)` commutes identically with `ol1Step` across ALL states `z_any`! -/
theorem r65_symmetric_mutual_shunt_ring_zero_cyclic_flux_and_reversal_symmetry
    (m_sh : ℕ) (g gL tau u0 z_eq : ℝ) (z_any : Fin 3 → ℝ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun i =>
        if i = (0 : Fin 3) then [⟨.zero, m_sh, [1]⟩, ⟨.zero, m_sh, [2]⟩]
        else if i = (1 : Fin 3) then [⟨.zero, m_sh, [2]⟩, ⟨.zero, m_sh, [0]⟩]
        else [⟨.zero, m_sh, [0]⟩, ⟨.zero, m_sh, [1]⟩]⟩
    let u : Fin 3 → ℝ := fun _ => u0
    let z_unif : Fin 3 → ℝ := fun _ => z_eq
    let rev : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    (∀ i j : Fin 3, z_unif i * ol1Target g gL G u z_unif j - z_unif j * ol1Target g gL G u z_unif i = 0) ∧
    (∀ i : Fin 3, ol1Step g gL tau G u (z_any ∘ rev) i = ol1Step g gL tau G u z_any (rev i)) := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun i =>
      if i = (0 : Fin 3) then [⟨.zero, m_sh, [1]⟩, ⟨.zero, m_sh, [2]⟩]
      else if i = (1 : Fin 3) then [⟨.zero, m_sh, [2]⟩, ⟨.zero, m_sh, [0]⟩]
      else [⟨.zero, m_sh, [0]⟩, ⟨.zero, m_sh, [1]⟩]⟩
  set u : Fin 3 → ℝ := fun _ => u0
  set z_unif : Fin 3 → ℝ := fun _ => z_eq
  set rev : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
  have ht_eq : ∀ i : Fin 3, ol1Target g gL G u z_unif i = ol1Target g gL G u z_unif 0 := by
    intro i; fin_cases i <;>
      (unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd;
       simp [G, u, z_unif, TermSign.toReal])
  refine ⟨fun i j => by rw [ht_eq i, ht_eq j]; simp [z_unif], fun i => ?_⟩
  fin_cases i
  · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u, rev, TermSign.toReal]
    congr 2; ring
  · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u, rev, TermSign.toReal]
    congr 2; ring
  · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, u, rev, TermSign.toReal]
    congr 2; ring

/-- **R65_04 (Autonomous Directed Positive-Cone 4-Phase Ratchet Strictly Positive Chiral Handover Current — Layer A).**
    On the autonomous (`u = 0`) directed positive-cone 4-phase ratchet `OneLawHypergraph 4` (`i` carries
    self-latch `(+1, m_s, [i, i])`, forward handover `(+1, m_fwd, [i-1, i-1])`, and backward shunt erase
    `(0, m_er, [i+1])`), from Phase-0 state `z = ![z_act, 0, 0, 0]` (`tau < (g * m_fwd * z_act^2) / (gL + g * m_fwd * z_act^2)`),
    forward successor Phase `1` ignites (`0 < ol1Step ... 1`) while backward predecessor Phase `3` stays at
    **exact `0.0`** (`ol1Step ... 3 = 0`), yielding strictly positive chiral cycle current `0 < ol1Step ... 1 - ol1Step ... 3`! -/
theorem r65_directed_positive_cone_phase_ratchet_forward_chiral_current
    (m_s m_fwd m_er : ℕ) (g gL tau z_act : ℝ)
    (_hg : 0 < g) (_hgL : 0 < gL) (htau : 0 ≤ tau) (hzact : 0 < z_act)
    (hign : tau < (g * (m_fwd : ℝ) * z_act ^ 2) / (gL + g * (m_fwd : ℝ) * z_act ^ 2)) :
    let G : OneLawHypergraph 4 :=
      ⟨fun i =>
        if i = (0 : Fin 4) then [⟨.pos, m_s, [0, 0]⟩, ⟨.pos, m_fwd, [3, 3]⟩, ⟨.zero, m_er, [1]⟩]
        else if i = (1 : Fin 4) then [⟨.pos, m_s, [1, 1]⟩, ⟨.pos, m_fwd, [0, 0]⟩, ⟨.zero, m_er, [2]⟩]
        else if i = (2 : Fin 4) then [⟨.pos, m_s, [2, 2]⟩, ⟨.pos, m_fwd, [1, 1]⟩, ⟨.zero, m_er, [3]⟩]
        else [⟨.pos, m_s, [3, 3]⟩, ⟨.pos, m_fwd, [2, 2]⟩, ⟨.zero, m_er, [0]⟩]⟩
    let z : Fin 4 → ℝ := fun k => if k = 0 then z_act else 0
    let u0 : Fin 4 → ℝ := fun _ => 0
    0 < ol1Step g gL tau G u0 z 1 ∧
    ol1Step g gL tau G u0 z 3 = 0 ∧
    0 < ol1Step g gL tau G u0 z 1 - ol1Step g gL tau G u0 z 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun i =>
      if i = (0 : Fin 4) then [⟨.pos, m_s, [0, 0]⟩, ⟨.pos, m_fwd, [3, 3]⟩, ⟨.zero, m_er, [1]⟩]
      else if i = (1 : Fin 4) then [⟨.pos, m_s, [1, 1]⟩, ⟨.pos, m_fwd, [0, 0]⟩, ⟨.zero, m_er, [2]⟩]
      else if i = (2 : Fin 4) then [⟨.pos, m_s, [2, 2]⟩, ⟨.pos, m_fwd, [1, 1]⟩, ⟨.zero, m_er, [3]⟩]
      else [⟨.pos, m_s, [3, 3]⟩, ⟨.pos, m_fwd, [2, 2]⟩, ⟨.zero, m_er, [0]⟩]⟩
  set z : Fin 4 → ℝ := fun k => if k = 0 then z_act else 0
  set u0 : Fin 4 → ℝ := fun _ => 0
  have hz2 : 0 < z_act * z_act := mul_pos hzact hzact
  have ht1 : ol1Target g gL G u0 z 1 =
      (g * (m_fwd : ℝ) * z_act ^ 2) / (gL + g * (m_fwd : ℝ) * z_act ^ 2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, z, u0, TermSign.toReal, abs_of_pos hz2]
    ring
  have hs1 : 0 < ol1Step g gL tau G u0 z 1 := by
    unfold ol1Step shrinkTau; rw [ht1, if_pos hign]; linarith
  have hs3 : ol1Step g gL tau G u0 z 3 = 0 :=
    ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u0 z 3 rfl (fun e he hs => by
      have hinc3 : G.incoming 3 = [⟨.pos, m_s, [3, 3]⟩, ⟨.pos, m_fwd, [2, 2]⟩, ⟨.zero, m_er, [0]⟩] := rfl
      rw [hinc3] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h1 | h2 | h3
      · rw [h1]; exact ⟨3, by simp, by simp [z]⟩
      · rw [h2]; exact ⟨2, by simp, by simp [z]⟩
      · rw [h3] at hs; exact False.elim (hs rfl))
  exact ⟨hs1, hs3, by linarith⟩

/-- **R65_05 (Active Ratchet Transition Universal Kirchhoff Joule Heat Lower Bound on `OneLawHypergraph` — Layer A).**
    On ANY pure positive-cone `OneLawHypergraph N` (`e.sign ≠ .neg`, `0 ≤ u i`, `∀ j, 0 ≤ z j`, `0 ≤ g`,
    `0 < gL`, `0 ≤ tau`), with passive Kirchhoff conductances `G_pos = kirchhoffPosCond g G u z i`,
    `G_gnd = kirchhoffGndCond g gL G z i`, equilibrium node voltage `V_i = ol1Target g gL G u z i`, and
    static Joule dissipation `P_i = (1 - V_i)^2 * G_pos + V_i^2 * G_gnd`:
    1. **Exact Ground-Branch Power Identity:** `P_i = V_i * G_gnd`;
    2. **Universal Landauer/Joule Step Lower Bound:** `gL * ol1Step g gL tau G u z i ≤ gL * V_i` and `gL * V_i ≤ P_i`;
    3. **Thermodynamic Arrow-of-Time Cost:** `0 < ol1Step g gL tau G u z i → gL * tau < P_i ∧ 0 < P_i`. -/
theorem r65_active_ratchet_transition_universal_kirchhoff_joule_heat_lower_bound
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (i : Fin N)
    (hu : 0 ≤ u i) (hz : ∀ j : Fin N, 0 ≤ z j)
    (hpos : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    let G_pos := kirchhoffPosCond g G u z i
    let G_gnd := kirchhoffGndCond g gL G z i
    let V_i := ol1Target g gL G u z i
    let P_i := (1 - V_i) ^ 2 * G_pos + V_i ^ 2 * G_gnd
    P_i = V_i * G_gnd ∧
    gL * ol1Step g gL tau G u z i ≤ gL * V_i ∧
    gL * V_i ≤ P_i ∧
    (0 < ol1Step g gL tau G u z i → gL * tau < P_i ∧ 0 < P_i) := by
  dsimp only
  obtain ⟨_hGp_nn, _hGg_pos, hV_nn, _hV_lt1, hkcl_iff⟩ :=
    r36_passive_kirchhoff_divider_exact_ol1Target_equivalence G g gL hg hgL u z i hu hz hpos
  set G_pos := kirchhoffPosCond g G u z i
  set G_gnd := kirchhoffGndCond g gL G z i
  set V_i := ol1Target g gL G u z i
  have hkcl : G_pos * (1 - V_i) - G_gnd * V_i = 0 := (hkcl_iff V_i).2 rfl
  have hP_eq : (1 - V_i) ^ 2 * G_pos + V_i ^ 2 * G_gnd = V_i * G_gnd := by
    have h1 : (1 - V_i) * (G_pos * (1 - V_i) - G_gnd * V_i) = 0 := by rw [hkcl, mul_zero]
    linarith
  have hGg_ge_gL : gL ≤ G_gnd := by
    have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z :=
      fun e => List.prod_nonneg (fun x hx => by
        rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz j)
    have hsum_nn : 0 ≤ ((G.incoming i).map fun e =>
        if e.sign = TermSign.zero then (e.mult : ℝ) * e.evalProd z else 0).sum :=
      List.sum_nonneg (fun x hx => by
        rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (hprod_nn e)
        · exact le_rfl)
    dsimp only [G_gnd]; unfold kirchhoffGndCond
    nlinarith
  have hstep_le_V : ol1Step g gL tau G u z i ≤ V_i := by
    dsimp only [V_i]; unfold ol1Step shrinkTau
    split_ifs with h1 h2
    · linarith
    · linarith
    · exact hV_nn
  have hgLV_le_P : gL * V_i ≤ (1 - V_i) ^ 2 * G_pos + V_i ^ 2 * G_gnd := by
    rw [hP_eq]; nlinarith
  refine ⟨hP_eq, mul_le_mul_of_nonneg_left hstep_le_V hgL.le, hgLV_le_P, fun hact => ?_⟩
  have hV_gt_tau : tau < V_i := by
    dsimp only [V_i] at hact ⊢
    unfold ol1Step shrinkTau at hact
    split_ifs at hact with h1 h2
    · exact h1
    · linarith
    · exact False.elim ((lt_irrefl 0) hact)
  have hgt : gL * tau < (1 - V_i) ^ 2 * G_pos + V_i ^ 2 * G_gnd :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hV_gt_tau hgL) hgLV_le_P
  exact ⟨hgt, lt_of_le_of_lt (mul_nonneg hgL.le htau) hgt⟩

/-- **R65_06 (Zero-Joule-Power Perpetual Ratchet Impossibility & Exact `0.0 W` Dark Quiescence — Layer A).**
    On ANY pure positive-cone `OneLawHypergraph N` (`e.sign ≠ .neg`, `0 ≤ g`, `0 < gL`, `0 ≤ tau`):
    1. **Exact `0.0 W` Dark Standby:** At dark rest (`u = 0`, `z = 0`, every incoming edge having `1 ≤ e.factors.length`),
       total network Kirchhoff Joule dissipation vanishes identically (`∑_i P_i = 0`);
    2. **Perpetuum-Mobile Impossibility:** Conversely, for any non-negative `(u, z)` (`0 ≤ u i`, `0 ≤ z i`),
       zero network Kirchhoff Joule dissipation (`∑_i P_i = 0`) forces `ol1Target g gL G u z i = 0` and
       `ol1Step g gL tau G u z i = 0` across **EVERY coordinate `i : Fin N`**! -/
theorem r65_zero_joule_power_perpetual_ratchet_impossibility_and_dark_quiescence
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hpos : ∀ (i : Fin N), ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    let P_node : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ := fun u z i =>
      let V := ol1Target g gL G u z i
      (1 - V) ^ 2 * kirchhoffPosCond g G u z i + V ^ 2 * kirchhoffGndCond g gL G z i
    ((∀ (i : Fin N), ∀ e ∈ G.incoming i, e.factors ≠ []) →
      ∑ i : Fin N, P_node (fun _ => 0) (fun _ => 0) i = 0) ∧
    (∀ u z : Fin N → ℝ, (∀ i : Fin N, 0 ≤ u i) → (∀ i : Fin N, 0 ≤ z i) →
      ∑ i : Fin N, P_node u z i = 0 →
      ∀ i : Fin N, ol1Target g gL G u z i = 0 ∧ ol1Step g gL tau G u z i = 0) := by
  dsimp only
  refine ⟨fun hnonempty => ?_, fun u z hu hz hsum0 i => ?_⟩
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    have hev0 : ∀ e ∈ G.incoming i, e.evalProd (fun _ : Fin N => (0 : ℝ)) = 0 := by
      intro e he
      cases hf : e.factors with
      | nil => exact False.elim (hnonempty i e he hf)
      | cons j rest =>
        exact e.evalProd_eq_zero_of_mem _ (by rw [hf]; exact List.mem_cons_self) rfl
    have hGp0 : kirchhoffPosCond g G (fun _ => 0) (fun _ => 0) i = 0 := by
      unfold kirchhoffPosCond
      have hs0 : ((G.incoming i).map fun e =>
          if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd (fun _ => 0) else 0).sum = 0 :=
        List.sum_eq_zero (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
          split_ifs <;> simp [hev0 e he])
      rw [hs0]; ring
    have hV0 : ol1Target g gL G (fun _ => 0) (fun _ => 0) i = 0 := by
      unfold ol1Target OneLawHypergraph.signedSum
      have hs0 : ((G.incoming i).map fun e =>
          e.sign.toReal * (e.mult : ℝ) * e.evalProd (fun _ => 0)).sum = 0 :=
        List.sum_eq_zero (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
          rw [hev0 e he, mul_zero])
      rw [hs0]; simp
    rw [hGp0, hV0]; ring
  · have hP_nn : ∀ j : Fin N, 0 ≤ (1 - ol1Target g gL G u z j) ^ 2 * kirchhoffPosCond g G u z j +
        (ol1Target g gL G u z j) ^ 2 * kirchhoffGndCond g gL G z j := by
      intro j
      have hbd := r65_active_ratchet_transition_universal_kirchhoff_joule_heat_lower_bound
        G g gL tau hg hgL htau u z j (hu j) hz (hpos j)
      have hV_nn := (r36_passive_kirchhoff_divider_exact_ol1Target_equivalence
        G g gL hg hgL u z j (hu j) hz (hpos j)).2.2.1
      linarith [mul_nonneg hgL.le hV_nn, hbd.2.2.1]
    have hPi0 : (1 - ol1Target g gL G u z i) ^ 2 * kirchhoffPosCond g G u z i +
        (ol1Target g gL G u z i) ^ 2 * kirchhoffGndCond g gL G z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hP_nn j)).1 hsum0 i (Finset.mem_univ i)
    have hbd := r65_active_ratchet_transition_universal_kirchhoff_joule_heat_lower_bound
      G g gL tau hg hgL htau u z i (hu i) hz (hpos i)
    have hV_nn := (r36_passive_kirchhoff_divider_exact_ol1Target_equivalence
      G g gL hg hgL u z i (hu i) hz (hpos i)).2.2.1
    have hVi0 : ol1Target g gL G u z i = 0 := by
      have hle0 : gL * ol1Target g gL G u z i ≤ 0 := by linarith [hbd.2.2.1]
      have hge0 : 0 ≤ gL * ol1Target g gL G u z i := mul_nonneg hgL.le hV_nn
      exact (mul_eq_zero.1 (le_antisymm hle0 hge0)).resolve_left hgL.ne'
    refine ⟨hVi0, ?_⟩
    unfold ol1Step; rw [hVi0]; exact shrinkTau_zero htau

/-! ## §3. Rung 66: Huygens In-Phase Synchronization vs. Mutual Phase-Shunt Anti-Phase `M`-Slot TDMA -/

/-- All-to-all excitatory Huygens common-bus edges `(+1, m_sync, [j])` across `Fin M` (`R66_01`). -/
def r66_huygensPoolEdges (M m_sync : ℕ) : List (OneLawTerm M) :=
  (List.finRange M).map (fun j => ⟨.pos, m_sync, [j]⟩)

/-- **R66_01 (Huygens Excitatory Phase-Bridge Pairwise Lag Contraction & `1`-Step Lock on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph M` where each oscillator `i : Fin M` receives excess self-drive `(+1, d_self, [i])`
    plus symmetric Huygens pool `r66_huygensPoolEdges M m_sync` (`u = 0`, `∀ j, 0 ≤ z j`, `0 < g`, `0 < gL`,
    `S_tot = ((List.finRange M).map z).sum`):
    1. **Pairwise Lag Contraction Envelope:**
       `|ol1Target g gL G 0 z i - ol1Target g gL G 0 z k| ≤ ((g * gL * d_self) / (gL + g * m_sync * S_tot)^2) * |z i - z k|`;
    2. **Exact `1`-Step Zero-Lag Huygens Lock:** When `d_self = 0`, `ol1Target g gL G 0 z i = ol1Target g gL G 0 z k`
       and `ol1Step g gL tau G 0 z i = ol1Step g gL tau G 0 z k` identically (`0.0` lag in 1 tick!). -/
theorem r66_huygens_excitatory_bridge_pairwise_lag_contraction_and_one_step_lock
    (M d_self m_sync : ℕ) (g gL tau : ℝ) (z : Fin M → ℝ) (i k : Fin M)
    (hg : 0 < g) (hgL : 0 < gL) (hz : ∀ j : Fin M, 0 ≤ z j) :
    let G : OneLawHypergraph M :=
      ⟨fun a => ⟨.pos, d_self, [a]⟩ :: r66_huygensPoolEdges M m_sync⟩
    let u0 : Fin M → ℝ := fun _ => 0
    let S_tot : ℝ := ((List.finRange M).map z).sum
    |ol1Target g gL G u0 z i - ol1Target g gL G u0 z k| ≤
      ((g * gL * (d_self : ℝ)) / (gL + g * (m_sync : ℝ) * S_tot) ^ 2) * |z i - z k| ∧
    (d_self = 0 →
      ol1Target g gL G u0 z i = ol1Target g gL G u0 z k ∧
      ol1Step g gL tau G u0 z i = ol1Step g gL tau G u0 z k) := by
  have hpool : ∀ L : List (Fin M),
      ((L.map fun j => (⟨.pos, m_sync, [j]⟩ : OneLawTerm M)).map
        fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum =
        (m_sync : ℝ) * (L.map z).sum ∧
      ((L.map fun j => (⟨.pos, m_sync, [j]⟩ : OneLawTerm M)).map
        fun e => (e.mult : ℝ) * |e.evalProd z|).sum =
        (m_sync : ℝ) * (L.map z).sum := by
    intro L
    induction L with
    | nil => simp
    | cons j tl ih =>
      have hzj : 0 ≤ z j := hz j
      have hev : (⟨.pos, m_sync, [j]⟩ : OneLawTerm M).evalProd z = z j := by
        simp [OneLawTerm.evalProd]
      simp only [List.map_cons, List.sum_cons]
      rw [ih.1, ih.2, hev, show TermSign.pos.toReal = 1 from rfl, abs_of_nonneg hzj]
      exact ⟨by ring, by ring⟩
  dsimp only
  set G : OneLawHypergraph M := ⟨fun a => ⟨.pos, d_self, [a]⟩ :: r66_huygensPoolEdges M m_sync⟩
  set u0 : Fin M → ℝ := fun _ => 0
  set S_tot : ℝ := ((List.finRange M).map z).sum
  have hStot_nn : 0 ≤ S_tot := List.sum_nonneg (fun x hx => by
    rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz j)
  have htarg_val : ∀ a : Fin M, ol1Target g gL G u0 z a =
      (g * ((d_self : ℝ) * z a + (m_sync : ℝ) * S_tot)) /
        (gL + g * ((d_self : ℝ) * z a + (m_sync : ℝ) * S_tot)) := by
    intro a
    obtain ⟨hpS, hpD⟩ := hpool (List.finRange M)
    have hza : 0 ≤ z a := hz a
    have heva : (⟨.pos, d_self, [a]⟩ : OneLawTerm M).evalProd z = z a := by
      simp [OneLawTerm.evalProd]
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [G, r66_huygensPoolEdges, u0, abs_zero, zero_add, add_zero, List.map_cons, List.sum_cons]
    rw [hpS, hpD, heva, show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_nonneg hza]
  set di := gL + g * ((d_self : ℝ) * z i + (m_sync : ℝ) * S_tot)
  set dk := gL + g * ((d_self : ℝ) * z k + (m_sync : ℝ) * S_tot)
  set d0 := gL + g * (m_sync : ℝ) * S_tot
  have hd0_pos : 0 < d0 := by
    dsimp only [d0]
    have hgmS : 0 ≤ g * (m_sync : ℝ) * S_tot :=
      mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) hStot_nn
    linarith
  have hdi_ge : d0 ≤ di := by
    dsimp only [d0, di]
    have : 0 ≤ g * ((d_self : ℝ) * z i) :=
      mul_nonneg hg.le (mul_nonneg (Nat.cast_nonneg _) (hz i))
    linarith
  have hdk_ge : d0 ≤ dk := by
    dsimp only [d0, dk]
    have : 0 ≤ g * ((d_self : ℝ) * z k) :=
      mul_nonneg hg.le (mul_nonneg (Nat.cast_nonneg _) (hz k))
    linarith
  have hdi_pos : 0 < di := lt_of_lt_of_le hd0_pos hdi_ge
  have hdk_pos : 0 < dk := lt_of_lt_of_le hd0_pos hdk_ge
  have hdiff : ol1Target g gL G u0 z i - ol1Target g gL G u0 z k =
      ((g * gL * (d_self : ℝ)) / (di * dk)) * (z i - z k) := by
    rw [htarg_val i, htarg_val k]
    change (g * ((d_self : ℝ) * z i + (m_sync : ℝ) * S_tot)) / di -
        (g * ((d_self : ℝ) * z k + (m_sync : ℝ) * S_tot)) / dk =
      ((g * gL * (d_self : ℝ)) / (di * dk)) * (z i - z k)
    have hdi_ne : di ≠ 0 := hdi_pos.ne'
    have hdk_ne : dk ≠ 0 := hdk_pos.ne'
    field_simp [hdi_ne, hdk_ne]
    dsimp only [di, dk]
    ring
  have hnum_nn : 0 ≤ g * gL * (d_self : ℝ) :=
    mul_nonneg (mul_nonneg hg.le hgL.le) (Nat.cast_nonneg _)
  refine ⟨?_, fun hd0_eq => ?_⟩
  · rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hnum_nn (mul_pos hdi_pos hdk_pos).le)]
    have hden_ge : d0 ^ 2 ≤ di * dk := by
      rw [sq]; exact mul_le_mul hdi_ge hdk_ge hd0_pos.le hdi_pos.le
    have hcoef_le : (g * gL * (d_self : ℝ)) / (di * dk) ≤ (g * gL * (d_self : ℝ)) / d0 ^ 2 :=
      div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hd0_pos) hden_ge
    exact mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
  · have ht_eq : ol1Target g gL G u0 z i = ol1Target g gL G u0 z k := by
      have : ol1Target g gL G u0 z i - ol1Target g gL G u0 z k = 0 := by
        rw [hdiff, hd0_eq]; simp
      linarith
    exact ⟨ht_eq, by unfold ol1Step; rw [ht_eq]⟩

/-- **R66_02 (Convex Diffusive Huygens Oscillator Array Mean Conservation & Exponential Lag Contraction — Layer C).**
    For `M ≥ 1` phase oscillators coupled via symmetric Huygens mean-field step
    `θ' i = (1 - κ) * θ i + κ * ((∑_j θ j) / M)` (`0 ≤ κ ≤ 1`):
    1. Exact Mean Phase Conservation: `(∑_i θ' i) / M = (∑_i θ i) / M`;
    2. Exact Pairwise Lag Contraction: `θ' i - θ' k = (1 - κ) * (θ i - θ k)` and `|θ' i - θ' k| = (1 - κ) * |θ i - θ k|`. -/
theorem r66_convex_diffusive_huygens_array_mean_conservation_and_diameter_decay
    {M : ℕ} (hM : 1 ≤ M) (kappa : ℝ) (theta : Fin M → ℝ)
    (_hkap0 : 0 ≤ kappa) (hkap1 : kappa ≤ 1) :
    let mean : (Fin M → ℝ) → ℝ := fun th => (∑ j : Fin M, th j) / (M : ℝ)
    let theta' : Fin M → ℝ := fun i => (1 - kappa) * theta i + kappa * mean theta
    mean theta' = mean theta ∧
    ∀ i k : Fin M,
      theta' i - theta' k = (1 - kappa) * (theta i - theta k) ∧
      |theta' i - theta' k| = (1 - kappa) * |theta i - theta k| := by
  dsimp only
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  refine ⟨?_, fun i k => ?_⟩
  · have hsum : (∑ a : Fin M, ((1 - kappa) * theta a + kappa * ((∑ j : Fin M, theta j) / (M : ℝ)))) =
        ∑ a : Fin M, theta a := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
      ring
    rw [hsum]
  · have hsub : ((1 - kappa) * theta i + kappa * ((∑ j : Fin M, theta j) / (M : ℝ))) -
        ((1 - kappa) * theta k + kappa * ((∑ j : Fin M, theta j) / (M : ℝ))) =
        (1 - kappa) * (theta i - theta k) := by ring
    refine ⟨hsub, ?_⟩
    rw [hsub, abs_mul, abs_of_nonneg (by linarith)]

/-- **R66_03 (Mutual Phase-Shunt TDMA Shared-Bus Zero-Collision `≤ 1`-of-`M` Invariant on `OneLawHypergraph` — Layer A).**
    On an `M`-oscillator shared-bus TDMA `OneLawHypergraph N` where every distinct pair `m1 ≠ m2` projects
    quadratic mutual denominator shunt `⟨.zero, m_sh, [bus m1, bus m1]⟩ ∈ G.incoming (bus m2)` (`0 ≤ g`,
    `0 ≤ tau`, `0 < z_bus`, `0 ≤ E_max`, `u (bus m) + g * G.signedSum z (bus m) ≤ E_max`, and
    `E_max / z_bus - gL < g * m_sh * z_bus^2`), **at most ONE oscillator can occupy the bus above `z_bus`**
    at any fixed point `ol1Step g gL tau G u z = z` (`0` simultaneous shared-bus collisions across all `M`)! -/
theorem r66_mutual_phaseshunt_tdma_shared_bus_zero_collision_invariant
    {M N : ℕ} (G : OneLawHypergraph N) (bus : Fin M → Fin N) (m_sh : ℕ)
    (g gL tau E_max z_bus : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (htau : 0 ≤ tau) (hzbus : 0 < z_bus) (hE : 0 ≤ E_max)
    (hmut : ∀ m1 m2 : Fin M, m1 ≠ m2 →
      (⟨.zero, m_sh, [bus m1, bus m1]⟩ : OneLawTerm N) ∈ G.incoming (bus m2))
    (hdrive : ∀ m : Fin M, u (bus m) + g * G.signedSum z (bus m) ≤ E_max)
    (hwall : E_max / z_bus - gL < g * (m_sh : ℝ) * z_bus ^ 2) :
    (∀ m1 m2 : Fin M, m1 ≠ m2 → z_bus ≤ z (bus m1) → ol1Step g gL tau G u z (bus m2) < z_bus) ∧
    (ol1Step g gL tau G u z = z →
      ∀ m1 m2 : Fin M, z_bus ≤ z (bus m1) → z_bus ≤ z (bus m2) → m1 = m2) := by
  have hpair : ∀ m1 m2 : Fin M, m1 ≠ m2 → z_bus ≤ z (bus m1) →
      ol1Step g gL tau G u z (bus m2) < z_bus := by
    intro m1 m2 hne hm1
    have hm1_nn : 0 ≤ z (bus m1) := le_trans hzbus.le hm1
    have hD_ge : (m_sh : ℝ) * z_bus ^ 2 ≤ G.denomSum z (bus m2) := by
      unfold OneLawHypergraph.denomSum
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem (hmut m1 m2 hne)
      rw [hl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hnn1 : 0 ≤ (l1.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hnn2 : 0 ≤ (l2.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hev : (⟨.zero, m_sh, [bus m1, bus m1]⟩ : OneLawTerm N).evalProd z = z (bus m1) * z (bus m1) := by
        simp [OneLawTerm.evalProd]
      rw [hev, abs_of_nonneg (mul_nonneg hm1_nn hm1_nn)]
      have hsq : z_bus ^ 2 ≤ z (bus m1) * z (bus m1) := by nlinarith
      have hm_le : (m_sh : ℝ) * z_bus ^ 2 ≤ (m_sh : ℝ) * (z (bus m1) * z (bus m1)) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m_sh)
      linarith
    have hden_gt : E_max / z_bus < gL + |u (bus m2)| + g * G.denomSum z (bus m2) := by
      have habs : 0 ≤ |u (bus m2)| := abs_nonneg _
      have hgD : g * ((m_sh : ℝ) * z_bus ^ 2) ≤ g * G.denomSum z (bus m2) :=
        mul_le_mul_of_nonneg_left hD_ge hg
      linarith
    have hden_pos : 0 < gL + |u (bus m2)| + g * G.denomSum z (bus m2) :=
      lt_of_le_of_lt (div_nonneg hE hzbus.le) hden_gt
    have htarg_lt : ol1Target g gL G u z (bus m2) < z_bus := by
      unfold ol1Target
      rw [div_lt_iff₀ hden_pos]
      have hmul : E_max < z_bus * (gL + |u (bus m2)| + g * G.denomSum z (bus m2)) := by
        have := (div_lt_iff₀ hzbus).1 hden_gt
        linarith
      linarith [hdrive m2]
    unfold ol1Step shrinkTau
    split_ifs with h1 h2
    · linarith
    · linarith
    · exact hzbus
  refine ⟨hpair, fun hfp m1 m2 h1 h2 => ?_⟩
  by_contra hne
  have hlt := hpair m1 m2 hne h1
  have heq2 : ol1Step g gL tau G u z (bus m2) = z (bus m2) := congrFun hfp (bus m2)
  linarith

/-- **R66_04 (Trailing Phase-Advance Erase Shunt Automatic Slot Release on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph N`, once active TDMA slot valve `bus0` (`u bus0 = 0`, `0 ≤ g, 0 < gL, 0 < tau`)
    charges its successor advance relay `ack1` (`0 ≤ z ack1`) above the self-release threshold
    `g * m_exc * (z p0)^2 / tau - gL ≤ g * m_er * (z ack1)^2` (with incoming list
    `⟨.pos, m_exc, [p0, p0]⟩ :: ⟨.zero, m_er, [ack1, ack1]⟩ :: rivalShunts`, where all `rivalShunts` have
    `e.sign = .zero`), `ol1Step g gL tau G u z bus0 = 0` (**automatic slot release to `0.0`**)! -/
theorem r66_self_advance_erase_shunt_slot_release_prevents_bus_monopolization
    {N : ℕ} (G : OneLawHypergraph N) (rivalShunts : List (OneLawTerm N))
    (m_exc m_er : ℕ) (g gL tau : ℝ) (u z : Fin N → ℝ) (p0 ack1 bus0 : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 < tau)
    (hu : u bus0 = 0)
    (hinc : G.incoming bus0 = ⟨.pos, m_exc, [p0, p0]⟩ :: ⟨.zero, m_er, [ack1, ack1]⟩ :: rivalShunts)
    (hriv : ∀ e ∈ rivalShunts, e.sign = TermSign.zero)
    (hrel : g * (m_exc : ℝ) * (z p0) ^ 2 / tau - gL ≤ g * (m_er : ℝ) * (z ack1) ^ 2) :
    ol1Step g gL tau G u z bus0 = 0 := by
  have hriv_S0 : (rivalShunts.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      rw [hriv e he, show TermSign.zero.toReal = 0 from rfl]; ring)
  have hriv_Dnn : 0 ≤ (rivalShunts.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
    List.sum_nonneg (fun x hx => by
      rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
      exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hS : G.signedSum z bus0 = (m_exc : ℝ) * (z p0) ^ 2 := by
    unfold OneLawHypergraph.signedSum
    rw [hinc]
    simp only [List.map_cons, List.sum_cons]
    rw [hriv_S0, show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl]
    dsimp [OneLawTerm.evalProd]
    ring
  have hD : (m_exc : ℝ) * (z p0) ^ 2 + (m_er : ℝ) * (z ack1) ^ 2 ≤ G.denomSum z bus0 := by
    unfold OneLawHypergraph.denomSum
    rw [hinc]
    simp only [List.map_cons, List.sum_cons]
    have hev_p0 : (⟨.pos, m_exc, [p0, p0]⟩ : OneLawTerm N).evalProd z = z p0 * z p0 := by
      simp [OneLawTerm.evalProd]
    have hev_a1 : (⟨.zero, m_er, [ack1, ack1]⟩ : OneLawTerm N).evalProd z = z ack1 * z ack1 := by
      simp [OneLawTerm.evalProd]
    have hp2 : |z p0 * z p0| = (z p0) ^ 2 := by rw [← sq, abs_of_nonneg (sq_nonneg _)]
    have ha2 : |z ack1 * z ack1| = (z ack1) ^ 2 := by rw [← sq, abs_of_nonneg (sq_nonneg _)]
    rw [hev_p0, hev_a1, hp2, ha2]
    linarith
  have hden_ge : gL + g * ((m_exc : ℝ) * (z p0) ^ 2 + (m_er : ℝ) * (z ack1) ^ 2) ≤
      gL + |u bus0| + g * G.denomSum z bus0 := by
    rw [hu, abs_zero, add_zero]
    have := mul_le_mul_of_nonneg_left hD hg
    linarith
  have hden_pos : 0 < gL + |u bus0| + g * G.denomSum z bus0 :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hden0_pos : 0 < gL + |0| + g * G.denomSum z bus0 := by
    simpa [hu] using hden_pos
  have ht_nn : 0 ≤ ol1Target g gL G u z bus0 := by
    unfold ol1Target; rw [hu, zero_add, hS]; exact div_nonneg (by positivity) hden0_pos.le
  have ht_le_tau : ol1Target g gL G u z bus0 ≤ tau := by
    unfold ol1Target
    rw [div_le_iff₀ hden_pos, hu, zero_add, hS]
    have hrel' : (g * (m_exc : ℝ) * (z p0) ^ 2) / tau ≤ gL + g * (m_er : ℝ) * (z ack1) ^ 2 := by
      linarith
    have h1 : g * (m_exc : ℝ) * (z p0) ^ 2 ≤ (gL + g * (m_er : ℝ) * (z ack1) ^ 2) * tau :=
      (div_le_iff₀ htau).1 hrel'
    have h2 : tau * (gL + g * ((m_exc : ℝ) * (z p0) ^ 2 + (m_er : ℝ) * (z ack1) ^ 2)) ≤
        tau * (gL + |0| + g * G.denomSum z bus0) := by
      rw [← hu]
      exact mul_le_mul_of_nonneg_left hden_ge htau.le
    have h3 : 0 ≤ tau * (g * ((m_exc : ℝ) * (z p0) ^ 2)) := by positivity
    have h4 : g * ((m_exc : ℝ) * (z p0) ^ 2) = g * (m_exc : ℝ) * (z p0) ^ 2 := by ring
    have h5 : (gL + g * (m_er : ℝ) * (z ack1) ^ 2) * tau + tau * (g * ((m_exc : ℝ) * (z p0) ^ 2)) =
        tau * (gL + g * ((m_exc : ℝ) * (z p0) ^ 2 + (m_er : ℝ) * (z ack1) ^ 2)) := by ring
    linarith
  unfold ol1Step shrinkTau
  rw [if_neg (not_lt.2 ht_le_tau), if_neg (by linarith)]

/-- **R66_05 (Anti-Phase `M`-Slot TDMA Schedule Zero-Collision, Full Coverage & Exact `1`-Slot Fairness — Layer C).**
    For any `M ≥ 1` and anti-phase `M`-slot TDMA schedule `active t m := (t % M = m.1)`:
    1. **Zero Simultaneous Bus Collisions:** `∀ t m1 m2, active t m1 → active t m2 → m1 = m2`;
    2. **100% Slot Coverage (`1` transmitter per tick):** `∀ t, ∃ m : Fin M, active t m`;
    3. **Exact Equal-Duty Frame Fairness:** In every `M`-tick frame `[k * M, k * M + M)`, every oscillator
       `m : Fin M` owns **uniquely one** transmission slot (`((Finset.range M).filter (fun s => (k * M + s) % M = m.1)).card = 1`). -/
theorem r66_antiphase_m_slot_tdma_schedule_zero_collision_and_exact_fairness
    (M : ℕ) (hM : 1 ≤ M) :
    let active : ℕ → Fin M → Prop := fun t m => t % M = m.1
    (∀ (t : ℕ) (m1 m2 : Fin M), active t m1 → active t m2 → m1 = m2) ∧
    (∀ t : ℕ, ∃ m : Fin M, active t m) ∧
    (∀ (k : ℕ) (m : Fin M),
      ((Finset.range M).filter fun s => (k * M + s) % M = m.1).card = 1) := by
  dsimp only
  have hM_pos : 0 < M := by omega
  refine ⟨fun t m1 m2 h1 h2 => Fin.ext (h1.symm.trans h2),
    fun t => ⟨⟨t % M, Nat.mod_lt t hM_pos⟩, rfl⟩,
    fun k m => ?_⟩
  have hset : ((Finset.range M).filter fun s => (k * M + s) % M = m.1) = {m.1} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hsM, hmod⟩
      rw [Nat.mul_comm k M, Nat.mul_add_mod, Nat.mod_eq_of_lt hsM] at hmod
      exact hmod
    · rintro rfl
      refine ⟨m.2, ?_⟩
      rw [Nat.mul_comm k M, Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]
  rw [hset, Finset.card_singleton]

/-- **R66_06 (Unshunted Shared-Bus Simultaneous Multi-Oscillator Burst Collision Converse on `OneLawHypergraph` — Layer A).**
    Conversely, on an unshunted shared-bus `OneLawHypergraph N` where two distinct transmitters `tx1 ≠ tx2`
    lack mutual phase-shunts (`G.incoming tx1 = [⟨.pos, m_s, [tx1, tx1]⟩]`,
    `G.incoming tx2 = [⟨.pos, m_s, [tx2, tx2]⟩]`, `u tx1 = u tx2 = 0`, `0 ≤ g, 0 < gL, 0 ≤ tau`),
    any co-aligned state `z_bus ≤ z tx1, z_bus ≤ z tx2` above self-sustaining floor `z_bus > 0`
    (`z_bus ≤ shrinkTau tau ((g * m_s * z_bus^2) / (gL + g * m_s * z_bus^2))`) drives **simultaneous dual
    bus transmission `z_bus ≤ ol1Step ... tx1 ∧ z_bus ≤ ol1Step ... tx2`** (shared-bus collision!). -/
theorem r66_unshunted_shared_bus_simultaneous_burst_collision_converse
    {N : ℕ} (G : OneLawHypergraph N) (m_s : ℕ)
    (g gL tau z_bus : ℝ) (u z : Fin N → ℝ) (tx1 tx2 : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (_htau : 0 ≤ tau) (hzbus : 0 < z_bus) (_hne : tx1 ≠ tx2)
    (hu1 : u tx1 = 0) (hu2 : u tx2 = 0)
    (hinc1 : G.incoming tx1 = [⟨.pos, m_s, [tx1, tx1]⟩])
    (hinc2 : G.incoming tx2 = [⟨.pos, m_s, [tx2, tx2]⟩])
    (hsustain : z_bus ≤ shrinkTau tau ((g * (m_s : ℝ) * z_bus ^ 2) / (gL + g * (m_s : ℝ) * z_bus ^ 2)))
    (hz1 : z_bus ≤ z tx1) (hz2 : z_bus ≤ z tx2) :
    z_bus ≤ ol1Step g gL tau G u z tx1 ∧ z_bus ≤ ol1Step g gL tau G u z tx2 := by
  have hsingle : ∀ (tx : Fin N), u tx = 0 →
      G.incoming tx = [⟨.pos, m_s, [tx, tx]⟩] → z_bus ≤ z tx →
      z_bus ≤ ol1Step g gL tau G u z tx := by
    intro tx hutx hinc hzt
    have hzt_nn : 0 ≤ z tx := le_trans hzbus.le hzt
    have htarg : ol1Target g gL G u z tx =
        (g * ((m_s : ℝ) * (z tx) ^ 2)) / (gL + g * ((m_s : ℝ) * (z tx) ^ 2)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hinc, hutx, abs_zero]
      simp [TermSign.toReal, abs_of_nonneg (mul_nonneg hzt_nn hzt_nn)]
      ring
    have hd1 : 0 < gL + g * (m_s : ℝ) * z_bus ^ 2 := by positivity
    have hd2 : 0 < gL + g * ((m_s : ℝ) * (z tx) ^ 2) := by positivity
    have ht_ge : (g * (m_s : ℝ) * z_bus ^ 2) / (gL + g * (m_s : ℝ) * z_bus ^ 2) ≤
        ol1Target g gL G u z tx := by
      rw [htarg, div_le_div_iff₀ hd1 hd2]
      have hsq : z_bus ^ 2 ≤ (z tx) ^ 2 := by nlinarith
      have hmsq : g * ((m_s : ℝ) * z_bus ^ 2) ≤ g * ((m_s : ℝ) * (z tx) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m_s)) hg
      nlinarith
    have hsh_mono : ∀ x y : ℝ, x ≤ y → shrinkTau tau x ≤ shrinkTau tau y := by
      intro x y hxy; unfold shrinkTau; split_ifs <;> linarith
    exact hsustain.trans (hsh_mono _ _ ht_ge)
  exact ⟨hsingle tx1 hu1 hinc1 hz1, hsingle tx2 hu2 hinc2 hz2⟩

/-! ## §4. Rung 67: Positive-Cone `Order-3` Explaining-Away Compressed Sensing / Non-Negative Sparse Recovery -/

/-- **R67_01 (`Order-3` Overlap-`≤ 1` Compressed-Sensing Exact `2`-Sparse Zero-Ghost Support Recovery — Layer A).**
    Let `D` dictionary atoms each touch `3` distinct measurements `measTriple k = (p1, p2, p3)` (`|{p1,p2,p3}| = 3`)
    with pairwise coherence overlap `≤ 1` (`∀ k ≠ j, |measSet k ∩ measSet j| ≤ 1`, e.g. underdetermined
    `AG(2, 3)` with `P = 9 < 12 = D`). On `OneLawHypergraph N` where detector `out k` has
    `[⟨.pos, m_cs, [p1, p2, p3]⟩]` (`u = 0`, `tau < (g * m_cs * y_min^3) / (gL + g * m_cs * y_min^3)`),
    for ANY `≤ 2`-sparse active support `S` (`S.card ≤ 2`):
    1. **Zero Ghost False-Support Activations:** Every inactive atom `k ∉ S` outputs `ol1Step ... (out k) = 0`;
    2. **Complete True-Support Ignition:** Every active atom `j ∈ S` (`z p ≥ y_min > 0` on `measSet j`) outputs `0 < ol1Step ... (out j)`. -/
theorem r67_order3_low_overlap_compressed_sensing_exact_2sparse_zero_ghost_support
    {D N : ℕ} (G : OneLawHypergraph N)
    (p1 p2 p3 out : Fin D → Fin N) (S : Finset (Fin D)) (m_cs : ℕ)
    (g gL tau y_min : ℝ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hymin : 0 < y_min)
    (hcard3 : ∀ k : Fin D, ({p1 k, p2 k, p3 k} : Finset (Fin N)).card = 3)
    (hoverlap : ∀ k j : Fin D, k ≠ j →
      (({p1 k, p2 k, p3 k} : Finset (Fin N)) ∩ {p1 j, p2 j, p3 j}).card ≤ 1)
    (hS_le2 : S.card ≤ 2)
    (hinc : ∀ k : Fin D, G.incoming (out k) = [⟨.pos, m_cs, [p1 k, p2 k, p3 k]⟩])
    (hu : ∀ k : Fin D, u (out k) = 0)
    (hz_zero : ∀ p : Fin N, (∀ j ∈ S, p ∉ ({p1 j, p2 j, p3 j} : Finset (Fin N))) → z p = 0)
    (hz_act : ∀ j ∈ S, ∀ p ∈ ({p1 j, p2 j, p3 j} : Finset (Fin N)), y_min ≤ z p)
    (hign : tau < (g * (m_cs : ℝ) * y_min ^ 3) / (gL + g * (m_cs : ℝ) * y_min ^ 3)) :
    (∀ k : Fin D, k ∉ S → ol1Step g gL tau G u z (out k) = 0) ∧
    (∀ j ∈ S, 0 < ol1Step g gL tau G u z (out j)) := by
  set measSet : Fin D → Finset (Fin N) := fun k => {p1 k, p2 k, p3 k}
  refine ⟨fun k hk_not => ?_, fun j hj_in => ?_⟩
  · have hcov_le2 : (measSet k ∩ S.biUnion measSet).card ≤ 2 := by
      rw [Finset.inter_biUnion]
      calc (S.biUnion fun j => measSet k ∩ measSet j).card
          ≤ ∑ j ∈ S, (measSet k ∩ measSet j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum (fun j hj =>
            hoverlap k j (fun hEq => hk_not (hEq ▸ hj)))
        _ = S.card := by simp
        _ ≤ 2 := hS_le2
    have hnot_sub : ¬ (measSet k ⊆ S.biUnion measSet) := by
      intro hsub
      have h3 := hcard3 k
      have hle := Finset.card_le_card hsub
      have heq_inter : measSet k ∩ S.biUnion measSet = measSet k := Finset.inter_eq_left.2 hsub
      rw [heq_inter] at hcov_le2
      dsimp only [measSet] at hcov_le2
      omega
    obtain ⟨p0, hp0_in, hp0_not⟩ := Finset.not_subset.1 hnot_sub
    have hzp0 : z p0 = 0 := hz_zero p0 (fun j hj hpj =>
      hp0_not (Finset.mem_biUnion.2 ⟨j, hj, hpj⟩))
    have hp0_fac : p0 ∈ [p1 k, p2 k, p3 k] := by
      dsimp only [measSet] at hp0_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp0_in
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hp0_in
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z (out k) (hu k) (fun e he _hs => by
      rw [hinc k] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ⟨p0, hp0_fac, hzp0⟩)
  · have hp1_ge : y_min ≤ z (p1 j) := hz_act j hj_in (p1 j) (by simp)
    have hp2_ge : y_min ≤ z (p2 j) := hz_act j hj_in (p2 j) (by simp)
    have hp3_ge : y_min ≤ z (p3 j) := hz_act j hj_in (p3 j) (by simp)
    have hp1_pos : 0 < z (p1 j) := lt_of_lt_of_le hymin hp1_ge
    have hp2_pos : 0 < z (p2 j) := lt_of_lt_of_le hymin hp2_ge
    have hp3_pos : 0 < z (p3 j) := lt_of_lt_of_le hymin hp3_ge
    have hprod_pos : 0 < z (p1 j) * (z (p2 j) * z (p3 j)) := mul_pos hp1_pos (mul_pos hp2_pos hp3_pos)
    have hprod_ge : y_min ^ 3 ≤ z (p1 j) * (z (p2 j) * z (p3 j)) := by
      have h23 : y_min * y_min ≤ z (p2 j) * z (p3 j) := mul_le_mul hp2_ge hp3_ge hymin.le hp2_pos.le
      calc y_min ^ 3 = y_min * (y_min * y_min) := by ring
        _ ≤ z (p1 j) * (z (p2 j) * z (p3 j)) := mul_le_mul hp1_ge h23 (by positivity) hp1_pos.le
    have htarg : ol1Target g gL G u z (out j) =
        (g * ((m_cs : ℝ) * (z (p1 j) * (z (p2 j) * z (p3 j))))) /
          (gL + g * ((m_cs : ℝ) * (z (p1 j) * (z (p2 j) * z (p3 j))))) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hinc j, hu j, abs_zero]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
        List.sum_nil, mul_one, add_zero, zero_add, abs_of_pos hprod_pos]
      rw [show TermSign.pos.toReal = 1 from rfl, one_mul]
    have hd1 : 0 < gL + g * (m_cs : ℝ) * y_min ^ 3 := by positivity
    have hd2 : 0 < gL + g * ((m_cs : ℝ) * (z (p1 j) * (z (p2 j) * z (p3 j)))) := by positivity
    have ht_ge : (g * (m_cs : ℝ) * y_min ^ 3) / (gL + g * (m_cs : ℝ) * y_min ^ 3) ≤
        ol1Target g gL G u z (out j) := by
      rw [htarg, div_le_div_iff₀ hd1 hd2]
      have hm_le : g * ((m_cs : ℝ) * y_min ^ 3) ≤ g * ((m_cs : ℝ) * (z (p1 j) * (z (p2 j) * z (p3 j)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg m_cs)) hg.le
      nlinarith
    have hgt_tau : tau < ol1Target g gL G u z (out j) := lt_of_lt_of_le hign ht_ge
    unfold ol1Step shrinkTau
    rw [if_pos hgt_tau]
    linarith

/-- **R67_02 (Divisive Explaining-Away Shunt Widens `shrinkTau` Ghost-Suppression Dead-Zone `iff` — Layer A).**
    On `OneLawHypergraph N`, for an off-support atom `ghost` (`u ghost = 0`, `0 < g, 0 < gL, 0 < tau < 1`)
    receiving positive coherence leak `(+1, m_leak, [corr])` and divisive explaining-away competitor shunt
    `(0, m_ea, [win])` (`0 ≤ z corr`, `0 ≤ z win`):
    1. **Exact Zero-Ghost `iff`:** `ol1Step g gL tau G u z ghost = 0 ↔ g * m_leak * z corr ≤ (tau / (1 - tau)) * (gL + g * m_ea * z win)`;
    2. **Strict Explaining-Away Margin Gain:** Whenever `1 ≤ m_ea` and `0 < z win`, the zero-ghost leak
       tolerance strictly exceeds the unshunted dead-zone `(tau / (1 - tau)) * gL`! -/
theorem r67_divisive_explaining_away_shunt_widens_ghost_suppression_deadzone_iff
    {N : ℕ} (G : OneLawHypergraph N) (m_leak m_ea : ℕ)
    (g gL tau : ℝ) (u z : Fin N → ℝ) (corr win ghost : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hu : u ghost = 0)
    (hinc : G.incoming ghost = [⟨.pos, m_leak, [corr]⟩, ⟨.zero, m_ea, [win]⟩])
    (hcorr : 0 ≤ z corr) (hwin : 0 ≤ z win) :
    (ol1Step g gL tau G u z ghost = 0 ↔
      g * (m_leak : ℝ) * z corr ≤ (tau / (1 - tau)) * (gL + g * (m_ea : ℝ) * z win)) ∧
    (1 ≤ m_ea → 0 < z win →
      (tau / (1 - tau)) * gL < (tau / (1 - tau)) * (gL + g * (m_ea : ℝ) * z win)) := by
  have h1mt : 0 < 1 - tau := by linarith
  have htarg : ol1Target g gL G u z ghost =
      (g * (m_leak : ℝ) * z corr) / (gL + g * ((m_leak : ℝ) * z corr + (m_ea : ℝ) * z win)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hinc, hu, abs_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil, mul_one, add_zero, zero_add, abs_of_nonneg hcorr, abs_of_nonneg hwin]
    rw [show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl]
    ring
  have hden : 0 < gL + g * ((m_leak : ℝ) * z corr + (m_ea : ℝ) * z win) := by positivity
  have ht_nn : 0 ≤ ol1Target g gL G u z ghost := by rw [htarg]; positivity
  refine ⟨?_, fun hmea hwin_pos => ?_⟩
  · constructor
    · intro h0
      have hle_tau : ol1Target g gL G u z ghost ≤ tau := by
        unfold ol1Step shrinkTau at h0
        split_ifs at h0 with h1 h2
        · linarith
        · linarith
        · exact not_lt.1 h1
      rw [htarg, div_le_iff₀ hden] at hle_tau
      have hmul : (1 - tau) * (g * (m_leak : ℝ) * z corr) ≤ tau * (gL + g * (m_ea : ℝ) * z win) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mt]
      linarith
    · intro hbound
      have hmul : (1 - tau) * (g * (m_leak : ℝ) * z corr) ≤ tau * (gL + g * (m_ea : ℝ) * z win) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mt] at hbound
        linarith
      have hle_tau : ol1Target g gL G u z ghost ≤ tau := by
        rw [htarg, div_le_iff₀ hden]
        linarith
      unfold ol1Step shrinkTau
      rw [if_neg (not_lt.2 hle_tau), if_neg (by linarith)]
  · have hmea_pos : (0 : ℝ) < (m_ea : ℝ) := Nat.cast_pos.2 (by omega)
    have hextra : 0 < g * (m_ea : ℝ) * z win := by positivity
    have hrat_pos : 0 < tau / (1 - tau) := div_pos htau0 h1mt
    nlinarith

/-- **R67_03 (Donoho–Elad Mutual-Coherence `(2s - 1) μ < 1` Compressed-Sensing Exact Uniqueness — Layer C).**
    Let `Phi : Fin P → Fin D → ℝ` have unit-`ℓ₂` columns (`∑_p (Phi p j)^2 = 1`) and mutual coherence `0 ≤ mu`
    (`∀ j ≠ k, |∑_p Phi p j * Phi p k| ≤ mu`). If `x1, x2 : Fin D → ℝ` yield identical measurements
    `Phi x1 = Phi x2` and differ on at most `K_supp` coordinates (`1 ≤ K_supp`, e.g. `K_supp = 2 * s` for
    `s`-sparse signals) with `((K_supp : ℝ) - 1) * mu < 1`, then **`x1 = x2` identically**! -/
theorem r67_mutual_coherence_sparse_compressed_sensing_exact_uniqueness
    {P D : ℕ} (Phi : Fin P → Fin D → ℝ) (mu : ℝ) (K_supp : ℕ)
    (x1 x2 : Fin D → ℝ)
    (hunit : ∀ j : Fin D, ∑ p : Fin P, (Phi p j) ^ 2 = 1)
    (hmu_nn : 0 ≤ mu)
    (hcoh : ∀ j k : Fin D, j ≠ k → |∑ p : Fin P, Phi p j * Phi p k| ≤ mu)
    (_hK1 : 1 ≤ K_supp)
    (hinc_mu : ((K_supp : ℝ) - 1) * mu < 1)
    (hmeas : ∀ p : Fin P, ∑ j : Fin D, Phi p j * x1 j = ∑ j : Fin D, Phi p j * x2 j)
    (hsupp : (Finset.univ.filter fun j : Fin D => x1 j ≠ x2 j).card ≤ K_supp) :
    x1 = x2 := by
  by_contra hne_vec
  set d : Fin D → ℝ := fun j => x1 j - x2 j
  set T : Finset (Fin D) := Finset.univ.filter fun j : Fin D => x1 j ≠ x2 j
  have hT_nonempty : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne_vec; funext j
    by_contra hj
    have hmem : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    rw [hempty] at hmem; simp at hmem
  have _hT_card_pos : 1 ≤ T.card := Finset.Nonempty.card_pos hT_nonempty
  have hPhi_d : ∀ p : Fin P, ∑ k ∈ T, Phi p k * d k = 0 := by
    intro p
    have hfull : ∑ k : Fin D, Phi p k * d k = 0 := by
      dsimp only [d]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hmeas p, sub_self]
    have hcompl0 : ∑ k ∈ Tᶜ, Phi p k * d k = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      dsimp only [d]; rw [hk, sub_self, mul_zero]
    have hsplit := (Finset.sum_add_sum_compl T (fun k => Phi p k * d k)).symm
    linarith
  have hpt_bound : ∀ j ∈ T, |d j| ≤ mu * ∑ k ∈ T.erase j, |d k| := by
    intro j hj
    have hzero : ∑ p : Fin P, Phi p j * (∑ k ∈ T, Phi p k * d k) = 0 := by
      simp_rw [hPhi_d, mul_zero, Finset.sum_const_zero]
    have hexpand : ∑ p : Fin P, Phi p j * (∑ k ∈ T, Phi p k * d k) =
        ∑ k ∈ T, (∑ p : Fin P, Phi p j * Phi p k) * d k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [hexpand, ← Finset.add_sum_erase T _ hj] at hzero
    have hdiag : (∑ p : Fin P, Phi p j * Phi p j) * d j = d j := by
      have : (∑ p : Fin P, Phi p j * Phi p j) = ∑ p : Fin P, (Phi p j) ^ 2 :=
        Finset.sum_congr rfl (fun p _ => (sq (Phi p j)).symm)
      rw [this, hunit j, one_mul]
    rw [hdiag] at hzero
    have hdj_eq : d j = -(∑ k ∈ T.erase j, (∑ p : Fin P, Phi p j * Phi p k) * d k) := by linarith
    calc |d j| = |∑ k ∈ T.erase j, (∑ p : Fin P, Phi p j * Phi p k) * d k| := by rw [hdj_eq, abs_neg]
      _ ≤ ∑ k ∈ T.erase j, |(∑ p : Fin P, Phi p j * Phi p k) * d k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ T.erase j, |∑ p : Fin P, Phi p j * Phi p k| * |d k| :=
          Finset.sum_congr rfl (fun k _ => abs_mul _ _)
      _ ≤ ∑ k ∈ T.erase j, mu * |d k| :=
          Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right
            (hcoh j k (Finset.ne_of_mem_erase hk).symm) (abs_nonneg _))
      _ = mu * ∑ k ∈ T.erase j, |d k| := (Finset.mul_sum _ _ _).symm
  have hsum_erase : ∑ j ∈ T, ∑ k ∈ T.erase j, |d k| = ((T.card : ℝ) - 1) * ∑ k ∈ T, |d k| := by
    have hadd : ∀ j ∈ T, |d j| + ∑ k ∈ T.erase j, |d k| = ∑ k ∈ T, |d k| :=
      fun j hj => Finset.add_sum_erase T (fun k => |d k|) hj
    have hsum_both : ∑ j ∈ T, (|d j| + ∑ k ∈ T.erase j, |d k|) = (T.card : ℝ) * ∑ k ∈ T, |d k| := by
      rw [Finset.sum_congr rfl hadd, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib] at hsum_both
    linarith
  have hL1_pos : 0 < ∑ k ∈ T, |d k| := by
    obtain ⟨j0, hj0⟩ := hT_nonempty
    have hne0 : x1 j0 ≠ x2 j0 := (Finset.mem_filter.1 hj0).2
    have hdj0 : 0 < |d j0| := abs_pos.2 (sub_ne_zero.2 hne0)
    have hrest : 0 ≤ ∑ k ∈ T.erase j0, |d k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    rw [← Finset.add_sum_erase T _ hj0]
    linarith
  have hL1_le : ∑ j ∈ T, |d j| ≤ (((K_supp : ℝ) - 1) * mu) * ∑ k ∈ T, |d k| := by
    have hT_le_K : (T.card : ℝ) - 1 ≤ (K_supp : ℝ) - 1 := by
      have : (T.card : ℝ) ≤ (K_supp : ℝ) := Nat.cast_le.2 hsupp
      linarith
    calc ∑ j ∈ T, |d j| ≤ ∑ j ∈ T, mu * ∑ k ∈ T.erase j, |d k| := Finset.sum_le_sum hpt_bound
      _ = mu * ∑ j ∈ T, ∑ k ∈ T.erase j, |d k| := (Finset.mul_sum _ _ _).symm
      _ = (((T.card : ℝ) - 1) * mu) * ∑ k ∈ T, |d k| := by rw [hsum_erase]; ring
      _ ≤ (((K_supp : ℝ) - 1) * mu) * ∑ k ∈ T, |d k| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_le_K hmu_nn) hL1_pos.le
  have hlt_self : ∑ k ∈ T, |d k| < ∑ k ∈ T, |d k| :=
    calc ∑ k ∈ T, |d k| ≤ (((K_supp : ℝ) - 1) * mu) * ∑ k ∈ T, |d k| := hL1_le
      _ < 1 * ∑ k ∈ T, |d k| := mul_lt_mul_of_pos_right hinc_mu hL1_pos
      _ = ∑ k ∈ T, |d k| := one_mul _
  exact (lt_irrefl _ hlt_self)

/-- **R67_04 (Incoherent Divisive `shrinkTau` Exact `s`-Sparse Support Separation — Layer B).**
    For `0 < g, 0 < gL, 0 < tau < 1, 0 ≤ D_ea`, whenever off-support ghost correlation `0 ≤ b_ghost` and
    active support correlation `b_act` satisfy
    `g * b_ghost ≤ (tau / (1 - tau)) * (gL + g * D_ea) < g * b_act`,
    positive-cone divisive thresholding `shrinkTau tau ((g * b) / (gL + g * (b + D_ea)))` outputs
    **exact `0.0`** on `b_ghost` while firing strictly positive `> 0` on `b_act`. -/
theorem r67_incoherent_divisive_shrinkTau_exact_support_separation
    (g gL tau D_ea b_ghost b_act : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (_htau0 : 0 < tau) (htau1 : tau < 1)
    (hDea : 0 ≤ D_ea) (hb_ghost : 0 ≤ b_ghost)
    (hghost_le : g * b_ghost ≤ (tau / (1 - tau)) * (gL + g * D_ea))
    (hact_gt : (tau / (1 - tau)) * (gL + g * D_ea) < g * b_act) :
    shrinkTau tau ((g * b_ghost) / (gL + g * (b_ghost + D_ea))) = 0 ∧
    0 < shrinkTau tau ((g * b_act) / (gL + g * (b_act + D_ea))) := by
  have h1mt : 0 < 1 - tau := by linarith
  have hb_act_nn : 0 ≤ b_act := by
    have : 0 ≤ g * b_act := le_trans (mul_nonneg hg.le hb_ghost) (le_of_lt (lt_of_le_of_lt hghost_le hact_gt))
    exact nonneg_of_mul_nonneg_right this hg
  have hd_g : 0 < gL + g * (b_ghost + D_ea) := by positivity
  have hd_a : 0 < gL + g * (b_act + D_ea) := by positivity
  refine ⟨?_, ?_⟩
  · have hmul : (1 - tau) * (g * b_ghost) ≤ tau * (gL + g * D_ea) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mt] at hghost_le
      linarith
    have hle_tau : (g * b_ghost) / (gL + g * (b_ghost + D_ea)) ≤ tau := by
      rw [div_le_iff₀ hd_g]; linarith
    have hnn : 0 ≤ (g * b_ghost) / (gL + g * (b_ghost + D_ea)) := div_nonneg (by positivity) hd_g.le
    unfold shrinkTau
    rw [if_neg (not_lt.2 hle_tau), if_neg (by linarith)]
  · have hmul : tau * (gL + g * D_ea) < (1 - tau) * (g * b_act) := by
      have hdiv : (tau * (gL + g * D_ea)) / (1 - tau) < g * b_act := by
        rwa [div_mul_eq_mul_div] at hact_gt
      have h1 := (div_lt_iff₀ h1mt).1 hdiv
      linarith
    have hgt_tau : tau < (g * b_act) / (gL + g * (b_act + D_ea)) := by
      rw [lt_div_iff₀ hd_a]; linarith
    unfold shrinkTau
    rw [if_pos hgt_tau]; linarith

/-- **R67_05 (Private-Sensor Explaining-Away Zero-Crosstalk Amplitude Recovery on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph N`, once `Order-3` support gating zeroes every off-support atom gate (`∀ k ∉ S, z (gate k) = 0`),
    any private sensor readout `priv_j` whose competitor explaining-away edges `compEdges` are each gated by
    some inactive competitor `k ∉ S` (`gate k ∈ e.factors`) evaluates **bit-identically** to the isolated
    single-atom sub-hypergraph `G_single` (`0.0` cross-talk error on `ol1Target` and `ol1Step`)! -/
theorem r67_private_sensor_explaining_away_zero_crosstalk_amplitude_recovery
    {D N : ℕ} (G_single : OneLawHypergraph N) (compEdges : List (OneLawTerm N))
    (S : Finset (Fin D)) (gate : Fin D → Fin N)
    (g gL tau : ℝ) (u z : Fin N → ℝ) (priv_j : Fin N)
    (hoff_zero : ∀ k : Fin D, k ∉ S → z (gate k) = 0)
    (hpriv : ∀ e ∈ compEdges, ∃ k : Fin D, k ∉ S ∧ gate k ∈ e.factors) :
    let G_full : OneLawHypergraph N :=
      ⟨fun i => if i = priv_j then compEdges ++ G_single.incoming priv_j else G_single.incoming i⟩
    G_full.signedSum z priv_j = G_single.signedSum z priv_j ∧
    G_full.denomSum z priv_j = G_single.denomSum z priv_j ∧
    ol1Target g gL G_full u z priv_j = ol1Target g gL G_single u z priv_j ∧
    ol1Step g gL tau G_full u z priv_j = ol1Step g gL tau G_single u z priv_j := by
  have horth : ∀ e ∈ compEdges, ∃ f ∈ e.factors, z f = 0 := by
    intro e he
    obtain ⟨k, hk_not, hk_fac⟩ := hpriv e he
    exact ⟨gate k, hk_fac, hoff_zero k hk_not⟩
  exact Theia.Steering.Part10.r40_positive_cone_order3_kv_attention_zero_distractor_invariance
    G_single compEdges g gL tau u z priv_j horth

/-- **R67_06 (Coherent Collinearity `μ = 1` Non-Negative `1`-Sparse Ambiguity Impossibility Wall — Layer C).**
    Conversely, whenever two distinct dictionary columns `j1 ≠ j2` are positive scalar multiples
    (`∀ p, Phi p j2 = c * Phi p j1`, `c > 0`, coherence `μ = 1` at `c = 1`), the two distinct `1`-sparse
    non-negative signals `x1 = (c * α) e_{j1}` and `x2 = α e_{j2}` (`α > 0`) generate **identical**
    measurement vectors `Phi x1 = Phi x2`, forcing **every** decoder `dec` to fail on `x1` or `x2`! -/
theorem r67_coherent_collinearity_one_sparse_nonnegative_ambiguity_wall
    {P D : ℕ} (Phi : Fin P → Fin D → ℝ) (j1 j2 : Fin D) (c alpha : ℝ)
    (hne : j1 ≠ j2) (hc : 0 < c) (halpha : 0 < alpha)
    (hcol : ∀ p : Fin P, Phi p j2 = c * Phi p j1) :
    let x1 : Fin D → ℝ := fun j => if j = j1 then c * alpha else 0
    let x2 : Fin D → ℝ := fun j => if j = j2 then alpha else 0
    x1 ≠ x2 ∧
    (∀ j : Fin D, 0 ≤ x1 j ∧ 0 ≤ x2 j) ∧
    (Finset.univ.filter fun j : Fin D => x1 j ≠ 0).card = 1 ∧
    (Finset.univ.filter fun j : Fin D => x2 j ≠ 0).card = 1 ∧
    (∀ p : Fin P, ∑ j : Fin D, Phi p j * x1 j = ∑ j : Fin D, Phi p j * x2 j) ∧
    (∀ dec : (Fin P → ℝ) → (Fin D → ℝ),
      dec (fun p => ∑ j : Fin D, Phi p j * x1 j) ≠ x1 ∨
      dec (fun p => ∑ j : Fin D, Phi p j * x2 j) ≠ x2) := by
  dsimp only
  set x1 : Fin D → ℝ := fun j => if j = j1 then c * alpha else 0
  set x2 : Fin D → ℝ := fun j => if j = j2 then alpha else 0
  have hca_pos : 0 < c * alpha := mul_pos hc halpha
  have hx12_ne : x1 ≠ x2 := by
    intro heq
    have hval := congrFun heq j2
    simp [x1, x2, hne.symm] at hval
    linarith
  have hnn : ∀ j : Fin D, 0 ≤ x1 j ∧ 0 ≤ x2 j := by
    intro j; constructor <;> (dsimp only [x1, x2]; split_ifs <;> linarith)
  have hsupp1 : (Finset.univ.filter fun j : Fin D => x1 j ≠ 0) = {j1} := by
    ext j; simp only [x1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = j1 <;> simp [hj, hca_pos.ne']
  have hsupp2 : (Finset.univ.filter fun j : Fin D => x2 j ≠ 0) = {j2} := by
    ext j; simp only [x2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = j2 <;> simp [hj, halpha.ne']
  have hmeas_eq : ∀ p : Fin P, ∑ j : Fin D, Phi p j * x1 j = ∑ j : Fin D, Phi p j * x2 j := by
    intro p
    simp only [x1, x2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcol p]
    ring
  refine ⟨hx12_ne, hnn, by rw [hsupp1, Finset.card_singleton], by rw [hsupp2, Finset.card_singleton],
    hmeas_eq, fun dec => ?_⟩
  have hy_eq : (fun p => ∑ j : Fin D, Phi p j * x1 j) = (fun p => ∑ j : Fin D, Phi p j * x2 j) :=
    funext hmeas_eq
  rw [← hy_eq]
  by_cases hd1 : dec (fun p => ∑ j : Fin D, Phi p j * x1 j) = x1
  · exact Or.inr (by rw [hd1]; exact hx12_ne)
  · exact Or.inl hd1

end Theia.Steering.Part16
