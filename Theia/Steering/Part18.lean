import Mathlib
import Theia.Steering.Part15
import Arche.Calculus.CausalEmergenceAndReadout
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# `Theia.Steering.Part18` — One-Law Steering Foundations Rungs 72–75

Mechanizes `24` Wave-6 Sequence-Decoding, Social-Choice, Renormalization-Group & Control-Barrier
Safety theorems (`12` Layer-A `OneLawHypergraph` laws + `2` Layer-B `shrinkTau` laws + `10` Layer-C
exact Viterbi / Condorcet–Moulin / Kadanoff-RG / Discrete-CBF algebraic laws, `0 sorry`, standard
axioms `[Classical.choice, Quot.sound, propext]` only, leaving `OneLawSteeringFoundations{,Part2..Part15}.lean`
permanently frozen):

1. **Rung 72 (`§1`):** Tropical `(max, +)` Viterbi sequence decoding optimality, zero-log-NaN
   positive-cone `Order-3` trellis impossible-transition `0.0` pruning, mutual-shunt survivor
   dominance, greedy local-emission argmax trap vs. Viterbi trellis recovery, `Order-k`
   zero-temperature tropical winner isolation under `shrinkTau`, and all-time `ol1AsyncIter`
   committed trellis column invariance (`r72_*`, `6` theorems = `3 A + 1 B + 2 C`).
2. **Rung 73 (`§2`):** Social choice theory — Condorcet 3-voter cyclic majority paradox (`0/3`
   winners), cyclic conqueror-shunt `OneLawHypergraph 3` 1-hot corner frustration, single-peaked
   Condorcet-winner shunt dominance, Black–Moulin 3-voter median strategy-proofness & Byzantine
   1-of-3 interval bounding, positive-cone `2`-of-`3` `Order-2` quorum median unilateral immunity,
   and unweighted linear-mean manipulation converse (`r73_*`, `6` theorems = `3 A + 0 B + 3 C`).
3. **Rung 74 (`§3`):** Exact real-space Renormalization Group (RG) & lumpability — syntactic
   hyperedge-fibration quotient commutation (composing atop
   `OneLawCausalEmergenceAndReadout.theia_equitableQuotient_trajectorySemiconjugacy` and adding
   convex weighted block-average readout commutation), fan-in shear & equal-mean `Order-2` variance
   closure failure converse, Kadanoff `Order-2` RG fixed points & relevant/irrelevant flow,
   1-scale `shrinkTau` UV micro-noise exact `0.0` decimation, `4 -> 2 -> 1` pyramid RG composition,
   and universality-class irrelevant `Order-3` coupling collapse
   (`r74_*`, `6` theorems = `3 A + 1 B + 2 C`).
4. **Rung 75 (`§4`):** Discrete-time Control Barrier Functions (`DCBF`) all-time forward safe-set
   invariance, closed-form `O(1)` QP-free pure-shunt CBF safety shield on `OneLawHypergraph N`,
   exact `0.0` interior policy non-invasiveness across `addBroadcastEdges` shield bundles
   (generalizing `OneLawChartGrowthAndStabilization.chartAtlas_dormantTerritory_exactZero_and_zeroDrag`
   without requiring boundary-firewalled dormant territories), multi-rate `ol1AsyncIter` safe
   velocity envelope invariance, exact closed-form minimal integer shunt synthesis `d_cbf*` (`↔`),
   and unshielded finite-step barrier breach converse (`r75_*`, `6` theorems = `3 A + 0 B + 3 C`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part18
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open Arche.Core
open Theia.Steering.Part06
open Arche.Calculus.CausalEmergenceAndReadout

/-! ## §0. Shared `shrinkTau`, Non-Negative List Sum & Monotone Ratio Helpers -/

private lemma shrinkTau_nonneg_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma shrinkTau_le_self_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2 <;> linarith

private lemma shrinkTau_mono_nonneg {tau y1 y2 : ℝ} (htau : 0 ≤ tau)
    (hy1 : 0 ≤ y1) (h12 : y1 ≤ y2) :
    shrinkTau tau y1 ≤ shrinkTau tau y2 := by
  unfold shrinkTau
  split_ifs with ha hb hc <;> linarith

private lemma shrinkTau_strict_of_pos_nonneg {tau y1 y2 : ℝ} (htau : 0 ≤ tau)
    (hy1 : 0 ≤ y1) (h12 : y1 < y2) (hpos : 0 < shrinkTau tau y2) :
    shrinkTau tau y1 < shrinkTau tau y2 := by
  unfold shrinkTau at hpos ⊢
  split_ifs at hpos with h2a h2b
  · split_ifs with h1a h1b <;> linarith
  · linarith
  · linarith

private lemma shrinkTau_le_iff_of_nonneg {tau y v : ℝ} (htau : 0 ≤ tau)
    (hy : 0 ≤ y) (hv : 0 ≤ v) :
    shrinkTau tau y ≤ v ↔ y ≤ v + tau := by
  unfold shrinkTau
  split_ifs with h1 h2
  · constructor <;> intro h <;> linarith
  · exfalso; linarith
  · constructor <;> intro _ <;> linarith

private lemma evalProd_nonneg_of_nonneg {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    (hz : ∀ i : Fin N, 0 ≤ z i) : 0 ≤ e.evalProd z := by
  unfold OneLawTerm.evalProd
  exact List.prod_nonneg (fun x hx => by
    rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
    exact hz j)

private lemma nonneg_list_sum_ge_mem {α : Type*} (l : List α) (f : α → ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with h_eq | hmem
    · subst h_eq
      have htl : 0 ≤ (tl.map f).sum :=
        List.sum_nonneg (fun y hy => by
          rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
          exact hnn x (List.mem_cons_of_mem a hx))
      linarith
    · have hhd : 0 ≤ f hd := hnn hd List.mem_cons_self
      have hrec := ih (fun x hx => hnn x (List.mem_cons_of_mem hd hx)) hmem
      linarith

private lemma pow_anti_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {k1 k2 : ℕ} (hk : k1 < k2) :
    r ^ k2 ≤ r ^ k1 ∧ (0 < r → r ^ k2 < r ^ k1) := by
  have hstep : ∀ n : ℕ, r ^ (n + 1) ≤ r ^ n ∧ (0 < r → r ^ (n + 1) < r ^ n) := by
    intro n
    rw [pow_succ]
    refine ⟨?_, ?_⟩
    · have hpn : 0 ≤ r ^ n := pow_nonneg hr0 n
      nlinarith
    · intro hr_pos
      have hpn : 0 < r ^ n := pow_pos hr_pos n
      nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction m with
  | zero =>
    simpa [Nat.add_assoc] using hstep k1
  | succ m ih =>
    have hm_lt : k1 < k1 + m + 1 := by omega
    have ih' := ih hm_lt
    have hs := hstep (k1 + m + 1)
    have heq : k1 + (m + 1) + 1 = (k1 + m + 1) + 1 := by omega
    rw [heq]
    exact ⟨hs.1.trans ih'.1, fun hrp => (hs.2 hrp).trans (ih'.2 hrp)⟩

/-! ## §1. Rung 72 — Tropical `(max, +)` Viterbi Sequence Decoding & Positive-Cone Trellis Arbitration -/

/-- 1-step tropical `(max, +)` Viterbi forward trellis value over `K + 1` hidden states. -/
noncomputable def r72_viterbi1 (K : ℕ) (pi0 : Fin (K + 1) → ℝ)
    (A1 : Fin (K + 1) → Fin (K + 1) → ℝ) (s1 : Fin (K + 1)) : ℝ :=
  ((Finset.univ : Finset (Fin (K + 1))).image (fun s0 => pi0 s0 + A1 s0 s1)).max'
    ⟨pi0 0 + A1 0 s1, Finset.mem_image.2 ⟨0, Finset.mem_univ 0, rfl⟩⟩

/-- 2-step tropical `(max, +)` Viterbi forward trellis value over `K + 1` hidden states. -/
noncomputable def r72_viterbi2 (K : ℕ) (pi0 : Fin (K + 1) → ℝ)
    (A1 A2 : Fin (K + 1) → Fin (K + 1) → ℝ) (s2 : Fin (K + 1)) : ℝ :=
  ((Finset.univ : Finset (Fin (K + 1))).image (fun s1 => r72_viterbi1 K pi0 A1 s1 + A2 s1 s2)).max'
    ⟨r72_viterbi1 K pi0 A1 0 + A2 0 s2, Finset.mem_image.2 ⟨0, Finset.mem_univ 0, rfl⟩⟩

/-- **R72_01 (Tropical `(max, +)` Viterbi Dynamic Programming Trellis Optimality — Layer C).**
    Across any `(K + 1)`-state trellis, the `O(T K^2)` forward Viterbi recursion `r72_viterbi2`
    upper-bounds every 2-step hidden trajectory `(s0, s1, s2)` AND constructively attains an
    exact realizing maximizing path `(s0*, s1*)` for every terminal state `s2`. -/
theorem r72_tropical_viterbi_two_step_bellman_path_optimality
    (K : ℕ) (pi0 : Fin (K + 1) → ℝ) (A1 A2 : Fin (K + 1) → Fin (K + 1) → ℝ) :
    (∀ s0 s1 s2 : Fin (K + 1), pi0 s0 + A1 s0 s1 + A2 s1 s2 ≤ r72_viterbi2 K pi0 A1 A2 s2) ∧
    (∀ s2 : Fin (K + 1), ∃ s0 s1 : Fin (K + 1),
      r72_viterbi1 K pi0 A1 s1 = pi0 s0 + A1 s0 s1 ∧
      r72_viterbi2 K pi0 A1 A2 s2 = pi0 s0 + A1 s0 s1 + A2 s1 s2) := by
  classical
  refine ⟨?_, ?_⟩
  · intro s0 s1 s2
    have h1 : pi0 s0 + A1 s0 s1 ≤ r72_viterbi1 K pi0 A1 s1 := by
      unfold r72_viterbi1
      exact Finset.le_max'
        ((Finset.univ : Finset (Fin (K + 1))).image (fun s0' => pi0 s0' + A1 s0' s1))
        (pi0 s0 + A1 s0 s1)
        (Finset.mem_image.2 ⟨s0, Finset.mem_univ s0, rfl⟩)
    have h2 : r72_viterbi1 K pi0 A1 s1 + A2 s1 s2 ≤ r72_viterbi2 K pi0 A1 A2 s2 := by
      unfold r72_viterbi2
      exact Finset.le_max'
        ((Finset.univ : Finset (Fin (K + 1))).image (fun s1' => r72_viterbi1 K pi0 A1 s1' + A2 s1' s2))
        (r72_viterbi1 K pi0 A1 s1 + A2 s1 s2)
        (Finset.mem_image.2 ⟨s1, Finset.mem_univ s1, rfl⟩)
    linarith
  · intro s2
    have hm2 : r72_viterbi2 K pi0 A1 A2 s2 ∈
        (Finset.univ : Finset (Fin (K + 1))).image (fun s1 => r72_viterbi1 K pi0 A1 s1 + A2 s1 s2) := by
      unfold r72_viterbi2
      exact Finset.max'_mem _ _
    rcases Finset.mem_image.1 hm2 with ⟨s1, _, hs1_eq⟩
    have hm1 : r72_viterbi1 K pi0 A1 s1 ∈
        (Finset.univ : Finset (Fin (K + 1))).image (fun s0 => pi0 s0 + A1 s0 s1) := by
      unfold r72_viterbi1
      exact Finset.max'_mem _ _
    rcases Finset.mem_image.1 hm1 with ⟨s0, _, hs0_eq⟩
    exact ⟨s0, s1, hs0_eq.symm, by linarith⟩

/-- **R72_02 (Zero-Log-NaN Positive-Cone `Order-3` Trellis Forbidden-Path Exact `0.0` Pruning — Layer A).**
    Encoding HMM/FSA trellis transitions into destination node `dst` on a pure positive-cone
    `OneLawHypergraph N` (`u dst = 0`) prunes impossible `0`-probability transitions (`z j = 0` on
    prior state, transition gate, or emission factor) to **exact `0.0`** in finite real arithmetic
    without `log(0) = -∞` IEEE-754 sentinel NaNs, while guaranteeing strict `(0, 1)` output
    whenever any admissible excitatory transition exceeds `tau`. -/
theorem r72_positive_cone_order3_trellis_impossible_transition_exact_zero_pruning
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (dst : Fin N) (hu : u dst = 0)
    (hz : ∀ i : Fin N, 0 ≤ z i)
    (hpos : ∀ e ∈ G.incoming dst, e.sign = TermSign.pos ∨ e.sign = TermSign.zero) :
    ((∀ e ∈ G.incoming dst, e.sign ≠ TermSign.zero → ∃ j ∈ e.factors, z j = 0) →
      ol1Step g gL tau G u z dst = 0) ∧
    (∀ e_win ∈ G.incoming dst, e_win.sign = TermSign.pos →
      tau < (g * (e_win.mult : ℝ) * e_win.evalProd z) / (gL + g * G.denomSum z dst) →
      0 < ol1Step g gL tau G u z dst ∧ ol1Step g gL tau G u z dst < 1) := by
  refine ⟨fun hgated => ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z dst hu hgated, ?_⟩
  intro e_win he_win hs_win hthresh
  have hterm_le : (e_win.mult : ℝ) * e_win.evalProd z ≤ G.signedSum z dst := by
    unfold OneLawHypergraph.signedSum
    have hmem := nonneg_list_sum_ge_mem (G.incoming dst)
      (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z)
      (fun e he => by
        have hep : 0 ≤ e.evalProd z := evalProd_nonneg_of_nonneg e z hz
        rcases hpos e he with hp | hz0
        · simp only [hp, TermSign.toReal]; positivity
        · simp only [hz0, TermSign.toReal]; positivity)
      he_win
    simpa [hs_win, TermSign.toReal] using hmem
  have hD : 0 ≤ G.denomSum z dst := denomSum_nonneg G z dst
  have hden : 0 < gL + g * G.denomSum z dst := by nlinarith
  have htarg_ge : (g * (e_win.mult : ℝ) * e_win.evalProd z) / (gL + g * G.denomSum z dst) ≤
      ol1Target g gL G u z dst := by
    unfold ol1Target
    rw [hu, abs_zero, zero_add, add_zero]
    exact div_le_div_of_nonneg_right (by nlinarith) hden.le
  have htarg_gt : tau < ol1Target g gL G u z dst := lt_of_lt_of_le hthresh htarg_ge
  have hstep_pos : 0 < ol1Step g gL tau G u z dst := by
    unfold ol1Step shrinkTau
    rw [if_pos htarg_gt]
    linarith
  have habs : |ol1Step g gL tau G u z dst| < 1 :=
    ol1Step_abs_lt_one g gL tau hg.le hgL htau G u z dst
  exact ⟨hstep_pos, (le_abs_self _).trans_lt habs⟩

/-- **R72_03 (Mutual-Shunt Trellis Column Survivor Strict Dominance — Layer A).**
    At a trellis column on `OneLawHypergraph N` (`u dst_lo = 0, u dst_hi = 0`), whenever candidate
    `dst_hi` receives strictly larger excitatory transition-emission support than `dst_lo`
    (`0 ≤ S_lo < S_hi`) while facing no greater denominator shunt load (`D_hi ≤ D_lo`), `ol1Step`
    preserves survivor rank and strictly separates `dst_lo < dst_hi` whenever `dst_hi` is active. -/
theorem r72_mutual_shunt_trellis_survivor_strict_dominance
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (dst_lo dst_hi : Fin N)
    (hu_lo : u dst_lo = 0) (hu_hi : u dst_hi = 0)
    (hS_nn : 0 ≤ G.signedSum z dst_lo)
    (hS_lt : G.signedSum z dst_lo < G.signedSum z dst_hi)
    (hD_le : G.denomSum z dst_hi ≤ G.denomSum z dst_lo) :
    ol1Target g gL G u z dst_lo < ol1Target g gL G u z dst_hi ∧
    ol1Step g gL tau G u z dst_lo ≤ ol1Step g gL tau G u z dst_hi ∧
    (0 < ol1Step g gL tau G u z dst_hi →
      ol1Step g gL tau G u z dst_lo < ol1Step g gL tau G u z dst_hi) := by
  have hD_hi : 0 ≤ G.denomSum z dst_hi := denomSum_nonneg G z dst_hi
  have hden_hi : 0 < gL + g * G.denomSum z dst_hi := by nlinarith
  have hden_lo : 0 < gL + g * G.denomSum z dst_lo := by nlinarith
  have htarg_lo_nn : 0 ≤ ol1Target g gL G u z dst_lo := by
    unfold ol1Target
    rw [hu_lo, abs_zero, zero_add, add_zero]
    exact div_nonneg (by nlinarith) hden_lo.le
  have htarg_lt : ol1Target g gL G u z dst_lo < ol1Target g gL G u z dst_hi := by
    unfold ol1Target
    simp only [hu_lo, hu_hi, abs_zero, zero_add, add_zero]
    rw [div_lt_div_iff₀ hden_lo hden_hi]
    have hD_lo : 0 ≤ G.denomSum z dst_lo := hD_hi.trans hD_le
    have hdiff : g * G.signedSum z dst_hi * (gL + g * G.denomSum z dst_lo) -
        g * G.signedSum z dst_lo * (gL + g * G.denomSum z dst_hi) =
        g * gL * (G.signedSum z dst_hi - G.signedSum z dst_lo) +
          g ^ 2 * ((G.signedSum z dst_hi - G.signedSum z dst_lo) * G.denomSum z dst_lo +
            G.signedSum z dst_lo * (G.denomSum z dst_lo - G.denomSum z dst_hi)) := by ring
    have h1 : 0 < g * gL * (G.signedSum z dst_hi - G.signedSum z dst_lo) :=
      mul_pos (mul_pos hg hgL) (by linarith)
    have h2 : 0 ≤ (G.signedSum z dst_hi - G.signedSum z dst_lo) * G.denomSum z dst_lo :=
      mul_nonneg (by linarith) hD_lo
    have h3 : 0 ≤ G.signedSum z dst_lo * (G.denomSum z dst_lo - G.denomSum z dst_hi) :=
      mul_nonneg hS_nn (by linarith)
    have h4 : 0 ≤ g ^ 2 * ((G.signedSum z dst_hi - G.signedSum z dst_lo) * G.denomSum z dst_lo +
        G.signedSum z dst_lo * (G.denomSum z dst_lo - G.denomSum z dst_hi)) :=
      mul_nonneg (sq_nonneg g) (by linarith)
    linarith
  exact ⟨htarg_lt,
    shrinkTau_mono_nonneg htau htarg_lo_nn htarg_lt.le,
    shrinkTau_strict_of_pos_nonneg htau htarg_lo_nn htarg_lt⟩

/-- **R72_04 (Greedy Local-Emission Argmax Trap vs. Multi-Step Viterbi Trellis Recovery — Layer C).**
    Constructive separation: when State 0 has higher step-0 local emission (`e0_lo < e0_hi`) but
    leads into low-transition dead-end penalties (`a_trap00`, `a_trap01`) such that
    `e0_hi - e0_lo < a_good11 - a_trap01`, token-by-token greedy argmax is trapped at State 0 and
    strictly loses to the multi-step Viterbi trajectory `(1 -> 1)`. -/
theorem r72_greedy_emission_argmax_trap_vs_viterbi_trellis_recovery
    (e0_hi e0_lo a_trap00 a_trap01 a_good11 e1_0 e1_1 : ℝ)
    (h_greedy0 : e0_lo < e0_hi)
    (htrap0 : a_trap00 + e1_0 ≤ a_trap01 + e1_1)
    (h_gap : e0_hi - e0_lo < a_good11 - a_trap01) :
    e0_lo < e0_hi ∧
    max (e0_hi + a_trap00 + e1_0) (e0_hi + a_trap01 + e1_1) < e0_lo + a_good11 + e1_1 := by
  refine ⟨h_greedy0, max_lt ?_ ?_⟩ <;> linarith

/-- **R72_05 (`Order-k` Zero-Temperature Tropical Winner Isolation Under `shrinkTau` — Layer B).**
    Increasing monomial arity `k1 < k2` exponentially sharpens the loser-to-winner ratio
    `(p_lose / p_win)^k` (`<` for `0 < p_lose < p_win`), and once the suboptimal shared-shunt
    response drops below `tau`, `shrinkTau` annihilates `p_lose` to **exact `0.0`** while
    preserving a strictly positive survivor `0 < shrinkTau tau y_win`. -/
theorem r72_order_k_zero_temperature_tropical_winner_isolation_under_shrinkTau
    (a m tau p_lose p_win : ℝ) (k1 k2 : ℕ)
    (ha : 0 < a) (hm : 0 < m) (htau : 0 ≤ tau)
    (hpl : 0 ≤ p_lose) (hlt : p_lose < p_win) (hk : k1 < k2) :
    (p_lose / p_win) ^ k2 ≤ (p_lose / p_win) ^ k1 ∧
    (0 < p_lose → (p_lose / p_win) ^ k2 < (p_lose / p_win) ^ k1) ∧
    ((m * p_lose ^ k2) / (a + m * (p_win ^ k2 + p_lose ^ k2)) ≤ tau →
      tau < (m * p_win ^ k2) / (a + m * (p_win ^ k2 + p_lose ^ k2)) →
      shrinkTau tau ((m * p_lose ^ k2) / (a + m * (p_win ^ k2 + p_lose ^ k2))) = 0 ∧
      0 < shrinkTau tau ((m * p_win ^ k2) / (a + m * (p_win ^ k2 + p_lose ^ k2)))) := by
  have hpw : 0 < p_win := lt_of_le_of_lt hpl hlt
  have hr0 : 0 ≤ p_lose / p_win := div_nonneg hpl hpw.le
  have hr1 : p_lose / p_win < 1 := (div_lt_one hpw).2 hlt
  have hpow := pow_anti_of_lt_one hr0 hr1 hk
  refine ⟨hpow.1, fun hpl_pos => hpow.2 (div_pos hpl_pos hpw), ?_⟩
  intro hlose_le hwin_gt
  have hden : 0 < a + m * (p_win ^ k2 + p_lose ^ k2) := by positivity
  have hylose_nn : 0 ≤ (m * p_lose ^ k2) / (a + m * (p_win ^ k2 + p_lose ^ k2)) :=
    div_nonneg (by positivity) hden.le
  refine ⟨?_, ?_⟩
  · unfold shrinkTau
    rw [if_neg (not_lt.2 hlose_le), if_neg (by linarith)]
  · unfold shrinkTau
    rw [if_pos hwin_gt]
    linarith

/-- **R72_06 (Asynchronous Trellis Committed-Column All-Time Backpointer Invariance — Layer A).**
    Because a trellis DAG wires edges strictly forward in sequence index (`Col` is closed under
    incoming factors), any committed prefix column `Col` at fixed point remains identically
    invariant (`ol1AsyncIter = z0` on `Col`) across **ALL `t ∈ ℕ`** and arbitrary asynchronous
    multi-rate schedules `(S, r)` while downstream columns decode. -/
theorem r72_async_trellis_committed_column_all_time_backpointer_invariance
    {N : ℕ} (G : OneLawHypergraph N) (Col : Fin N → Prop)
    (g gL tau : ℝ) (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hclosed : ∀ c : Fin N, Col c → ∀ e ∈ G.incoming c, ∀ j ∈ e.factors, Col j)
    (hu_col : ∀ (t : ℕ) (c : Fin N), Col c → u t c = u 0 c)
    (hfix : ∀ c : Fin N, Col c → ol1Step g gL tau G (u 0) z0 c = z0 c) :
    ∀ (t : ℕ) (c : Fin N), Col c → ol1AsyncIter g gL tau G S r u z0 t c = z0 c := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro c hc
    set zt := ol1AsyncIter g gL tau G S r u z0 t
    have hcongr : ∀ e ∈ G.incoming c, e.evalProd zt = e.evalProd z0 :=
      fun e he => e.evalProd_congr fun j hj => ih j (hclosed c hc e he j hj)
    have hS : G.signedSum zt c = G.signedSum z0 c := by
      unfold OneLawHypergraph.signedSum
      congr 1
      exact List.map_congr_left fun e he => by rw [hcongr e he]
    have hD : G.denomSum zt c = G.denomSum z0 c := by
      unfold OneLawHypergraph.denomSum
      congr 1
      exact List.map_congr_left fun e he => by rw [hcongr e he]
    have hstep : ol1Step g gL tau G (u t) zt c = z0 c := by
      have heq : ol1Step g gL tau G (u t) zt c = ol1Step g gL tau G (u 0) z0 c := by
        unfold ol1Step ol1Target
        rw [hu_col t c hc, hS, hD]
      rw [heq, hfix c hc]
    change (if S t c then (1 - r t c) * zt c + r t c * ol1Step g gL tau G (u t) zt c else zt c) = z0 c
    rw [hstep, ih c hc]
    split_ifs
    · ring
    · rfl

/-! ## §2. Rung 73 — Social Choice Theory: Condorcet Cycles vs. Strategy-Proof Moulin Median -/

/-- Pairwise strict-preference voter count among `3` voters. -/
noncomputable def r73_majCount (U : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℕ :=
  letI := Classical.decPred (fun v : Fin 3 => U v b < U v a)
  ((Finset.univ : Finset (Fin 3)).filter (fun v => U v b < U v a)).card

/-- **R73_01 (Condorcet 3-Voter Cyclic Majority Paradox — Zero Condorcet Winners — Layer C).**
    Under cyclic Latin-square rankings (`0 > 1 > 2`, `1 > 2 > 0`, `2 > 0 > 1`), `0` beats `1` by
    `2`-to-`1`, `1` beats `2` by `2`-to-`1`, and `2` beats `0` by `2`-to-`1`, leaving **every**
    candidate `c : Fin 3` strictly defeated by a `2/3` majority (`0` Condorcet winners). -/
theorem r73_condorcet_three_voter_cyclic_majority_paradox_zero_winners
    (U : Fin 3 → Fin 3 → ℝ)
    (hv0 : U 0 2 < U 0 1 ∧ U 0 1 < U 0 0)
    (hv1 : U 1 0 < U 1 2 ∧ U 1 2 < U 1 1)
    (hv2 : U 2 1 < U 2 0 ∧ U 2 0 < U 2 2) :
    2 ≤ r73_majCount U 0 1 ∧
    2 ≤ r73_majCount U 1 2 ∧
    2 ≤ r73_majCount U 2 0 ∧
    (∀ c : Fin 3, ∃ d : Fin 3, 2 ≤ r73_majCount U d c) := by
  classical
  have h01 : 2 ≤ r73_majCount U 0 1 := by
    unfold r73_majCount
    convert Finset.card_le_card (s := ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3))) ?_
    · decide
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl
      · exact hv0.2
      · exact hv2.1
  have h12 : 2 ≤ r73_majCount U 1 2 := by
    unfold r73_majCount
    convert Finset.card_le_card (s := ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3))) ?_
    · decide
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl
      · exact hv0.1
      · exact hv1.2
  have h20 : 2 ≤ r73_majCount U 2 0 := by
    unfold r73_majCount
    convert Finset.card_le_card (s := ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3))) ?_
    · decide
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl
      · exact hv1.1
      · exact hv2.2
  refine ⟨h01, h12, h20, ?_⟩
  intro c
  fin_cases c
  · exact ⟨2, h20⟩
  · exact ⟨0, h01⟩
  · exact ⟨1, h12⟩

/-- Cyclic conqueror `i ↦ (i + 2) mod 3` (`2` beats `0`, `0` beats `1`, `1` beats `2`). -/
def r73_conq3 (i : Fin 3) : Fin 3 :=
  ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩

/-- **R73_02 (Condorcet Cycle Shunt `OneLawHypergraph 3` No Pure-Winner Corner — Layer A).**
    Compiling the cyclic majority tournament into a symmetric pure-shunt `OneLawHypergraph 3`
    eliminates every 1-hot pure-winner fixed point `z_corner`: when candidate `c` holds `z_hi > 0`
    alone, `c` shunts its victim while leaving `c`'s victim's victim (`r73_conq3 c`, i.e., `c`'s
    own conqueror!) completely unshunted, forcing `ol1Step ... (r73_conq3 c) = ol1Step ... c > 0`. -/
theorem r73_condorcet_cycle_shunt_hypergraph_no_pure_winner_corner
    (g gL tau u0 z_hi : ℝ) (d_cyc : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu0 : 0 < u0) (hzhi : 0 < z_hi) (hd : 0 < d_cyc)
    (hact : tau < u0 / (gL + u0)) (c : Fin 3) :
    let G_cyc : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.zero, d_cyc, [r73_conq3 i]⟩]⟩
    let u : Fin 3 → ℝ := fun _ => u0
    let z_corner : Fin 3 → ℝ := fun i => if i = c then z_hi else 0
    ol1Step g gL tau G_cyc u z_corner (r73_conq3 c) = ol1Step g gL tau G_cyc u z_corner c ∧
    0 < ol1Step g gL tau G_cyc u z_corner (r73_conq3 c) ∧
    ol1Step g gL tau G_cyc u z_corner ≠ z_corner := by
  have _ := hg; have _ := hgL; have _ := htau; have _ := hzhi; have _ := hd
  dsimp only
  set G_cyc : OneLawHypergraph 3 := ⟨fun i => [⟨TermSign.zero, d_cyc, [r73_conq3 i]⟩]⟩
  set u : Fin 3 → ℝ := fun _ => u0
  set z_corner : Fin 3 → ℝ := fun i => if i = c then z_hi else 0
  have hne1 : r73_conq3 c ≠ c := by fin_cases c <;> decide
  have hne2 : r73_conq3 (r73_conq3 c) ≠ c := by fin_cases c <;> decide
  have hzc1 : z_corner (r73_conq3 c) = 0 := if_neg hne1
  have hzc2 : z_corner (r73_conq3 (r73_conq3 c)) = 0 := if_neg hne2
  have hstep_c : ol1Step g gL tau G_cyc u z_corner c = shrinkTau tau (u0 / (gL + u0)) := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_cyc, u, hzc1, TermSign.toReal, abs_of_pos hu0]
  have hstep_q : ol1Step g gL tau G_cyc u z_corner (r73_conq3 c) = shrinkTau tau (u0 / (gL + u0)) := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_cyc, u, hzc2, TermSign.toReal, abs_of_pos hu0]
  have hpos : 0 < shrinkTau tau (u0 / (gL + u0)) := by
    unfold shrinkTau
    rw [if_pos hact]
    linarith
  refine ⟨hstep_q.trans hstep_c.symm, hstep_q ▸ hpos, ?_⟩
  intro hfix
  have hval := congr_fun hfix (r73_conq3 c)
  rw [hzc1, hstep_q] at hval
  linarith

/-- **R73_03 (Condorcet-Winner Shunt `OneLawHypergraph 4` Strict Dominance — Layer A).**
    On a single-peaked 3-candidate profile (`{0, 1, 2}` driven by voter pool `3`) where median
    Condorcet winner `1` commands majority multiplicity `m_win > m_lose` and shunts challengers
    `0` and `2` by `d_win`, `ol1Step` strictly selects `1` over both `0` and `2`. -/
theorem r73_condorcet_winner_shunt_hypergraph_strict_dominance
    (g gL tau z_v : ℝ) (m_win m_lose d_win : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzv : 0 < z_v)
    (hm : m_lose < m_win)
    (hact : tau < (g * (m_win : ℝ) * z_v) / (gL + g * (m_win : ℝ) * z_v)) :
    let G_cw : OneLawHypergraph 4 :=
      ⟨fun i =>
        if i = (0 : Fin 4) then [⟨TermSign.pos, m_lose, [3]⟩, ⟨TermSign.zero, d_win, [1]⟩]
        else if i = (1 : Fin 4) then [⟨TermSign.pos, m_win, [3]⟩]
        else if i = (2 : Fin 4) then [⟨TermSign.pos, m_lose, [3]⟩, ⟨TermSign.zero, d_win, [1]⟩]
        else []⟩
    let u0 : Fin 4 → ℝ := fun _ => 0
    let z : Fin 4 → ℝ := fun i => if i = (3 : Fin 4) then z_v else if i = (1 : Fin 4) then z_v else 0
    ol1Step g gL tau G_cw u0 z 0 < ol1Step g gL tau G_cw u0 z 1 ∧
    ol1Step g gL tau G_cw u0 z 2 < ol1Step g gL tau G_cw u0 z 1 := by
  dsimp only
  set G_cw : OneLawHypergraph 4 :=
    ⟨fun i =>
      if i = (0 : Fin 4) then [⟨TermSign.pos, m_lose, [3]⟩, ⟨TermSign.zero, d_win, [1]⟩]
      else if i = (1 : Fin 4) then [⟨TermSign.pos, m_win, [3]⟩]
      else if i = (2 : Fin 4) then [⟨TermSign.pos, m_lose, [3]⟩, ⟨TermSign.zero, d_win, [1]⟩]
      else []⟩
  set u0 : Fin 4 → ℝ := fun _ => 0
  set z : Fin 4 → ℝ := fun i => if i = (3 : Fin 4) then z_v else if i = (1 : Fin 4) then z_v else 0
  have hm_real : (m_lose : ℝ) < (m_win : ℝ) := Nat.cast_lt.2 hm
  have ht1 : ol1Target g gL G_cw u0 z 1 = (g * (m_win : ℝ) * z_v) / (gL + g * (m_win : ℝ) * z_v) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_cw, u0, z, TermSign.toReal, abs_of_pos hzv]
    ring
  have ht0 : ol1Target g gL G_cw u0 z 0 =
      (g * (m_lose : ℝ) * z_v) / (gL + g * ((m_lose : ℝ) * z_v + (d_win : ℝ) * z_v)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_cw, u0, z, TermSign.toReal, abs_of_pos hzv]
    ring
  have ht2 : ol1Target g gL G_cw u0 z 2 =
      (g * (m_lose : ℝ) * z_v) / (gL + g * ((m_lose : ℝ) * z_v + (d_win : ℝ) * z_v)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_cw, u0, z, TermSign.toReal, abs_of_pos hzv]
    ring
  have hden0 : 0 < gL + g * ((m_lose : ℝ) * z_v + (d_win : ℝ) * z_v) := by positivity
  have hden1 : 0 < gL + g * (m_win : ℝ) * z_v := by positivity
  have hlt_targ : (g * (m_lose : ℝ) * z_v) / (gL + g * ((m_lose : ℝ) * z_v + (d_win : ℝ) * z_v)) <
      (g * (m_win : ℝ) * z_v) / (gL + g * (m_win : ℝ) * z_v) := by
    rw [div_lt_div_iff₀ hden0 hden1]
    have hdiff : 0 < g * gL * z_v * ((m_win : ℝ) - (m_lose : ℝ)) :=
      mul_pos (by positivity) (by linarith)
    have hsh : 0 ≤ g ^ 2 * (m_win : ℝ) * (d_win : ℝ) * z_v ^ 2 := by positivity
    nlinarith
  have hpos1 : 0 < shrinkTau tau ((g * (m_win : ℝ) * z_v) / (gL + g * (m_win : ℝ) * z_v)) := by
    unfold shrinkTau
    rw [if_pos hact]
    linarith
  have hnn0 : 0 ≤ (g * (m_lose : ℝ) * z_v) / (gL + g * ((m_lose : ℝ) * z_v + (d_win : ℝ) * z_v)) :=
    div_nonneg (by positivity) hden0.le
  have hstep0 : ol1Step g gL tau G_cw u0 z 0 < ol1Step g gL tau G_cw u0 z 1 := by
    unfold ol1Step
    rw [ht0, ht1]
    exact shrinkTau_strict_of_pos_nonneg htau hnn0 hlt_targ hpos1
  have hstep2 : ol1Step g gL tau G_cw u0 z 2 < ol1Step g gL tau G_cw u0 z 1 := by
    unfold ol1Step
    rw [ht2, ht1]
    exact shrinkTau_strict_of_pos_nonneg htau hnn0 hlt_targ hpos1
  exact ⟨hstep0, hstep2⟩

/-- Continuous 3-voter median `med3(x, y, z)`. -/
def r73_med3 (x y z : ℝ) : ℝ :=
  max (min x y) (min (max x y) z)

private lemma r73_med3_ge_min (a b c : ℝ) : min b c ≤ r73_med3 a b c := by
  simp only [r73_med3, max_def, min_def]
  split_ifs <;> linarith

private lemma r73_med3_le_max (a b c : ℝ) : r73_med3 a b c ≤ max b c := by
  simp only [r73_med3, max_def, min_def]
  split_ifs <;> linarith

private lemma r73_med3_of_le_min {p b c : ℝ} (h : p ≤ min b c) : r73_med3 p b c = min b c := by
  simp only [r73_med3, max_def, min_def] at *
  split_ifs at * <;> linarith

private lemma r73_med3_of_max_le {p b c : ℝ} (h : max b c ≤ p) : r73_med3 p b c = max b c := by
  simp only [r73_med3, max_def, min_def] at *
  split_ifs at * <;> linarith

private lemma r73_med3_of_mem {p b c : ℝ} (h1 : min b c ≤ p) (h2 : p ≤ max b c) :
    r73_med3 p b c = p := by
  simp only [r73_med3, max_def, min_def] at *
  split_ifs at * <;> linarith

/-- **R73_04 (Black–Moulin 3-Voter Median Strategy-Proofness & Byzantine Interval Bounding — Layer C).**
    Under single-peaked distance preferences, truthful reporting `b1 = p1` dominates **every**
    strategic misreport `b1_mis ∈ ℝ` (`|med3(p1, b2, b3) - p1| ≤ |med3(b1_mis, b2, b3) - p1|`),
    and any `2` honest voters in `[lo, hi]` confine `med3(b1_mis, b2, b3) ∈ [lo, hi]` against
    unbounded adversarial ballots `b1_mis ∈ ℝ`. -/
theorem r73_moulin_three_voter_median_strategy_proof_single_peaked
    (p1 b1_mis b2 b3 lo hi : ℝ) :
    |r73_med3 p1 b2 b3 - p1| ≤ |r73_med3 b1_mis b2 b3 - p1| ∧
    ((lo ≤ b2 ∧ b2 ≤ hi ∧ lo ≤ b3 ∧ b3 ≤ hi) →
      lo ≤ r73_med3 b1_mis b2 b3 ∧ r73_med3 b1_mis b2 b3 ≤ hi) := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt p1 (min b2 b3) with hle_min | hgt_min
    · rw [r73_med3_of_le_min hle_min]
      have hge := r73_med3_ge_min b1_mis b2 b3
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rcases le_or_gt (max b2 b3) p1 with hmax_le | hlt_max
      · rw [r73_med3_of_max_le hmax_le]
        have hle := r73_med3_le_max b1_mis b2 b3
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [r73_med3_of_mem hgt_min.le hlt_max.le, sub_self, abs_zero]
        exact abs_nonneg _
  · rintro ⟨hlo2, hhi2, hlo3, hhi3⟩
    have hmin : lo ≤ min b2 b3 := le_min hlo2 hlo3
    have hmax : max b2 b3 ≤ hi := max_le hhi2 hhi3
    exact ⟨hmin.trans (r73_med3_ge_min b1_mis b2 b3),
      (r73_med3_le_max b1_mis b2 b3).trans hmax⟩

/-- **R73_05 (Positive-Cone `2`-of-`3` `Order-2` Quorum Median Unilateral Byzantine Immunity — Layer A).**
    Implementing the `2`-of-`3` median on `OneLawHypergraph 4` via `Order-2` pairwise coincidences
    `{[0, 1], [1, 2], [0, 2]}` guarantees: (a) **exact `0.0`** output when both honest voters vote
    `0`, for **any** unbounded Byzantine injection `z_byz ∈ ℝ`; and (b) monotone retention at or
    above the single-pair honest quorum level whenever both honest voters vote `v_hon > 0`, for
    **any** non-negative Byzantine dropout or inflation `z_byz ≥ 0`. -/
theorem r73_positive_cone_order2_quorum_median_byzantine_unilateral_immunity
    (g gL tau z_byz v_hon : ℝ) (m : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hm : 0 < m) (hvh : 0 < v_hon) :
    let G_q : OneLawHypergraph 4 :=
      ⟨fun i =>
        if i = (3 : Fin 4) then
          [⟨TermSign.pos, m, [0, 1]⟩, ⟨TermSign.pos, m, [1, 2]⟩, ⟨TermSign.pos, m, [0, 2]⟩]
        else []⟩
    let u0 : Fin 4 → ℝ := fun _ => 0
    let z_zero : Fin 4 → ℝ := fun i => if i = (0 : Fin 4) then z_byz else 0
    let z_one : Fin 4 → ℝ :=
      fun i => if i = (0 : Fin 4) then z_byz else if i = (1 : Fin 4) ∨ i = (2 : Fin 4) then v_hon else 0
    ol1Step g gL tau G_q u0 z_zero 3 = 0 ∧
    (0 ≤ z_byz →
      shrinkTau tau ((g * (m : ℝ) * v_hon ^ 2) / (gL + g * (m : ℝ) * v_hon ^ 2)) ≤
        ol1Step g gL tau G_q u0 z_one 3) := by
  have _ := hm
  dsimp only
  set G_q : OneLawHypergraph 4 :=
    ⟨fun i =>
      if i = (3 : Fin 4) then
        [⟨TermSign.pos, m, [0, 1]⟩, ⟨TermSign.pos, m, [1, 2]⟩, ⟨TermSign.pos, m, [0, 2]⟩]
      else []⟩
  set u0 : Fin 4 → ℝ := fun _ => 0
  set z_zero : Fin 4 → ℝ := fun i => if i = (0 : Fin 4) then z_byz else 0
  set z_one : Fin 4 → ℝ :=
    fun i => if i = (0 : Fin 4) then z_byz else if i = (1 : Fin 4) ∨ i = (2 : Fin 4) then v_hon else 0
  refine ⟨?_, ?_⟩
  · apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_q u0 z_zero 3 rfl
    intro e he _
    simp only [G_q, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨1, by simp, by simp [z_zero]⟩
    · exact ⟨1, by simp, by simp [z_zero]⟩
    · exact ⟨2, by simp, by simp [z_zero]⟩
  · intro hzb
    have hprod_nn : 0 ≤ z_byz * v_hon := mul_nonneg hzb hvh.le
    have hvh2_nn : 0 ≤ v_hon * v_hon := mul_nonneg hvh.le hvh.le
    have htarg : ol1Target g gL G_q u0 z_one 3 =
        (g * (m : ℝ) * (v_hon ^ 2 + 2 * z_byz * v_hon)) /
          (gL + g * (m : ℝ) * (v_hon ^ 2 + 2 * z_byz * v_hon)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G_q, u0, z_one, TermSign.toReal, abs_of_nonneg hprod_nn, abs_of_nonneg hvh2_nn]
      ring
    have hden_lo : 0 < gL + g * (m : ℝ) * v_hon ^ 2 := by positivity
    have hden_hi : 0 < gL + g * (m : ℝ) * (v_hon ^ 2 + 2 * z_byz * v_hon) := by positivity
    have hle_y : (g * (m : ℝ) * v_hon ^ 2) / (gL + g * (m : ℝ) * v_hon ^ 2) ≤
        ol1Target g gL G_q u0 z_one 3 := by
      rw [htarg, div_le_div_iff₀ hden_lo hden_hi]
      have hdiff : g * (m : ℝ) * (v_hon ^ 2 + 2 * z_byz * v_hon) * (gL + g * (m : ℝ) * v_hon ^ 2) -
          g * (m : ℝ) * v_hon ^ 2 * (gL + g * (m : ℝ) * (v_hon ^ 2 + 2 * z_byz * v_hon)) =
          2 * g * gL * (m : ℝ) * z_byz * v_hon := by ring
      have hnn_d : 0 ≤ 2 * g * gL * (m : ℝ) * z_byz * v_hon := by positivity
      linarith
    unfold ol1Step
    exact shrinkTau_mono_nonneg htau (div_nonneg (by positivity) hden_lo.le) hle_y

/-- **R73_06 (Planted-Fail Converse: Linear Mean Voting Unbounded Unilateral Manipulation — Layer C).**
    Unlike `r73_med3` (`R73_04`) and `Order-2` quorum coincidence (`R73_05`), unweighted linear
    averaging `mean3(x, y, z) = (x + y + z) / 3` allows a single strategic voter to dictate **any**
    target outcome `y_target ∈ ℝ` via `b1_dict = 3 y_target - b2 - b3`, strictly profiting whenever
    `p1 ≠ (b2 + b3) / 2`. -/
theorem r73_linear_mean_voting_unbounded_manipulation_converse
    (p1 b2 b3 y_target : ℝ) :
    let mean3 := fun x y z : ℝ => (x + y + z) / 3
    let b1_dict := 3 * y_target - b2 - b3
    mean3 b1_dict b2 b3 = y_target ∧
    (p1 ≠ (b2 + b3) / 2 → |mean3 (3 * p1 - b2 - b3) b2 b3 - p1| < |mean3 p1 b2 b3 - p1|) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  intro hne
  have hzero : (3 * p1 - b2 - b3 + b2 + b3) / 3 - p1 = 0 := by ring
  rw [hzero, abs_zero]
  apply abs_pos.2
  intro hsub
  apply hne
  linarith

/-! ## §3. Rung 74 — Exact Real-Space Renormalization Group (RG), Lumpability & Micro-Noise Decimation -/

/-- Push a hyperedge term across a heterogeneous coarse-graining block map `pi : Fin N1 → Fin N2`. -/
def r74_mapTerm {N1 N2 : ℕ} (pi : Fin N1 → Fin N2) (e : OneLawTerm N1) : OneLawTerm N2 :=
  ⟨e.sign, e.mult, e.factors.map pi⟩

private lemma r74_mapTerm_evalProd {N1 N2 : ℕ} (pi : Fin N1 → Fin N2)
    (e : OneLawTerm N1) (Z : Fin N2 → ℝ) :
    (r74_mapTerm pi e).evalProd Z = e.evalProd (Z ∘ pi) := by
  unfold OneLawTerm.evalProd r74_mapTerm
  rw [List.map_map]

/-- **R74_01 (Exact Real-Space Block-Fibration Lumpability & All-Time Quotient Commutation — Layer A).**
    Whenever microscopic hypergraph `G_micro` pushes forward along block projection `pi : Fin N1 → Fin N2`
    to a permutation of `G_macro.incoming (pi i)` on every fiber node `i`, `pi` forms an exact
    `IsEquitableOneLawQuotient`, and `ol1Iter` commutes identically with block lifting across **ALL
    `t ∈ ℕ`** at **`0.0` coarse-graining closure residual** (reusing
    `OneLawCausalEmergenceAndReadout.theia_equitableQuotient_trajectorySemiconjugacy`). -/
theorem r74_exact_block_lumpability_quotient_commutation_all_time
    {N1 N2 : ℕ} (G_micro : OneLawHypergraph N1) (G_macro : OneLawHypergraph N2)
    (pi : Fin N1 → Fin N2) (g gL tau : ℝ)
    (U : ℕ → Fin N2 → ℝ) (Z0 : Fin N2 → ℝ)
    (hfibr : ∀ i : Fin N1, ((G_micro.incoming i).map (r74_mapTerm pi)).Perm (G_macro.incoming (pi i))) :
    ∀ (t : ℕ) (i : Fin N1),
      ol1Iter g gL tau G_micro (fun s j => U s (pi j)) (fun j => Z0 (pi j)) t i =
        ol1Iter g gL tau G_macro U Z0 t (pi i) := by
  have hS : ∀ (zm : Fin N2 → ℝ) (i : Fin N1),
      G_micro.signedSum (zm ∘ pi) i = G_macro.signedSum zm (pi i) := by
    intro zm i
    unfold OneLawHypergraph.signedSum
    rw [← (hfibr i).map _ |>.sum_eq, List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => by
      dsimp only [Function.comp_apply, r74_mapTerm]
      rw [← r74_mapTerm_evalProd pi e zm]
      rfl
  have hD : ∀ (zm : Fin N2 → ℝ) (i : Fin N1),
      G_micro.denomSum (zm ∘ pi) i = G_macro.denomSum zm (pi i) := by
    intro zm i
    unfold OneLawHypergraph.denomSum
    rw [← (hfibr i).map _ |>.sum_eq, List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => by
      dsimp only [Function.comp_apply, r74_mapTerm]
      rw [← r74_mapTerm_evalProd pi e zm]
      rfl
  intro t i
  exact theia_equitableQuotient_trajectorySemiconjugacy g gL tau G_micro G_macro pi hS hD U Z0 t i

/-- **R74_02 (Planted-Fail Converse: Imbalanced Fiber Shear & Equal-Mean Variance Closure Failure — Layer A).**
    Breaking block-fibration balance (`m_lo < m_hi` across nodes `{2, 3}`) induces immediate `1`-step
    intra-block microscopic shear from a uniform block state `z_unif`, AND two microstates `z_unif = (x, x)`
    vs. `z_split = (2x, 0)` with the **exact same block-average macrostate** `x` diverge in `1` step
    on `Order-2` coarse target `4` (`ol1Step ... z_unif 4 < ol1Step ... z_split 4`). -/
theorem r74_imbalanced_fiber_shear_breaks_block_lumpability_converse
    (g gL tau x : ℝ) (m_lo m_hi : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hx : 0 < x)
    (hm_lo : 0 < m_lo) (hm_lt : m_lo < m_hi)
    (hact : tau < (g * (m_hi : ℝ) * x) / (gL + g * (m_hi : ℝ) * x))
    (hact2 : tau < (g * (m_hi : ℝ) * (4 * x ^ 2)) / (gL + g * (m_hi : ℝ) * (4 * x ^ 2))) :
    let G_shear : OneLawHypergraph 5 :=
      ⟨fun i =>
        if i = (2 : Fin 5) then [⟨TermSign.pos, m_hi, [0]⟩]
        else if i = (3 : Fin 5) then [⟨TermSign.pos, m_lo, [1]⟩]
        else if i = (4 : Fin 5) then [⟨TermSign.pos, m_hi, [0, 0]⟩, ⟨TermSign.pos, m_hi, [1, 1]⟩]
        else []⟩
    let u0 : Fin 5 → ℝ := fun _ => 0
    let z_unif : Fin 5 → ℝ := fun i => if i = (0 : Fin 5) ∨ i = (1 : Fin 5) then x else 0
    let z_split : Fin 5 → ℝ := fun i => if i = (0 : Fin 5) then 2 * x else 0
    (z_unif 0 + z_unif 1) / 2 = (z_split 0 + z_split 1) / 2 ∧
    ol1Step g gL tau G_shear u0 z_unif 3 < ol1Step g gL tau G_shear u0 z_unif 2 ∧
    ol1Step g gL tau G_shear u0 z_unif 4 < ol1Step g gL tau G_shear u0 z_split 4 := by
  have _ := hm_lo
  dsimp only
  set G_shear : OneLawHypergraph 5 :=
    ⟨fun i =>
      if i = (2 : Fin 5) then [⟨TermSign.pos, m_hi, [0]⟩]
      else if i = (3 : Fin 5) then [⟨TermSign.pos, m_lo, [1]⟩]
      else if i = (4 : Fin 5) then [⟨TermSign.pos, m_hi, [0, 0]⟩, ⟨TermSign.pos, m_hi, [1, 1]⟩]
      else []⟩
  set u0 : Fin 5 → ℝ := fun _ => 0
  set z_unif : Fin 5 → ℝ := fun i => if i = (0 : Fin 5) ∨ i = (1 : Fin 5) then x else 0
  set z_split : Fin 5 → ℝ := fun i => if i = (0 : Fin 5) then 2 * x else 0
  have hm_real : (m_lo : ℝ) < (m_hi : ℝ) := Nat.cast_lt.2 hm_lt
  have hm_hi_pos : 0 < (m_hi : ℝ) := Nat.cast_pos.2 (lt_trans hm_lo hm_lt)
  have hmean : (z_unif 0 + z_unif 1) / 2 = (z_split 0 + z_split 1) / 2 := by
    simp [z_unif, z_split]
  have ht2 : ol1Target g gL G_shear u0 z_unif 2 = (g * (m_hi : ℝ) * x) / (gL + g * (m_hi : ℝ) * x) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_shear, u0, z_unif, TermSign.toReal, abs_of_pos hx]
    ring
  have ht3 : ol1Target g gL G_shear u0 z_unif 3 = (g * (m_lo : ℝ) * x) / (gL + g * (m_lo : ℝ) * x) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_shear, u0, z_unif, TermSign.toReal, abs_of_pos hx]
    ring
  have hx2 : 0 ≤ x * x := mul_nonneg hx.le hx.le
  have h4x2 : 0 ≤ 2 * x * (2 * x) := by positivity
  have ht4_unif : ol1Target g gL G_shear u0 z_unif 4 =
      (g * (m_hi : ℝ) * (2 * x ^ 2)) / (gL + g * (m_hi : ℝ) * (2 * x ^ 2)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_shear, u0, z_unif, TermSign.toReal, abs_of_nonneg hx2]
    ring
  have ht4_split : ol1Target g gL G_shear u0 z_split 4 =
      (g * (m_hi : ℝ) * (4 * x ^ 2)) / (gL + g * (m_hi : ℝ) * (4 * x ^ 2)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G_shear, u0, z_split, TermSign.toReal, abs_of_nonneg h4x2]
    ring
  have hden2 : 0 < gL + g * (m_hi : ℝ) * x := by positivity
  have hden3 : 0 < gL + g * (m_lo : ℝ) * x := by positivity
  have hlt32 : (g * (m_lo : ℝ) * x) / (gL + g * (m_lo : ℝ) * x) <
      (g * (m_hi : ℝ) * x) / (gL + g * (m_hi : ℝ) * x) := by
    rw [div_lt_div_iff₀ hden3 hden2]
    have hgap : 0 < g * gL * x * ((m_hi : ℝ) - (m_lo : ℝ)) :=
      mul_pos (by positivity) (by linarith)
    nlinarith
  have hpos2 : 0 < shrinkTau tau ((g * (m_hi : ℝ) * x) / (gL + g * (m_hi : ℝ) * x)) := by
    unfold shrinkTau; rw [if_pos hact]; linarith
  have hstep32 : ol1Step g gL tau G_shear u0 z_unif 3 < ol1Step g gL tau G_shear u0 z_unif 2 := by
    unfold ol1Step; rw [ht3, ht2]
    exact shrinkTau_strict_of_pos_nonneg htau (div_nonneg (by positivity) hden3.le) hlt32 hpos2
  have hden4u : 0 < gL + g * (m_hi : ℝ) * (2 * x ^ 2) := by positivity
  have hden4s : 0 < gL + g * (m_hi : ℝ) * (4 * x ^ 2) := by positivity
  have hlt4 : (g * (m_hi : ℝ) * (2 * x ^ 2)) / (gL + g * (m_hi : ℝ) * (2 * x ^ 2)) <
      (g * (m_hi : ℝ) * (4 * x ^ 2)) / (gL + g * (m_hi : ℝ) * (4 * x ^ 2)) := by
    rw [div_lt_div_iff₀ hden4u hden4s]
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx
    have hgap : 0 < 2 * g * gL * (m_hi : ℝ) * x ^ 2 := by positivity
    nlinarith
  have hpos4s : 0 < shrinkTau tau ((g * (m_hi : ℝ) * (4 * x ^ 2)) / (gL + g * (m_hi : ℝ) * (4 * x ^ 2))) := by
    unfold shrinkTau; rw [if_pos hact2]; linarith
  have hstep4 : ol1Step g gL tau G_shear u0 z_unif 4 < ol1Step g gL tau G_shear u0 z_split 4 := by
    unfold ol1Step; rw [ht4_unif, ht4_split]
    exact shrinkTau_strict_of_pos_nonneg htau (div_nonneg (by positivity) hden4u.le) hlt4 hpos4s
  exact ⟨hmean, hstep32, hstep4⟩

/-- **R74_03 (Kadanoff Real-Space `Order-2` RG Fixed Points & Relevant vs. Irrelevant Flow — Layer C).**
    For `4 a < m`, the `Order-2` Kadanoff block-decimation RG map `R_rg(z) = m z^2 / (a + m z^2)`
    possesses three exact RG fixed points `0 < z_sep < z_lat < 1`: UV sub-critical fluctuations
    `z ∈ (0, z_sep)` are RG-irrelevant (`R_rg(z) < z`, flowing toward `0`), while super-critical
    coherent order `z ∈ (z_sep, z_lat)` is RG-relevant (`z < R_rg(z) < z_lat`, flowing toward `z_lat`). -/
theorem r74_kadanoff_order2_rg_fixed_points_and_relevant_irrelevant_stability
    (a m : ℝ) (ha : 0 < a) (hm : 4 * a < m) :
    let R_rg := fun z : ℝ => (m * z ^ 2) / (a + m * z ^ 2)
    let disc := Real.sqrt (m ^ 2 - 4 * a * m)
    let z_sep := (m - disc) / (2 * m)
    let z_lat := (m + disc) / (2 * m)
    R_rg 0 = 0 ∧ R_rg z_sep = z_sep ∧ R_rg z_lat = z_lat ∧
    0 < z_sep ∧ z_sep < z_lat ∧ z_lat < 1 ∧
    (∀ z : ℝ, 0 < z → z < z_sep → 0 < R_rg z ∧ R_rg z < z) ∧
    (∀ z : ℝ, z_sep < z → z < z_lat → z < R_rg z ∧ R_rg z < z_lat) := by
  dsimp only
  set disc := Real.sqrt (m ^ 2 - 4 * a * m)
  set z_sep := (m - disc) / (2 * m)
  set z_lat := (m + disc) / (2 * m)
  have hm_pos : 0 < m := by linarith
  have hΔ_pos : 0 < m ^ 2 - 4 * a * m := by nlinarith
  have hdisc_pos : 0 < disc := Real.sqrt_pos.2 hΔ_pos
  have hsq : disc ^ 2 = m ^ 2 - 4 * a * m := Real.sq_sqrt hΔ_pos.le
  have hdisc_lt_m : disc < m := by nlinarith [hdisc_pos]
  have hz_sep_pos : 0 < z_sep := by
    dsimp only [z_sep]
    exact div_pos (by linarith) (by linarith)
  have hsep_lt_lat : z_sep < z_lat := by
    dsimp only [z_sep, z_lat]
    exact (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)
  have hlat_lt_one : z_lat < 1 := by
    dsimp only [z_lat]
    rw [div_lt_one (by linarith)]
    linarith
  have hquad : ∀ z : ℝ, m * z ^ 2 - z * (a + m * z ^ 2) = - m * z * (z - z_sep) * (z - z_lat) := by
    intro z
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hprod_roots : (z - z_sep) * (z - z_lat) = z ^ 2 - z + (m ^ 2 - disc ^ 2) / (4 * m ^ 2) := by
      dsimp only [z_sep, z_lat]
      field_simp [hm_ne]
      ring
    rw [hsq] at hprod_roots
    have ha_div : (m ^ 2 - (m ^ 2 - 4 * a * m)) / (4 * m ^ 2) = a / m := by
      field_simp [hm_ne]
      ring
    rw [ha_div] at hprod_roots
    calc m * z ^ 2 - z * (a + m * z ^ 2)
        = - m * z * (z ^ 2 - z + a / m) := by field_simp [hm_ne]; ring
      _ = - m * z * ((z - z_sep) * (z - z_lat)) := by rw [hprod_roots]
      _ = - m * z * (z - z_sep) * (z - z_lat) := by ring
  have hfix0 : (m * (0 : ℝ) ^ 2) / (a + m * 0 ^ 2) = 0 := by simp
  have hfix_sep : (m * z_sep ^ 2) / (a + m * z_sep ^ 2) = z_sep := by
    have hden : 0 < a + m * z_sep ^ 2 := by positivity
    rw [div_eq_iff hden.ne']
    have hq := hquad z_sep
    linarith
  have hfix_lat : (m * z_lat ^ 2) / (a + m * z_lat ^ 2) = z_lat := by
    have hden : 0 < a + m * z_lat ^ 2 := by positivity
    rw [div_eq_iff hden.ne']
    have hq := hquad z_lat
    linarith
  refine ⟨hfix0, hfix_sep, hfix_lat, hz_sep_pos, hsep_lt_lat, hlat_lt_one, ?_, ?_⟩
  · intro z hz0 hz_lt
    have hden : 0 < a + m * z ^ 2 := by positivity
    refine ⟨div_pos (by positivity) hden, ?_⟩
    rw [div_lt_iff₀ hden]
    have h1 : z - z_sep < 0 := by linarith
    have h2 : z - z_lat < 0 := by linarith
    have hprod : 0 < (z - z_sep) * (z - z_lat) := mul_pos_of_neg_of_neg h1 h2
    have hneg : - m * z * (z - z_sep) * (z - z_lat) < 0 := by
      have hm_z : 0 < m * z := mul_pos hm_pos hz0
      nlinarith
    linarith [hquad z]
  · intro z hz_gt hz_lt
    have hz0 : 0 < z := lt_trans hz_sep_pos hz_gt
    have hden : 0 < a + m * z ^ 2 := by positivity
    have hgt : z < (m * z ^ 2) / (a + m * z ^ 2) := by
      rw [lt_div_iff₀ hden]
      have h1 : 0 < z - z_sep := by linarith
      have h2 : z - z_lat < 0 := by linarith
      have hprod : (z - z_sep) * (z - z_lat) < 0 := mul_neg_of_pos_of_neg h1 h2
      have hm_z : 0 < m * z := mul_pos hm_pos hz0
      have hpos_num : 0 < - m * z * (z - z_sep) * (z - z_lat) := by nlinarith
      linarith [hquad z]
    have hlt_lat : (m * z ^ 2) / (a + m * z ^ 2) < z_lat := by
      rw [← hfix_lat]
      have hden_lat : 0 < a + m * z_lat ^ 2 := by positivity
      rw [div_lt_div_iff₀ hden hden_lat]
      have hsq_lt : z ^ 2 < z_lat ^ 2 := by nlinarith
      have hdiff : m * z_lat ^ 2 * (a + m * z ^ 2) - m * z ^ 2 * (a + m * z_lat ^ 2) =
          a * m * (z_lat ^ 2 - z ^ 2) := by ring
      have hpos_d : 0 < a * m * (z_lat ^ 2 - z ^ 2) :=
        mul_pos (mul_pos ha hm_pos) (by linarith)
      linarith
    exact ⟨hgt, hlt_lat⟩

/-- **R74_04 (1-Scale `shrinkTau` UV Micro-Noise Exact `0.0` Decimation vs. Linear Mean Persistence — Layer B).**
    Across any finite block size `B > 0` of positive UV fluctuations `0 < eps i ≤ eps_max`,
    linear block-averaging RG remains strictly positive (`> 0`), whereas `1` scale of `Order-2`
    coincidence + `shrinkTau` renormalizes every sub-threshold UV fluctuation to **exact `0.0`**
    while transmitting coherent macroscopic signals `z_sig` strictly positively. -/
theorem r74_shrinkTau_single_scale_uv_micro_noise_exact_zero_renormalization
    {B : ℕ} (hB : 0 < B) (a m tau eps_max z_sig : ℝ) (eps : Fin B → ℝ)
    (ha : 0 < a) (hm : 0 ≤ m) (htau : 0 ≤ tau)
    (heps_pos : ∀ i : Fin B, 0 < eps i)
    (heps_ub : ∀ i : Fin B, eps i ≤ eps_max)
    (hdead : (m * eps_max ^ 2) / (a + m * eps_max ^ 2) ≤ tau)
    (hsig_nn : 0 ≤ z_sig)
    (hsig : tau < (m * z_sig ^ 2) / (a + m * z_sig ^ 2)) :
    0 < ((Finset.univ : Finset (Fin B)).sum eps) / (B : ℝ) ∧
    (∀ i : Fin B, shrinkTau tau ((m * (eps i) ^ 2) / (a + m * (eps i) ^ 2)) = 0) ∧
    0 < shrinkTau tau ((m * z_sig ^ 2) / (a + m * z_sig ^ 2)) := by
  have _ := hsig_nn
  have hB_pos : 0 < (B : ℝ) := Nat.cast_pos.2 hB
  have hsum_pos : 0 < (Finset.univ : Finset (Fin B)).sum eps :=
    Finset.sum_pos (fun i _ => heps_pos i) ⟨⟨0, hB⟩, Finset.mem_univ _⟩
  refine ⟨div_pos hsum_pos hB_pos, ?_, ?_⟩
  · intro i
    have hi_pos : 0 < eps i := heps_pos i
    have hi_ub : eps i ≤ eps_max := heps_ub i
    have heps_max_pos : 0 < eps_max := lt_of_lt_of_le hi_pos hi_ub
    have hsq_le : (eps i) ^ 2 ≤ eps_max ^ 2 := by nlinarith
    have hden_i : 0 < a + m * (eps i) ^ 2 := by positivity
    have hden_m : 0 < a + m * eps_max ^ 2 := by positivity
    have hy_nn : 0 ≤ (m * (eps i) ^ 2) / (a + m * (eps i) ^ 2) :=
      div_nonneg (by positivity) hden_i.le
    have hy_le : (m * (eps i) ^ 2) / (a + m * (eps i) ^ 2) ≤
        (m * eps_max ^ 2) / (a + m * eps_max ^ 2) := by
      rw [div_le_div_iff₀ hden_i hden_m]
      have hdiff : m * eps_max ^ 2 * (a + m * (eps i) ^ 2) -
          m * (eps i) ^ 2 * (a + m * eps_max ^ 2) =
          a * m * (eps_max ^ 2 - (eps i) ^ 2) := by ring
      have hnn_d : 0 ≤ a * m * (eps_max ^ 2 - (eps i) ^ 2) :=
        mul_nonneg (mul_nonneg ha.le hm) (by linarith)
      linarith
    have hy_tau : (m * (eps i) ^ 2) / (a + m * (eps i) ^ 2) ≤ tau := hy_le.trans hdead
    unfold shrinkTau
    rw [if_neg (not_lt.2 hy_tau), if_neg (by linarith)]
  · unfold shrinkTau
    rw [if_pos hsig]
    linarith

/-- **R74_05 (`4 -> 2 -> 1` Hierarchical Pyramid Hypergraph RG Composition & Defect Rejection — Layer A).**
    On the `7`-node `2`-level pairwise-coincidence RG pyramid `G_pyr`, a homogeneous fine-scale
    field `z_hom = x` steps to `f_rg(x)` on both meso blocks at `t = 1` and to the exact iterated
    `2`-scale RG composition `f_rg(f_rg(x))` at macro root `6` at `t = 2`, whereas an isolated
    single-site microscopic defect `z_def` is rejected to **exact `0.0`** at the macro root. -/
theorem r74_multiscale_pyramid_homogeneous_rg_layer_commutation
    (g gL tau x : ℝ) (m : ℕ) (htau : 0 ≤ tau) (hx : 0 ≤ x) :
    let G_pyr : OneLawHypergraph 7 :=
      ⟨fun i =>
        if i = (4 : Fin 7) then [⟨TermSign.pos, m, [0, 1]⟩]
        else if i = (5 : Fin 7) then [⟨TermSign.pos, m, [2, 3]⟩]
        else if i = (6 : Fin 7) then [⟨TermSign.pos, m, [4, 5]⟩]
        else []⟩
    let f_rg := fun w : ℝ => shrinkTau tau ((g * (m : ℝ) * w ^ 2) / (gL + g * (m : ℝ) * w ^ 2))
    let u0 : ℕ → Fin 7 → ℝ := fun _ _ => 0
    let z_hom : Fin 7 → ℝ := fun i => if i.1 < 4 then x else 0
    let z_def : Fin 7 → ℝ := fun i => if i = (0 : Fin 7) then x else 0
    ol1Iter g gL tau G_pyr u0 z_hom 1 4 = f_rg x ∧
    ol1Iter g gL tau G_pyr u0 z_hom 1 5 = f_rg x ∧
    ol1Iter g gL tau G_pyr u0 z_hom 2 6 = f_rg (f_rg x) ∧
    ol1Iter g gL tau G_pyr u0 z_def 2 6 = 0 := by
  dsimp only
  set G_pyr : OneLawHypergraph 7 :=
    ⟨fun i =>
      if i = (4 : Fin 7) then [⟨TermSign.pos, m, [0, 1]⟩]
      else if i = (5 : Fin 7) then [⟨TermSign.pos, m, [2, 3]⟩]
      else if i = (6 : Fin 7) then [⟨TermSign.pos, m, [4, 5]⟩]
      else []⟩
  set f_rg : ℝ → ℝ := fun w => shrinkTau tau ((g * (m : ℝ) * w ^ 2) / (gL + g * (m : ℝ) * w ^ 2))
  set u0 : ℕ → Fin 7 → ℝ := fun _ _ => 0
  set z_hom : Fin 7 → ℝ := fun i => if i.1 < 4 then x else 0
  set z_def : Fin 7 → ℝ := fun i => if i = (0 : Fin 7) then x else 0
  have _ := hx
  have hinc4 : G_pyr.incoming 4 = [⟨TermSign.pos, m, [0, 1]⟩] := by simp [G_pyr]
  have hinc5 : G_pyr.incoming 5 = [⟨TermSign.pos, m, [2, 3]⟩] := by simp [G_pyr]
  have hinc6 : G_pyr.incoming 6 = [⟨TermSign.pos, m, [4, 5]⟩] := by simp [G_pyr]
  have hsq_abs : ∀ w : ℝ, |w * (w * 1)| = w ^ 2 := by
    intro w
    have hw : w * (w * 1) = w ^ 2 := by ring
    rw [hw, abs_of_nonneg (sq_nonneg w)]
  have h1_4 : ol1Iter g gL tau G_pyr u0 z_hom 1 4 = f_rg x := by
    change ol1Step g gL tau G_pyr (u0 0) z_hom 4 = f_rg x
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hinc4]
    have hz0 : z_hom 0 = x := by simp [z_hom]
    have hz1 : z_hom 1 = x := by simp [z_hom]
    simp only [u0, hz0, hz1, TermSign.toReal, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, abs_zero,
      zero_add, add_zero, hsq_abs]
    dsimp only [f_rg]
    congr 1
    ring
  have h1_5 : ol1Iter g gL tau G_pyr u0 z_hom 1 5 = f_rg x := by
    change ol1Step g gL tau G_pyr (u0 0) z_hom 5 = f_rg x
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hinc5]
    have hz2 : z_hom 2 = x := by simp [z_hom]
    have hz3 : z_hom 3 = x := by simp [z_hom]
    simp only [u0, hz2, hz3, TermSign.toReal, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, abs_zero,
      zero_add, add_zero, hsq_abs]
    dsimp only [f_rg]
    congr 1
    ring
  have h2_6 : ol1Iter g gL tau G_pyr u0 z_hom 2 6 = f_rg (f_rg x) := by
    change ol1Step g gL tau G_pyr (u0 1) (ol1Iter g gL tau G_pyr u0 z_hom 1) 6 = f_rg (f_rg x)
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hinc6]
    simp only [u0, h1_4, h1_5, TermSign.toReal, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, abs_zero,
      zero_add, add_zero, hsq_abs]
    dsimp only [f_rg]
    congr 1
    ring
  have hdef1_4 : ol1Iter g gL tau G_pyr u0 z_def 1 4 = 0 := by
    change ol1Step g gL tau G_pyr (u0 0) z_def 4 = 0
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_pyr (u0 0) z_def 4 rfl
    intro e he _
    rw [hinc4] at he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨1, by simp, by simp [z_def]⟩
  have hdef2_6 : ol1Iter g gL tau G_pyr u0 z_def 2 6 = 0 := by
    change ol1Step g gL tau G_pyr (u0 1) (ol1Iter g gL tau G_pyr u0 z_def 1) 6 = 0
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_pyr (u0 1) _ 6 rfl
    intro e he _
    rw [hinc6] at he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨4, by simp, hdef1_4⟩
  exact ⟨h1_4, h1_5, h2_6, hdef2_6⟩

/-- **R74_06 (RG Universality-Class Collapse & Irrelevant `Order-3` UV Perturbation Decay — Layer C).**
    Every `eps`-deformed microscopic map `F_eps` shares the identical macroscopic fixed points
    `0` and `z_star = (m - a) / m`, while an `Order-3` UV coupling `c3 z^3` added atop `Order-2`
    `F_ir` satisfies `0 ≤ F_uv - F_ir ≤ (c3 / a) z^3` and relative error `(F_uv - F_ir) / F_ir ≤ (c3 / m) z`. -/
theorem r74_universality_class_irrelevant_higher_order_perturbation_collapse
    (a m eps c3 z : ℝ) (ha : 0 < a) (hm : a < m) (hc3 : 0 ≤ c3) (hz : 0 < z) :
    let z_star := (m - a) / m
    let F_eps := fun w : ℝ => (m * w + eps * w * (w - z_star)) / (a + m * w + eps * w * (w - z_star))
    let F_ir := (m * z ^ 2) / (a + m * z ^ 2)
    let F_uv := (m * z ^ 2 + c3 * z ^ 3) / (a + m * z ^ 2 + c3 * z ^ 3)
    F_eps 0 = 0 ∧ F_eps z_star = z_star ∧
    0 ≤ F_uv - F_ir ∧ F_uv - F_ir ≤ (c3 / a) * z ^ 3 ∧ (F_uv - F_ir) / F_ir ≤ (c3 / m) * z := by
  dsimp only
  have hm_pos : 0 < m := lt_trans ha hm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hf0 : (m * (0 : ℝ) + eps * 0 * (0 - (m - a) / m)) /
      (a + m * 0 + eps * 0 * (0 - (m - a) / m)) = 0 := by simp
  have hfz : (m * ((m - a) / m) + eps * ((m - a) / m) * ((m - a) / m - (m - a) / m)) /
      (a + m * ((m - a) / m) + eps * ((m - a) / m) * ((m - a) / m - (m - a) / m)) = (m - a) / m := by
    simp only [sub_self, mul_zero, add_zero]
    field_simp [hm_ne]
    ring
  set d_ir := a + m * z ^ 2
  set d_uv := a + m * z ^ 2 + c3 * z ^ 3
  have hdir_pos : 0 < d_ir := by positivity
  have hduv_pos : 0 < d_uv := by positivity
  have hdiff_eq : (m * z ^ 2 + c3 * z ^ 3) / d_uv - (m * z ^ 2) / d_ir =
      (a * c3 * z ^ 3) / (d_uv * d_ir) := by
    dsimp only [d_ir, d_uv]
    field_simp [hdir_pos.ne', hduv_pos.ne']
    ring
  have hnn : 0 ≤ (m * z ^ 2 + c3 * z ^ 3) / d_uv - (m * z ^ 2) / d_ir := by
    rw [hdiff_eq]
    positivity
  have hub1 : (m * z ^ 2 + c3 * z ^ 3) / d_uv - (m * z ^ 2) / d_ir ≤ (c3 / a) * z ^ 3 := by
    rw [hdiff_eq]
    have h1 : (c3 / a) * z ^ 3 = (a * c3 * z ^ 3) / (a * a) := by
      field_simp [ha.ne']
    rw [h1]
    have ha_le_ir : a ≤ d_ir := by dsimp only [d_ir]; linarith [show 0 ≤ m * z ^ 2 by positivity]
    have ha_le_uv : a ≤ d_uv := by dsimp only [d_uv]; linarith [show 0 ≤ m * z ^ 2 + c3 * z ^ 3 by positivity]
    have ha2_le : a * a ≤ d_uv * d_ir := mul_le_mul ha_le_uv ha_le_ir ha.le hduv_pos.le
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha ha) ha2_le
  have hub2 : ((m * z ^ 2 + c3 * z ^ 3) / d_uv - (m * z ^ 2) / d_ir) / ((m * z ^ 2) / d_ir) ≤
      (c3 / m) * z := by
    rw [hdiff_eq]
    have hz_ne : z ≠ 0 := hz.ne'
    have hq_eq : ((a * c3 * z ^ 3) / (d_uv * d_ir)) / ((m * z ^ 2) / d_ir) =
        (a * c3 * z) / (m * d_uv) := by
      field_simp [hdir_pos.ne', hduv_pos.ne', hm_ne, hz_ne]
    rw [hq_eq]
    have h2 : (c3 / m) * z = (a * c3 * z) / (m * a) := by
      field_simp [ha.ne', hm_ne]
    rw [h2]
    have ha_le_uv : a ≤ d_uv := by dsimp only [d_uv]; linarith [show 0 ≤ m * z ^ 2 + c3 * z ^ 3 by positivity]
    have hma_le : m * a ≤ m * d_uv := mul_le_mul_of_nonneg_left ha_le_uv hm_pos.le
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hm_pos ha) hma_le
  exact ⟨hf0, hfz, hnn, hub1, hub2⟩

/-! ## §4. Rung 75 — Control Barrier Functions (`CBF`) & QP-Free Pure-Shunt Safety Shields -/

/-- Closed-loop trajectory under discrete-time state feedback `k : X → U`. -/
def r75_cbfIter {X U : Type} (f : X → U → X) (k : X → U) (x0 : X) : ℕ → X
  | 0 => x0
  | t + 1 => f (r75_cbfIter f k x0 t) (k (r75_cbfIter f k x0 t))

/-- **R75_01 (Discrete Control Barrier Function All-Time Forward Safe-Set Invariance — Layer C).**
    Any feedback controller `k` satisfying the discrete CBF condition
    `h(f(x, k(x))) - h(x) ≥ -alpha * h(x)` (`alpha ∈ (0, 1]`) keeps the safe superlevel set
    `{x | 0 ≤ h(x)}` forward-invariant for **ALL `t ∈ ℕ`** with exact geometric margin
    `(1 - alpha)^t h(x_0) ≤ h(x_t)`. -/
theorem r75_discrete_cbf_all_time_forward_safety_invariance_and_exponential_margin
    {X U : Type} (f : X → U → X) (k : X → U) (h : X → ℝ) (alpha : ℝ) (x0 : X)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hcbf : ∀ x : X, 0 ≤ h x → h (f x (k x)) - h x ≥ -alpha * h x)
    (hsafe0 : 0 ≤ h x0) :
    ∀ t : ℕ,
      (1 - alpha) ^ t * h x0 ≤ h (r75_cbfIter f k x0 t) ∧
      0 ≤ h (r75_cbfIter f k x0 t) := by
  have _ := ha0
  have h1ma : 0 ≤ 1 - alpha := by linarith
  intro t
  induction t with
  | zero =>
    simp [r75_cbfIter, hsafe0]
  | succ t ih =>
    simp only [r75_cbfIter]
    have hstep := hcbf (r75_cbfIter f k x0 t) ih.2
    have hlb : (1 - alpha) * h (r75_cbfIter f k x0 t) ≤
        h (f (r75_cbfIter f k x0 t) (k (r75_cbfIter f k x0 t))) := by linarith
    have hmul : (1 - alpha) ^ (t + 1) * h x0 ≤ (1 - alpha) * h (r75_cbfIter f k x0 t) := by
      rw [pow_succ, mul_comm ((1 - alpha) ^ t) (1 - alpha), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.1 h1ma
    have hnext_lb : (1 - alpha) ^ (t + 1) * h x0 ≤
        h (f (r75_cbfIter f k x0 t) (k (r75_cbfIter f k x0 t))) := hmul.trans hlb
    have hpow_nn : 0 ≤ (1 - alpha) ^ (t + 1) * h x0 :=
      mul_nonneg (pow_nonneg h1ma (t + 1)) hsafe0
    exact ⟨hnext_lb, hpow_nn.trans hnext_lb⟩

/-- **R75_02 (QP-Free Pure-Shunt Control Barrier Safety Shield Actuator Cap — Layer A).**
    On `OneLawHypergraph N`, attaching a pure-denominator hazard-proximity shunt `d_cbf` to
    actuator `act` (`u act = 0`) enforces `ol1Step ≤ v_safe ≤ alpha * h_x` in **`O(1)` closed-form
    divisive hardware** (with **zero online Quadratic Program iterations**) across all saturating
    nominal task commands `0 ≤ S_nom ≤ S_max`, guaranteeing `0 ≤ (1 - alpha) h_x ≤ h_x - ol1Step`. -/
theorem r75_qp_free_pure_shunt_cbf_safety_shield_actuator_cap
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau S_max z_haz_min v_safe h_x alpha : ℝ)
    (d_cbf : ℕ) (act : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hSmax : 0 ≤ S_max) (hzhaz : 0 ≤ z_haz_min) (hvsafe : 0 ≤ v_safe)
    (u z : Fin N → ℝ) (hu : u act = 0)
    (hS_nn : 0 ≤ G.signedSum z act) (hS_ub : G.signedSum z act ≤ S_max)
    (hD_lb : G.signedSum z act + (d_cbf : ℝ) * z_haz_min ≤ G.denomSum z act)
    (hcap : (g * S_max) / (gL + g * (S_max + (d_cbf : ℝ) * z_haz_min)) ≤ v_safe)
    (hmargin : v_safe ≤ alpha * h_x) (ha1 : alpha ≤ 1) (hhx : 0 ≤ h_x) :
    0 ≤ ol1Step g gL tau G u z act ∧
    ol1Step g gL tau G u z act ≤ v_safe ∧
    (1 - alpha) * h_x ≤ h_x - ol1Step g gL tau G u z act ∧
    0 ≤ h_x - ol1Step g gL tau G u z act := by
  have _ := hSmax; have _ := hvsafe
  set S := G.signedSum z act
  set D := G.denomSum z act
  have hd_nn : 0 ≤ (d_cbf : ℝ) * z_haz_min := mul_nonneg (Nat.cast_nonneg _) hzhaz
  have hden_D : 0 < gL + g * D := by nlinarith
  have hden_S : 0 < gL + g * (S + (d_cbf : ℝ) * z_haz_min) := by nlinarith
  have hden_M : 0 < gL + g * (S_max + (d_cbf : ℝ) * z_haz_min) := by nlinarith
  have htarg_eq : ol1Target g gL G u z act = (g * S) / (gL + g * D) := by
    unfold ol1Target
    rw [hu, abs_zero, zero_add, add_zero]
  have htarg_nn : 0 ≤ ol1Target g gL G u z act := by
    rw [htarg_eq]
    exact div_nonneg (by nlinarith) hden_D.le
  have hle1 : (g * S) / (gL + g * D) ≤ (g * S) / (gL + g * (S + (d_cbf : ℝ) * z_haz_min)) :=
    div_le_div_of_nonneg_left (by nlinarith) hden_S (by nlinarith)
  have hle2 : (g * S) / (gL + g * (S + (d_cbf : ℝ) * z_haz_min)) ≤
      (g * S_max) / (gL + g * (S_max + (d_cbf : ℝ) * z_haz_min)) := by
    rw [div_le_div_iff₀ hden_S hden_M]
    have hdiff : g * S_max * (gL + g * (S + (d_cbf : ℝ) * z_haz_min)) -
        g * S * (gL + g * (S_max + (d_cbf : ℝ) * z_haz_min)) =
        g * (gL + g * (d_cbf : ℝ) * z_haz_min) * (S_max - S) := by ring
    have hnn_d : 0 ≤ g * (gL + g * (d_cbf : ℝ) * z_haz_min) * (S_max - S) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hstep_nn : 0 ≤ ol1Step g gL tau G u z act :=
    shrinkTau_nonneg_of_nonneg htau htarg_nn
  have hstep_le : ol1Step g gL tau G u z act ≤ v_safe := by
    calc ol1Step g gL tau G u z act
        ≤ ol1Target g gL G u z act := shrinkTau_le_self_of_nonneg htau htarg_nn
      _ = (g * S) / (gL + g * D) := htarg_eq
      _ ≤ (g * S_max) / (gL + g * (S_max + (d_cbf : ℝ) * z_haz_min)) := hle1.trans hle2
      _ ≤ v_safe := hcap
  have h1ma_lb : (1 - alpha) * h_x ≤ h_x - ol1Step g gL tau G u z act := by linarith
  have h0_lb : 0 ≤ (1 - alpha) * h_x := mul_nonneg (by linarith) hhx
  exact ⟨hstep_nn, hstep_le, h1ma_lb, h0_lb.trans h1ma_lb⟩

/-- **R75_03 (Pure-Shunt CBF Safety Shield Exact `0.0` Interior Invasiveness — Layer A).**
    Attaching any bundle `shields` of pure-denominator CBF safety edges via `addBroadcastEdges`
    produces **exact `0.000000` policy distortion** across **all** coordinates `i : Fin N`
    (`signedSum`, `denomSum`, and `ol1Step` bit-for-bit identical to `G_nom`) whenever each shield
    edge contains a quiescent hazard-proximity detector `z j = 0`. -/
theorem r75_pure_shunt_cbf_shield_exact_zero_interior_invasiveness
    {N : ℕ} (G_nom : OneLawHypergraph N) (shields : List (Fin N × OneLawTerm N))
    (g gL tau : ℝ) (u z : Fin N → ℝ)
    (hzero_sign : ∀ p ∈ shields, p.2.sign = TermSign.zero)
    (hquiescent : ∀ p ∈ shields, ∃ j ∈ p.2.factors, z j = 0) :
    ∀ i : Fin N,
      (G_nom.addBroadcastEdges shields).signedSum z i = G_nom.signedSum z i ∧
      (G_nom.addBroadcastEdges shields).denomSum z i = G_nom.denomSum z i ∧
      ol1Step g gL tau (G_nom.addBroadcastEdges shields) u z i = ol1Step g gL tau G_nom u z i := by
  have _ := hzero_sign
  intro i
  set extra := (shields.filter fun p => p.1 == i).map Prod.snd
  have hextra_zero : ∀ e ∈ extra, e.evalProd z = 0 := by
    intro e he
    rcases List.mem_map.1 he with ⟨p, hp_filt, rfl⟩
    have hp : p ∈ shields := (List.mem_filter.1 hp_filt).1
    rcases hquiescent p hp with ⟨j, hj, hzj⟩
    exact p.2.evalProd_eq_zero_of_mem z hj hzj
  have hS_extra : (extra.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rw [hextra_zero e he, mul_zero]
  have hD_extra : (extra.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rw [hextra_zero e he, abs_zero, mul_zero]
  have hS : (G_nom.addBroadcastEdges shields).signedSum z i = G_nom.signedSum z i := by
    unfold OneLawHypergraph.signedSum OneLawHypergraph.addBroadcastEdges
    rw [List.map_append, List.sum_append, hS_extra, add_zero]
  have hD : (G_nom.addBroadcastEdges shields).denomSum z i = G_nom.denomSum z i := by
    unfold OneLawHypergraph.denomSum OneLawHypergraph.addBroadcastEdges
    rw [List.map_append, List.sum_append, hD_extra, add_zero]
  exact ⟨hS, hD, by unfold ol1Step ol1Target; rw [hS, hD]⟩

/-- **R75_04 (Asynchronous Multi-Rate CBF Shield All-Time Actuator Safe-Envelope Invariance — Layer A).**
    Under arbitrary asynchronous schedules `S` and variable leaky rates `r t act ∈ [0, 1]`, if
    actuator `act` starts inside `[0, v_safe]` and the pure-shunt CBF shield bounds `ol1Step`
    within `[0, v_safe]` whenever `act` fires, then `ol1AsyncIter ... t act ∈ [0, v_safe]` holds
    for **ALL `t ∈ ℕ`** with zero multi-rate overshoot. -/
theorem r75_async_cbf_shunt_shield_all_time_actuator_envelope
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau v_safe : ℝ) (act : Fin N)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hr : ∀ t : ℕ, 0 ≤ r t act ∧ r t act ≤ 1)
    (hz0 : 0 ≤ z0 act ∧ z0 act ≤ v_safe)
    (hstep_cap : ∀ t : ℕ, S t act = true →
      0 ≤ ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) act ∧
      ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) act ≤ v_safe) :
    ∀ t : ℕ,
      0 ≤ ol1AsyncIter g gL tau G S r u z0 t act ∧
      ol1AsyncIter g gL tau G S r u z0 t act ≤ v_safe := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hs : S t act = true
    · rw [if_pos hs]
      have hrt := hr t
      have hcap := hstep_cap t hs
      have h1mr : 0 ≤ 1 - r t act := by linarith
      refine ⟨by nlinarith, ?_⟩
      calc (1 - r t act) * ol1AsyncIter g gL tau G S r u z0 t act +
              r t act * ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) act
          ≤ (1 - r t act) * v_safe + r t act * v_safe := by nlinarith
        _ = v_safe := by ring
    · rw [if_neg hs]
      exact ih

/-- **R75_05 (Closed-Form Minimal Integer CBF Shunt Synthesis Criterion — Layer C).**
    Exact necessary and sufficient lower bound (`↔`) on real/integer shunt multiplicity `d ≥ 0`
    guaranteeing `shrinkTau tau ((g S_max) / (gL + g (S_max + d z_haz))) ≤ v_safe`. -/
theorem r75_closed_form_minimal_integer_cbf_shunt_synthesis_iff
    (g gL tau S_max z_haz v_safe d : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hS : 0 < S_max) (hz : 0 < z_haz) (hv : 0 < v_safe) (hd : 0 ≤ d) :
    shrinkTau tau ((g * S_max) / (gL + g * (S_max + d * z_haz))) ≤ v_safe ↔
      (g * S_max * (1 - (v_safe + tau)) - gL * (v_safe + tau)) /
        (g * z_haz * (v_safe + tau)) ≤ d := by
  have hden : 0 < gL + g * (S_max + d * z_haz) := by positivity
  have hy_nn : 0 ≤ (g * S_max) / (gL + g * (S_max + d * z_haz)) :=
    div_nonneg (by positivity) hden.le
  have hden2 : 0 < g * z_haz * (v_safe + tau) := by positivity
  rw [shrinkTau_le_iff_of_nonneg htau hy_nn hv.le, div_le_iff₀ hden, div_le_iff₀ hden2]
  constructor <;> intro h <;> nlinarith

/-- **R75_06 (Planted-Fail Converse: Unshielded Nominal Controller Finite-Step Barrier Breach — Layer C).**
    Without the pure-shunt CBF safety shield (`d_cbf = 0` or under-sized), any saturating nominal
    goal-seeking velocity stream `v t ≥ v_min > 0` breaches the obstacle safety barrier
    `h(x_K) = x_obs - x_K < 0` at every horizon `K` with `x_obs - x0 < K * v_min`. -/
theorem r75_unshielded_nominal_controller_finite_step_barrier_breach_converse
    (x0 x_obs v_min : ℝ) (v : ℕ → ℝ) (K : ℕ)
    (hv_lb : ∀ t : ℕ, v_min ≤ v t)
    (hbreach : x_obs - x0 < (K : ℝ) * v_min) :
    let x_K := x0 + ((Finset.range K).sum v)
    x_obs - x_K < 0 := by
  dsimp only
  have hsum : (K : ℝ) * v_min ≤ (Finset.range K).sum v := by
    calc (K : ℝ) * v_min
        = (Finset.range K).sum (fun _ => v_min) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Finset.range K).sum v := Finset.sum_le_sum (fun t _ => hv_lb t)
  linarith

end Theia.Steering.Part18
