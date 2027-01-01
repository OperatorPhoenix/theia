import Mathlib
import Theia.Steering.Part12
import Arche.Phase.MinskyISA
import Arche.Core.Async

/-!
# `Theia.Steering.Part14` — One-Law Steering Foundations Rungs 56–59

Mechanizes `24` Wave-5 Selective `S_5` State-Space Models, Auxiliary-Loss-Free `Top-k` MoE Routing,
Pearl `do(X = x)` Structural Causal Counterfactuals & Autonomous Clockless 2-Counter Minsky
Universality theorems (`14` Layer-A `OneLawHypergraph` laws + `1` Layer-B `shrinkTau` law + `9`
Layer-C exact group / MoE / SCM / Minsky laws, `0 sorry`, standard axioms only, leaving
`OneLawSteeringFoundations{,Part2..Part12}.lean` line numbers permanently frozen):

1. **Rung 56 (`§1`):** Positive-cone input-selective SSM breaking the non-abelian `S_5` (`120`-state
   `NC^1`) state-tracking wall (`r56_*`, `6` theorems = `4 A + 0 B + 2 C`, crediting
   `r48_master_slave_ca_ring_freeze_eliminates_async_neighbor_overwrite` &
   `r12_compiled_positive_cone_nonneg_invariance`).
2. **Rung 57 (`§2`):** Auxiliary-loss-free continuous `k`-WTA (`Top-k`) sparse MoE router with
   fatigue-shunt load equalization (`r57_*`, `6` theorems = `3 A + 1 B + 2 C`, crediting
   `r3_conserved_fanout_gluing_basin_preservation`).
3. **Rung 58 (`§3`):** Pearl `do(X = x)` mutilated-graph pure-shunt surgery & 3-step counterfactual
   twin-network exactness (`r58_*`, `6` theorems = `4 A + 0 B + 2 C`, crediting
   `r4_hypergraph_gated_term_zero_collateral_on_inactive_gate`).
4. **Rung 59 (`§4`):** Autonomous (`u ≡ 0`) clockless positive-cone 2-counter Minsky universal
   register machine (`r59_*`, `6` theorems = `3 A + 0 B + 3 C`, crediting
   `r48_master_slave_ca_ring_freeze_eliminates_async_neighbor_overwrite`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part14
open Arche.Phase.MinskyISA
open Arche.Core.Async

open Real
open scoped BigOperators
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part06
open Theia.Steering.Part10
open Theia.Steering.Part12

/-! ## §1. Rung 56 — Positive-Cone Selective State-Space Model Breaking the Non-Abelian `S_5` Wall -/

/-- Single diagonal linear SSM transition `x_i ↦ a_i * x_i + b_i`. -/
def r56_diagSSMStep {d : ℕ} (a b x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => a i * x i + b i

/-- Multi-step diagonal linear SSM rollout under time-varying `(a_t, b_t)`. -/
def r56_diagSSMIter {d : ℕ} (a b : ℕ → Fin d → ℝ) (x0 : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x0
  | t + 1 => r56_diagSSMStep (a t) (b t) (r56_diagSSMIter a b x0 t)

private lemma r56_list_sum_eq_single {α : Type} [DecidableEq α] (l : List α) (f : α → ℝ) (a : α)
    (hnodup : l.Nodup) (hmem : a ∈ l) (hzero : ∀ x ∈ l, x ≠ a → f x = 0) :
    (l.map f).sum = f a := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hmem with rfl | hmem_tl
    · have htl_zero : (tl.map f).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
        exact hzero x (List.mem_cons_of_mem a hx) (fun hxa => hhd_not_mem (hxa ▸ hx))
      rw [htl_zero, add_zero]
    · have hhd_zero : f hd = 0 :=
        hzero hd List.mem_cons_self (fun h => hhd_not_mem (h ▸ hmem_tl))
      rw [hhd_zero, zero_add]
      exact ih htl_nodup hmem_tl (fun x hx hne => hzero x (List.mem_cons_of_mem hd hx) hne)

/-- **R56_01 (Diagonal Nonnegative SSM Monotone Order Trap & State-Swap Impossibility — Layer C).**
    In any `d`-dimensional diagonal nonnegative linear SSM (`∀ t i, 0 ≤ a t i`, e.g. Mamba / S4):
    1. Coordinate-wise ordering `x ≤ y` is preserved across all horizons `T ∈ ℕ`;
    2. Consequently, NO finite sequence of input tokens can ever transpose / swap two distinct
       comparable state vectors (`(∀ i, x i ≤ y i) ∧ ∃ i0, x i0 < y i0`). -/
theorem r56_diagonal_nonneg_ssm_monotone_order_and_swap_impossibility
    {d : ℕ} (a b : ℕ → Fin d → ℝ) (ha : ∀ (t : ℕ) (i : Fin d), 0 ≤ a t i) :
    (∀ (x y : Fin d → ℝ), (∀ i, x i ≤ y i) →
      ∀ (T : ℕ) (i : Fin d), r56_diagSSMIter a b x T i ≤ r56_diagSSMIter a b y T i) ∧
    (∀ (x y : Fin d → ℝ), (∀ i, x i ≤ y i) → (∃ i0 : Fin d, x i0 < y i0) →
      ¬ ∃ T : ℕ, r56_diagSSMIter a b x T = y ∧ r56_diagSSMIter a b y T = x) := by
  have hmono : ∀ (x y : Fin d → ℝ), (∀ i, x i ≤ y i) →
      ∀ (T : ℕ) (i : Fin d), r56_diagSSMIter a b x T i ≤ r56_diagSSMIter a b y T i := by
    intro x y hxy T
    induction T with
    | zero => intro i; exact hxy i
    | succ t ih =>
      intro i
      simp only [r56_diagSSMIter, r56_diagSSMStep]
      have hm := mul_le_mul_of_nonneg_left (ih i) (ha t i)
      linarith
  refine ⟨hmono, ?_⟩
  intro x y hxy ⟨i0, hlt⟩ ⟨T, hxT, hyT⟩
  have hle := hmono x y hxy T i0
  rw [hxT, hyT] at hle
  linarith

/-- **R56_02 (Positive-Cone Selective SSM Zero-Decay Retention Across Arbitrary `T`-Step No-Op Gaps — Layer A).**
    Throughout ANY `T`-step distractor / No-Op gap where selective forget (`fgt_gate`) and selective
    write (`wr_gate`) remain `0`, every latched positive-cone SSM memory coordinate `m` (`Mem m`)
    remains bit-identically frozen at `z0 m` (`0.0` exponential decay and `0.0` distractor drift)
    across `ol1AsyncIter` for ALL `t ≤ T`, ALL subsets `S`, and ALL rates `r`. -/
theorem r56_selective_ssm_zero_decay_retention_across_noop_gap
    {N : ℕ} (G_hold : OneLawHypergraph N) (sel_edges : Fin N → List (OneLawTerm N))
    (Mem : Fin N → Prop)
    (g gL tau : ℝ) (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u_noop z0 : Fin N → ℝ) (fgt_gate wr_gate : Fin N) (T : ℕ)
    (hgated : ∀ m : Fin N, Mem m → ∀ e ∈ sel_edges m,
      fgt_gate ∈ e.factors ∨ wr_gate ∈ e.factors)
    (hfix : ∀ (z : Fin N → ℝ), (∀ m : Fin N, Mem m → z m = z0 m) →
      ∀ m : Fin N, Mem m → ol1Step g gL tau G_hold u_noop z m = z0 m) :
    let G_ssm : OneLawHypergraph N := ⟨fun i => sel_edges i ++ G_hold.incoming i⟩
    (∀ t < T,
      ol1AsyncIter g gL tau G_ssm S r (fun _ => u_noop) z0 t fgt_gate = 0 ∧
      ol1AsyncIter g gL tau G_ssm S r (fun _ => u_noop) z0 t wr_gate = 0) →
    ∀ t ≤ T, ∀ m : Fin N, Mem m →
      ol1AsyncIter g gL tau G_ssm S r (fun _ => u_noop) z0 t m = z0 m := by
  exact r48_master_slave_ca_ring_freeze_eliminates_async_neighbor_overwrite
    G_hold sel_edges Mem g gL tau S r u_noop z0 fgt_gate wr_gate T hgated hfix

/-- **R56_03 (Input-Selective Pure-Shunt Forget & Order-3 Selective Write Ignition — Layer A).**
    On `OneLawHypergraph N` (`0 < g, 0 < gL, 0 ≤ tau, 0 < theta, theta + tau < 1`):
    1. *Selective Pure-Shunt Forget:* Whenever `u v = 0`, `0 ≤ G.signedSum z v`, and active forget
       shunt load pulls `(g * G.signedSum z v) / (gL + g * G.denomSum z v) ≤ tau`, `ol1Step` erases
       `v` to exact `0` in one step;
    2. *Selective Order-3 Write Ignition:* On a cleared target slot `w` (`u w = 0`) receiving
       `[⟨TermSign.pos, m_wr, [wr_gate, tok, src]⟩]`, active coincidence `p = z wr_gate * (z tok * z src)`
       satisfying `gL * (theta + tau) / (1 - (theta + tau)) < g * m_wr * p` drives `ol1Step > theta`
       in one step. -/
theorem r56_selective_pure_shunt_forget_and_order3_write_ignition
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau theta : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta) (hceil : theta + tau < 1) :
    (∀ (u z : Fin N → ℝ) (v : Fin N),
      u v = 0 → 0 ≤ G.signedSum z v →
      (g * G.signedSum z v) / (gL + g * G.denomSum z v) ≤ tau →
      ol1Step g gL tau G u z v = 0) ∧
    (∀ (G_wr : OneLawHypergraph N) (u z : Fin N → ℝ) (w wr_gate tok src : Fin N) (m_wr : ℕ),
      G_wr.incoming w = [⟨TermSign.pos, m_wr, [wr_gate, tok, src]⟩] →
      u w = 0 →
      gL * (theta + tau) / (1 - (theta + tau)) < g * (m_wr : ℝ) * (z wr_gate * (z tok * z src)) →
      theta < ol1Step g gL tau G_wr u z w) := by
  refine ⟨?_, ?_⟩
  · intro u z v huv hS_nn hle
    have hD_nn : 0 ≤ G.denomSum z v := denomSum_nonneg G z v
    have hden : 0 < gL + g * G.denomSum z v := by nlinarith
    have hy_nn : 0 ≤ (g * G.signedSum z v) / (gL + g * G.denomSum z v) :=
      div_nonneg (mul_nonneg hg.le hS_nn) hden.le
    unfold ol1Step ol1Target
    rw [huv, abs_zero, add_zero, zero_add]
    unfold shrinkTau
    rw [if_neg (not_lt.2 hle), if_neg (by linarith)]
  · intro G_wr u z w wr_gate tok src m_wr hinc huw hdrive
    set p := z wr_gate * (z tok * z src)
    have h1mr : 0 < 1 - (theta + tau) := by linarith
    have hthresh_pos : 0 < gL * (theta + tau) / (1 - (theta + tau)) :=
      div_pos (mul_pos hgL (by linarith)) h1mr
    have hgmp_pos : 0 < g * (m_wr : ℝ) * p := lt_trans hthresh_pos hdrive
    have hmp_nn : 0 ≤ (m_wr : ℝ) := Nat.cast_nonneg m_wr
    have hp_nn : 0 ≤ p := by
      by_contra hneg
      have hneg' : p < 0 := lt_of_not_ge hneg
      have : g * (m_wr : ℝ) * p ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le hmp_nn) hneg'.le
      linarith
    have hS : G_wr.signedSum z w = (m_wr : ℝ) * p := by
      unfold OneLawHypergraph.signedSum
      rw [hinc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        TermSign.toReal, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one]
      dsimp only [p]
      ring
    have hD : G_wr.denomSum z w = (m_wr : ℝ) * p := by
      unfold OneLawHypergraph.denomSum
      rw [hinc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one]
      have heq : z wr_gate * (z tok * z src) = p := rfl
      rw [heq, abs_of_nonneg hp_nn]
    have hden : 0 < gL + g * ((m_wr : ℝ) * p) := by linarith
    have hy_gt : theta + tau < (g * ((m_wr : ℝ) * p)) / (gL + g * ((m_wr : ℝ) * p)) := by
      rw [div_lt_iff₀ h1mr] at hdrive
      rw [lt_div_iff₀ hden]
      linarith
    unfold ol1Step ol1Target
    rw [huw, abs_zero, add_zero, zero_add, hS, hD]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **R56_04 (Pure-Excitatory Order-3 Permutation Matrix Routing Exact Group Product `σ * π` — Layer A).**
    On `OneLawHypergraph N`, let Master slots `M b i` encode permutation `perm_cur : Equiv.Perm (Fin K)`
    (`z (M b i) = if i = perm_cur b then z_hi else 0`), token wires `U i j` encode `perm_tok : Equiv.Perm (Fin K)`
    (`z (U i j) = if j = perm_tok i then z_tok else 0`), and Slave slot `S_slot b j` receive ONLY the
    `K` pure-excitatory (`s = +1`) Order-3 hyperedges `(gate, U i j, M b i)` (`i ∈ List.finRange K`, `u = 0`).
    Then across ALL `K` (including `K = 5`, `|S_5| = 120`):
    1. When `z gate = 0` (No-Op), `ol1Step g gL tau G u z (S_slot b j) = 0`;
    2. Off-permutation slots `j ≠ (perm_tok * perm_cur) b` output exact `ol1Step = 0` (`0.0` cross-talk);
    3. Active group-product slots `j = (perm_tok * perm_cur) b` achieve exact `K`-independent target
       `(g * m_p * (z gate * (z_tok * z_hi))) / (gL + g * m_p * (z gate * (z_tok * z_hi)))`. -/
theorem r56_positive_cone_order3_permutation_routing_exact_group_product
    {N K : ℕ} (G : OneLawHypergraph N) (perm_cur perm_tok : Equiv.Perm (Fin K))
    (M U S_slot : Fin K → Fin K → Fin N) (gate : Fin N) (m_p : ℕ)
    (g gL tau z_tok z_hi : ℝ) (u z : Fin N → ℝ)
    (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hgate_nn : 0 ≤ z gate) (hztok_nn : 0 ≤ z_tok) (hzhi_nn : 0 ≤ z_hi)
    (hM : ∀ b i : Fin K, z (M b i) = if i = perm_cur b then z_hi else 0)
    (hU : ∀ i j : Fin K, z (U i j) = if j = perm_tok i then z_tok else 0)
    (hinc : ∀ b j : Fin K, G.incoming (S_slot b j) =
      (List.finRange K).map (fun i => (⟨TermSign.pos, m_p, [gate, U i j, M b i]⟩ : OneLawTerm N)))
    (hu0 : ∀ b j : Fin K, u (S_slot b j) = 0) :
    ∀ b j : Fin K,
      (z gate = 0 → ol1Step g gL tau G u z (S_slot b j) = 0) ∧
      (j ≠ (perm_tok * perm_cur) b → ol1Step g gL tau G u z (S_slot b j) = 0) ∧
      (j = (perm_tok * perm_cur) b →
        ol1Target g gL G u z (S_slot b j) =
          (g * (m_p : ℝ) * (z gate * (z_tok * z_hi))) /
            (gL + g * (m_p : ℝ) * (z gate * (z_tok * z_hi)))) := by
  intro b j
  refine ⟨?_, ?_, ?_⟩
  · intro hz0
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z (S_slot b j) (hu0 b j) ?_
    intro e he _
    rw [hinc b j, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    exact ⟨gate, by simp, hz0⟩
  · intro hj_ne
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z (S_slot b j) (hu0 b j) ?_
    intro e he _
    rw [hinc b j, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    by_cases hi : i = perm_cur b
    · refine ⟨U i j, by simp, ?_⟩
      rw [hU i j, if_neg]
      intro hjeq
      apply hj_ne
      simpa [Equiv.Perm.mul_apply, hi] using hjeq
    · refine ⟨M b i, by simp, ?_⟩
      rw [hM b i, if_neg hi]
  · intro hj_eq
    have hj_tok : j = perm_tok (perm_cur b) := by simpa [Equiv.Perm.mul_apply] using hj_eq
    have hS : G.signedSum z (S_slot b j) = (m_p : ℝ) * (z gate * (z_tok * z_hi)) := by
      unfold OneLawHypergraph.signedSum
      rw [hinc b j, List.map_map]
      have hsingle := r56_list_sum_eq_single (List.finRange K)
        ((fun e : OneLawTerm N => e.sign.toReal * (e.mult : ℝ) * e.evalProd z) ∘
          fun i : Fin K => (⟨TermSign.pos, m_p, [gate, U i j, M b i]⟩ : OneLawTerm N))
        (perm_cur b) (List.nodup_finRange K) (List.mem_finRange (perm_cur b))
        (fun i _ hi_ne => by
          simp only [Function.comp_apply, OneLawTerm.evalProd, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, hM b i, if_neg hi_ne, mul_zero])
      rw [hsingle]
      simp only [Function.comp_apply, TermSign.toReal, OneLawTerm.evalProd, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, hM b (perm_cur b), ↓reduceIte]
      rw [hU (perm_cur b) j, if_pos hj_tok]
      ring
    have hD : G.denomSum z (S_slot b j) = (m_p : ℝ) * (z gate * (z_tok * z_hi)) := by
      unfold OneLawHypergraph.denomSum
      rw [hinc b j, List.map_map]
      have hsingle := r56_list_sum_eq_single (List.finRange K)
        ((fun e : OneLawTerm N => (e.mult : ℝ) * |e.evalProd z|) ∘
          fun i : Fin K => (⟨TermSign.pos, m_p, [gate, U i j, M b i]⟩ : OneLawTerm N))
        (perm_cur b) (List.nodup_finRange K) (List.mem_finRange (perm_cur b))
        (fun i _ hi_ne => by
          simp only [Function.comp_apply, OneLawTerm.evalProd, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, hM b i, if_neg hi_ne, mul_zero, abs_zero])
      rw [hsingle]
      simp only [Function.comp_apply, OneLawTerm.evalProd, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, hM b (perm_cur b), ↓reduceIte]
      rw [hU (perm_cur b) j, if_pos hj_tok]
      have hp_nn : 0 ≤ z gate * (z_tok * z_hi) :=
        mul_nonneg hgate_nn (mul_nonneg hztok_nn hzhi_nn)
      rw [abs_of_nonneg hp_nn]
    have _ := hgL
    unfold ol1Target
    rw [hu0 b j, abs_zero, add_zero, zero_add, hS, hD]
    ring

/-- Canonical `S_5` transposition `(0 1)` on `Fin 5`. -/
def r56_swap01 : Equiv.Perm (Fin 5) := Equiv.swap 0 1

/-- Canonical `S_5` 3-cycle `(0 1 2)` (`0 ↦ 1 ↦ 2 ↦ 0`) on `Fin 5`. -/
def r56_rot012 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Left-to-right token stream group composition `w.foldl (fun p s => s * p) 1`. -/
def r56_permWordEval {K : ℕ} (w : List (Equiv.Perm (Fin K))) : Equiv.Perm (Fin K) :=
  w.foldl (fun p s => s * p) 1

/-- **R56_05 (Non-Abelian `S_5` (`|S_5| = 120`) Word Separation vs. Abelian Diagonal Scalar Collapse — Layer C).**
    Proves `|S_5| = 120`, proves that `r56_permWordEval` strictly separates non-commuting token streams
    `[r56_rot012, r56_swap01]` (`0 ↦ 0`) and `[r56_swap01, r56_rot012]` (`0 ↦ 2`), and proves that ANY
    diagonal scalar-multiplier recurrence `x ↦ a(tok) * x` assigns identical outputs to `[t1, t2]` and `[t2, t1]`. -/
theorem r56_s5_nonabelian_120_state_word_separation_vs_abelian_diagonal_collapse :
    Fintype.card (Equiv.Perm (Fin 5)) = 120 ∧
    (r56_permWordEval [r56_rot012, r56_swap01]) 0 = 0 ∧
    (r56_permWordEval [r56_swap01, r56_rot012]) 0 = 2 ∧
    r56_permWordEval [r56_rot012, r56_swap01] ≠ r56_permWordEval [r56_swap01, r56_rot012] ∧
    (∀ {α : Type} (a : α → ℝ) (x0 : ℝ) (t1 t2 : α),
      [t1, t2].foldl (fun x tok => a tok * x) x0 =
        [t2, t1].foldl (fun x tok => a tok * x) x0) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hw1 : (r56_permWordEval [r56_rot012, r56_swap01]) 0 = 0 := by decide
  have hw2 : (r56_permWordEval [r56_swap01, r56_rot012]) 0 = 2 := by decide
  have hne : r56_permWordEval [r56_rot012, r56_swap01] ≠
      r56_permWordEval [r56_swap01, r56_rot012] := by
    intro heq
    have h0 : (r56_permWordEval [r56_rot012, r56_swap01]) 0 =
        (r56_permWordEval [r56_swap01, r56_rot012]) 0 := congrArg (fun p => p 0) heq
    rw [hw1, hw2] at h0
    exact absurd h0 (by decide)
  refine ⟨hcard, hw1, hw2, hne, ?_⟩
  intro α a x0 t1 t2
  simp only [List.foldl]
  ring

/-- **R56_06 (Positive-Cone Selective SSM All-Time `[0, 1)` Async Spectral Stability vs. Linear Blow-Up — Layer A).**
    1. Every pure positive-cone (`e.sign ≠ TermSign.neg`) `OneLawHypergraph N` keeps `ol1AsyncIter`
       strictly enclosed inside `[0, 1)^N` across **all horizons `t ∈ ℕ`, all schedules `S`, and all
       rates `r ∈ [0, 1]`** (crediting & lifting `r12_compiled_positive_cone_nonneg_invariance`);
    2. Conversely, any unconstrained linear recurrence `h_t = lam^t * h0` with spectral radius
       `lam > 1` and `h0 > 0` exceeds every finite bound `M : ℝ`. -/
theorem r56_positive_cone_ssm_all_time_unit_box_stability_vs_linear_blowup
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1)
    (hposG : ∀ (i : Fin N), ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    (∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧ ol1AsyncIter g gL tau G S r u z0 t i < 1) ∧
    (∀ (lam h0 M : ℝ), 1 < lam → 0 < h0 → ∃ t : ℕ, M < lam ^ t * h0) := by
  refine ⟨?_, ?_⟩
  · intro t
    induction t with
    | zero => exact hz0
    | succ t ih =>
      intro i
      simp only [ol1AsyncIter, ol1AsyncStep]
      by_cases hSi : S t i
      · simp only [hSi, ↓reduceIte]
        have hstep := r12_compiled_positive_cone_nonneg_invariance
          G g gL tau (u t) (ol1AsyncIter g gL tau G S r u z0 t)
          hg hgL htau (hu t) (fun j => (ih j).1) hposG i
        obtain ⟨hr0, hr1⟩ := hr t i
        obtain ⟨hz_nn, hz_lt1⟩ := ih i
        refine ⟨by nlinarith [hstep.1], ?_⟩
        by_cases hr_pos : 0 < r t i
        · nlinarith [hstep.2]
        · have hr_eq0 : r t i = 0 := le_antisymm (not_lt.1 hr_pos) hr0
          rw [hr_eq0]
          linarith
      · simp only [Bool.not_eq_true] at hSi
        simp only [hSi, Bool.false_eq_true, ↓reduceIte]
        exact ih i
  · intro lam h0 M hlam hh0
    set d := lam - 1
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * d ≤ lam ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hlam_eq : lam = 1 + d := by dsimp only [d]; ring
        have hmul : (1 + (n : ℝ) * d) * (1 + d) ≤ lam ^ n * (1 + d) :=
          mul_le_mul_of_nonneg_right ihn (by linarith)
        have hexp : 1 + ((n + 1 : ℕ) : ℝ) * d ≤ (1 + (n : ℝ) * d) * (1 + d) := by
          push_cast
          nlinarith [sq_nonneg d]
        calc 1 + ((n + 1 : ℕ) : ℝ) * d
            ≤ (1 + (n : ℝ) * d) * (1 + d) := hexp
          _ ≤ lam ^ n * (1 + d) := hmul
          _ = lam ^ (n + 1) := by rw [pow_succ, ← hlam_eq]
    use Nat.ceil (|M| / (h0 * d)) + 1
    set K_t := Nat.ceil (|M| / (h0 * d)) + 1
    have hceil_le : |M| / (h0 * d) ≤ (Nat.ceil (|M| / (h0 * d)) : ℝ) := Nat.le_ceil _
    have hKt_gt : |M| / (h0 * d) < (K_t : ℝ) := by
      dsimp only [K_t]; push_cast; linarith
    have hMd : |M| < (K_t : ℝ) * (h0 * d) := (div_lt_iff₀ (mul_pos hh0 hd_pos)).1 hKt_gt
    have hM_le_abs : M ≤ |M| := le_abs_self M
    have hstep1 := mul_le_mul_of_nonneg_right (hbern K_t) hh0.le
    nlinarith

/-! ## §2. Rung 57 — Auxiliary-Loss-Free Continuous `k`-WTA Sparse `MoE` Router & Fatigue Shunt -/

private lemma shrinkTau_nonneg_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma r57_shrinkTau_lipschitz_nonneg {tau x y : ℝ} (htau : 0 ≤ tau) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |shrinkTau tau x - shrinkTau tau y| ≤ |x - y| := by
  unfold shrinkTau
  split_ifs <;> (rw [abs_le]; constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)])

/-- **R57_01 (Discontinuous `Top-1` Jump vs. Globally `(1 / gL)`-Lipschitz Positive-Cone MoE Gate — Layer B).**
    Discrete `Top-1` selection jumps by `1` across any tie `c ± eps` (`eps > 0`), whereas the
    positive-cone `shrinkTau` MoE gate `u ↦ shrinkTau tau (u / (gL + u + D_inh))` is globally
    `(1 / gL)`-Lipschitz continuous across all `u, v ≥ 0`. -/
theorem r57_discontinuous_top1_jump_vs_lipschitz_positive_cone_moe_gate
    (gL D_inh tau : ℝ) (hgL : 0 < gL) (hD : 0 ≤ D_inh) (htau : 0 ≤ tau) :
    let top1 : ℝ → ℝ → ℝ := fun u1 u2 => if u2 < u1 then 1 else 0
    let pcGate : ℝ → ℝ := fun u => shrinkTau tau (u / (gL + u + D_inh))
    (∀ (c eps : ℝ), 0 < eps → |top1 (c + eps) c - top1 (c - eps) c| = 1) ∧
    (∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → |pcGate u - pcGate v| ≤ |u - v| / gL) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro c eps heps
    have h1 : c < c + eps := by linarith
    have h2 : ¬ (c < c - eps) := by linarith
    rw [if_pos h1, if_neg h2]
    norm_num
  · intro u v hu hv
    set c := gL + D_inh
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hdu : 0 < gL + u + D_inh := by linarith
    have hdv : 0 < gL + v + D_inh := by linarith
    have hstep1 := r57_shrinkTau_lipschitz_nonneg htau
      (div_nonneg hu hdu.le) (div_nonneg hv hdv.le)
    have hdiff : u / (gL + u + D_inh) - v / (gL + v + D_inh) =
        (c * (u - v)) / ((gL + u + D_inh) * (gL + v + D_inh)) := by
      dsimp only [c]
      field_simp [hdu.ne', hdv.ne']
      ring
    have hstep2 : |u / (gL + u + D_inh) - v / (gL + v + D_inh)| ≤ |u - v| / gL := by
      rw [hdiff, abs_div, abs_mul, abs_of_pos hc_pos, abs_of_pos (mul_pos hdu hdv)]
      rw [div_le_div_iff₀ (mul_pos hdu hdv) hgL]
      have hprod_ge : c * gL ≤ (gL + u + D_inh) * (gL + v + D_inh) := by
        dsimp only [c]
        nlinarith [mul_nonneg hu hv]
      nlinarith [abs_nonneg (u - v)]
    exact hstep1.trans hstep2

/-- **R57_02 (Shared-Pool `k`-WTA Exact `Top-k` Support Sparsity & Rank Order Without `argsort` — Layer A).**
    On `OneLawHypergraph N`, let `M` experts `exp j` each receive token affinity `u (exp j) ≥ 0` and
    shared inhibition shunt `[⟨TermSign.zero, m_inh, [pool]⟩]` (`0 ≤ tau < 1`, `0 ≤ z pool`).
    With effective threshold `u_thr = (tau / (1 - tau)) * (gL + g * m_inh * z pool)`:
    1. Sub-threshold experts (`u (exp j) ≤ u_thr`) snap to **exact `0.0`** (`ol1Step = 0`);
    2. Super-threshold winners (`u_thr < u (exp j)`) fire strictly `> 0`;
    3. Strict affinity ranking among active winners is preserved. -/
theorem r57_shared_pool_kwta_exact_topk_sparsity_and_rank_order
    {N M : ℕ} (G : OneLawHypergraph N) (exp : Fin M → Fin N) (pool : Fin N) (m_inh : ℕ)
    (g gL tau : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (htau1 : tau < 1)
    (hzpool : 0 ≤ z pool) (hu : ∀ j : Fin M, 0 ≤ u (exp j))
    (hinc : ∀ j : Fin M, G.incoming (exp j) = [⟨TermSign.zero, m_inh, [pool]⟩]) :
    let D_pool := g * (m_inh : ℝ) * z pool
    let u_thr := (tau / (1 - tau)) * (gL + D_pool)
    (∀ j : Fin M, u (exp j) ≤ u_thr → ol1Step g gL tau G u z (exp j) = 0) ∧
    (∀ j : Fin M, u_thr < u (exp j) → 0 < ol1Step g gL tau G u z (exp j)) ∧
    (∀ a b : Fin M, u_thr < u (exp a) → u (exp a) < u (exp b) →
      ol1Step g gL tau G u z (exp a) < ol1Step g gL tau G u z (exp b)) := by
  dsimp only
  set D_pool := g * (m_inh : ℝ) * z pool
  have hDp_nn : 0 ≤ D_pool := mul_nonneg (mul_nonneg hg (Nat.cast_nonneg m_inh)) hzpool
  have h1mt : 0 < 1 - tau := by linarith
  have hbase_pos : 0 < gL + D_pool := by linarith
  have hTarget : ∀ j : Fin M, ol1Target g gL G u z (exp j) =
      u (exp j) / (gL + u (exp j) + D_pool) := by
    intro j
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc j]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, zero_mul, mul_zero, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg (hu j), abs_of_nonneg hzpool]
    dsimp only [D_pool]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro j hle
    unfold ol1Step
    rw [hTarget j]
    have hden : 0 < gL + u (exp j) + D_pool := by linarith [hu j]
    have hy_nn : 0 ≤ u (exp j) / (gL + u (exp j) + D_pool) := div_nonneg (hu j) hden.le
    have hy_le : u (exp j) / (gL + u (exp j) + D_pool) ≤ tau := by
      rw [div_le_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_right hle h1mt.le
      have hcancel : (tau / (1 - tau)) * (gL + D_pool) * (1 - tau) = tau * (gL + D_pool) := by
        field_simp [h1mt.ne']
      rw [hcancel] at hmul
      linarith
    unfold shrinkTau
    rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
  · intro j hgt
    unfold ol1Step
    rw [hTarget j]
    have hden : 0 < gL + u (exp j) + D_pool := by linarith [hu j]
    have hy_gt : tau < u (exp j) / (gL + u (exp j) + D_pool) := by
      rw [lt_div_iff₀ hden]
      have hmul := mul_lt_mul_of_pos_right hgt h1mt
      have hcancel : (tau / (1 - tau)) * (gL + D_pool) * (1 - tau) = tau * (gL + D_pool) := by
        field_simp [h1mt.ne']
      rw [hcancel] at hmul
      linarith
    unfold shrinkTau
    rw [if_pos hy_gt]
    linarith
  · intro a b ha_gt hab
    have hb_gt : (tau / (1 - tau)) * (gL + D_pool) < u (exp b) := lt_trans ha_gt hab
    have hda : 0 < gL + u (exp a) + D_pool := by linarith [hu a]
    have hdb : 0 < gL + u (exp b) + D_pool := by linarith [hu b]
    have hya : tau < u (exp a) / (gL + u (exp a) + D_pool) := by
      rw [lt_div_iff₀ hda]
      have hmul := mul_lt_mul_of_pos_right ha_gt h1mt
      have hcancel : (tau / (1 - tau)) * (gL + D_pool) * (1 - tau) = tau * (gL + D_pool) := by
        field_simp [h1mt.ne']
      rw [hcancel] at hmul
      linarith
    have hyb : tau < u (exp b) / (gL + u (exp b) + D_pool) := by
      rw [lt_div_iff₀ hdb]
      have hmul := mul_lt_mul_of_pos_right hb_gt h1mt
      have hcancel : (tau / (1 - tau)) * (gL + D_pool) * (1 - tau) = tau * (gL + D_pool) := by
        field_simp [h1mt.ne']
      rw [hcancel] at hmul
      linarith
    unfold ol1Step
    rw [hTarget a, hTarget b]
    unfold shrinkTau
    rw [if_pos hya, if_pos hyb]
    have hlt_y : u (exp a) / (gL + u (exp a) + D_pool) < u (exp b) / (gL + u (exp b) + D_pool) := by
      rw [div_lt_div_iff₀ hda hdb]
      nlinarith
    linarith

/-- **R57_03 (`Top-k` Active Budget Upper Bound & `R3_05` Backbone Basin Preservation — Layer A).**
    Across ANY `M`-expert router where experts outside active winner set `W : Finset (Fin M)` sit at
    `ol1Step = 0`, total downstream back-load `B_tot = ∑ j : Fin M, b * ol1Step (exp j)` is bounded
    by `W.card * b` independent of `M`, preserving any shared memory peg (`ms`) inside `[1/2, 1)`
    whenever `W.card * b < ms / 4 - gL / g` (crediting & calling `r3_conserved_fanout_gluing_basin_preservation`). -/
theorem r57_topk_active_budget_conserves_r3_05_backbone_peg_basin
    {N M : ℕ} (G : OneLawHypergraph N) (exp : Fin M → Fin N) (W : Finset (Fin M))
    (g gL tau ms b : ℝ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hms : 0 < ms) (hb : 0 ≤ b)
    (hstep_nn : ∀ j : Fin M, 0 ≤ ol1Step g gL tau G u z (exp j))
    (hsparse : ∀ j : Fin M, j ∉ W → ol1Step g gL tau G u z (exp j) = 0) :
    let B_tot := ∑ j : Fin M, b * ol1Step g gL tau G u z (exp j)
    B_tot ≤ (W.card : ℝ) * b ∧
    ((W.card : ℝ) * b < ms / 4 - gL / g →
      1 / 2 < (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + B_tot))) := by
  dsimp only
  set B_tot := ∑ j : Fin M, b * ol1Step g gL tau G u z (exp j)
  have hB_nn : 0 ≤ B_tot :=
    Finset.sum_nonneg fun j _ => mul_nonneg hb (hstep_nn j)
  have hsplit : B_tot = ∑ j ∈ W, b * ol1Step g gL tau G u z (exp j) := by
    dsimp only [B_tot]
    rw [← Finset.sum_subset (Finset.subset_univ W)]
    intro j _ hjnot
    rw [hsparse j hjnot, mul_zero]
  have hB_le : B_tot ≤ (W.card : ℝ) * b := by
    rw [hsplit]
    calc ∑ j ∈ W, b * ol1Step g gL tau G u z (exp j)
        ≤ ∑ _j ∈ W, b * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hlt1 : ol1Step g gL tau G u z (exp j) < 1 :=
            (le_abs_self _).trans_lt (ol1Step_abs_lt_one g gL tau hg.le hgL htau G u z (exp j))
          exact mul_le_mul_of_nonneg_left hlt1.le hb
      _ = (W.card : ℝ) * b := by simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hB_le, fun hbudget => ?_⟩
  exact (r3_conserved_fanout_gluing_basin_preservation g gL ms B_tot hg hgL hms hB_nn).1
    (lt_of_le_of_lt hB_le hbudget)

/-- Unshunted positive-feedback expert specialization update (`a ↦ a + eta * gate(a)`). -/
noncomputable def r57_unshuntedAffIter (gL D_pool tau eta : ℝ) (a0 : ℝ) : ℕ → ℝ
  | 0 => a0
  | t + 1 =>
    let cur := r57_unshuntedAffIter gL D_pool tau eta a0 t
    cur + eta * shrinkTau tau (cur / (gL + cur + D_pool))

/-- **R57_04 (Unshunted Rich-Get-Richer Dead-Expert Monopolization Pathology — Layer C).**
    Without homeostatic fatigue shunts, any rival expert starting at or below the shared inhibition
    threshold `a_rival ≤ (tau / (1 - tau)) * (gL + D_pool)` receives exact `0` activation and stays
    frozen forever (`dead expert`), while an incumbent `a_win > u_thr` grows strictly every token. -/
theorem r57_unshunted_rich_get_richer_dead_expert_monopolization
    (gL D_pool tau eta a_rival a_win : ℝ)
    (hgL : 0 < gL) (hD : 0 ≤ D_pool) (htau0 : 0 ≤ tau) (htau1 : tau < 1) (heta : 0 < eta)
    (hriv_nn : 0 ≤ a_rival)
    (hriv_le : a_rival ≤ (tau / (1 - tau)) * (gL + D_pool))
    (hwin_gt : (tau / (1 - tau)) * (gL + D_pool) < a_win) :
    (∀ t : ℕ, r57_unshuntedAffIter gL D_pool tau eta a_rival t = a_rival) ∧
    (∀ t : ℕ, a_win ≤ r57_unshuntedAffIter gL D_pool tau eta a_win t ∧
      r57_unshuntedAffIter gL D_pool tau eta a_win t <
        r57_unshuntedAffIter gL D_pool tau eta a_win (t + 1)) := by
  have h1mt : 0 < 1 - tau := by linarith
  refine ⟨?_, ?_⟩
  · intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [r57_unshuntedAffIter, ih]
      have hden : 0 < gL + a_rival + D_pool := by linarith
      have hy_nn : 0 ≤ a_rival / (gL + a_rival + D_pool) := div_nonneg hriv_nn hden.le
      have hy_le : a_rival / (gL + a_rival + D_pool) ≤ tau := by
        rw [div_le_iff₀ hden]
        have hmul := mul_le_mul_of_nonneg_right hriv_le h1mt.le
        have hcancel : (tau / (1 - tau)) * (gL + D_pool) * (1 - tau) = tau * (gL + D_pool) := by
          field_simp [h1mt.ne']
        rw [hcancel] at hmul
        linarith
      unfold shrinkTau
      rw [if_neg (not_lt.2 hy_le), if_neg (by linarith), mul_zero, add_zero]
  · have hge : ∀ t : ℕ, a_win ≤ r57_unshuntedAffIter gL D_pool tau eta a_win t := by
      intro t
      induction t with
      | zero => exact le_refl a_win
      | succ t ih =>
        simp only [r57_unshuntedAffIter]
        set cur := r57_unshuntedAffIter gL D_pool tau eta a_win t
        have hcur_gt : (tau / (1 - tau)) * (gL + D_pool) < cur := lt_of_lt_of_le hwin_gt ih
        have hthr_nn : 0 ≤ (tau / (1 - tau)) * (gL + D_pool) :=
          mul_nonneg (div_nonneg htau0 h1mt.le) (by linarith)
        have hden : 0 < gL + cur + D_pool := by linarith
        have hy_nn : 0 ≤ cur / (gL + cur + D_pool) := div_nonneg (by linarith) hden.le
        have hsh_nn : 0 ≤ shrinkTau tau (cur / (gL + cur + D_pool)) :=
          shrinkTau_nonneg_of_nonneg htau0 hy_nn
        nlinarith
    intro t
    refine ⟨hge t, ?_⟩
    simp only [r57_unshuntedAffIter]
    set cur := r57_unshuntedAffIter gL D_pool tau eta a_win t
    have hcur_gt : (tau / (1 - tau)) * (gL + D_pool) < cur := lt_of_lt_of_le hwin_gt (hge t)
    have hthr_nn : 0 ≤ (tau / (1 - tau)) * (gL + D_pool) :=
      mul_nonneg (div_nonneg htau0 h1mt.le) (by linarith)
    have hden : 0 < gL + cur + D_pool := by linarith
    have hy_gt : tau < cur / (gL + cur + D_pool) := by
      rw [lt_div_iff₀ hden]
      have hmul := mul_lt_mul_of_pos_right hcur_gt h1mt
      have hcancel : (tau / (1 - tau)) * (gL + D_pool) * (1 - tau) = tau * (gL + D_pool) := by
        field_simp [h1mt.ne']
      rw [hcancel] at hmul
      linarith
    unfold shrinkTau
    rw [if_pos hy_gt]
    nlinarith

/-- **R57_05 (Auxiliary-Loss-Free Fatigue-Shunt Priority Inversion & Expert Turnover — Layer A).**
    On `OneLawHypergraph N`, even when incumbent `exp_w` has strictly higher raw affinity than
    challenger `exp_c` (`0 < u exp_c < u exp_w`), once `exp_w`'s homeostatic denominator fatigue
    `z fat_w` crosses the exact handoff threshold, `ol1Target` strictly inverts (`ol1Target exp_w < ol1Target exp_c`),
    recruiting `exp_c` with zero auxiliary gradient loss. -/
theorem r57_fatigue_shunt_priority_inversion_lossfree_expert_turnover
    {N : ℕ} (G : OneLawHypergraph N) (exp_w exp_c pool fat_w fat_c : Fin N) (m_inh m_fat : ℕ)
    (g gL : ℝ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hmfat : 1 ≤ m_fat)
    (hzpool : 0 ≤ z pool) (hzfw : 0 ≤ z fat_w) (hzfc : 0 ≤ z fat_c)
    (huc_pos : 0 < u exp_c) (_huw_gt : u exp_c < u exp_w)
    (hinc_w : G.incoming exp_w = [⟨TermSign.zero, m_inh, [pool]⟩, ⟨TermSign.zero, m_fat, [fat_w]⟩])
    (hinc_c : G.incoming exp_c = [⟨TermSign.zero, m_inh, [pool]⟩, ⟨TermSign.zero, m_fat, [fat_c]⟩])
    (hfat_thr :
      ((u exp_w - u exp_c) * (gL + g * (m_inh : ℝ) * z pool) +
        u exp_w * (g * (m_fat : ℝ) * z fat_c)) /
          (u exp_c * (g * (m_fat : ℝ))) < z fat_w) :
    ol1Target g gL G u z exp_w < ol1Target g gL G u z exp_c := by
  have huw_pos : 0 < u exp_w := lt_trans huc_pos _huw_gt
  have hmf_pos : (0 : ℝ) < (m_fat : ℝ) := Nat.cast_pos.2 (by omega)
  have hgmf_pos : 0 < g * (m_fat : ℝ) := mul_pos hg hmf_pos
  have huc_gmf_pos : 0 < u exp_c * (g * (m_fat : ℝ)) := mul_pos huc_pos hgmf_pos
  have hTw : ol1Target g gL G u z exp_w =
      u exp_w / (gL + u exp_w + g * ((m_inh : ℝ) * z pool + (m_fat : ℝ) * z fat_w)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc_w]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, zero_mul, mul_zero, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg huw_pos.le, abs_of_nonneg hzpool, abs_of_nonneg hzfw]
  have hTc : ol1Target g gL G u z exp_c =
      u exp_c / (gL + u exp_c + g * ((m_inh : ℝ) * z pool + (m_fat : ℝ) * z fat_c)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc_c]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, zero_mul, mul_zero, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg huc_pos.le, abs_of_nonneg hzpool, abs_of_nonneg hzfc]
  rw [hTw, hTc]
  have hdw : 0 < gL + u exp_w + g * ((m_inh : ℝ) * z pool + (m_fat : ℝ) * z fat_w) := by positivity
  have hdc : 0 < gL + u exp_c + g * ((m_inh : ℝ) * z pool + (m_fat : ℝ) * z fat_c) := by positivity
  rw [div_lt_iff₀ huc_gmf_pos] at hfat_thr
  rw [div_lt_div_iff₀ hdw hdc]
  nlinarith

/-- **R57_06 (Unique Homeostatic Fatigue Equilibrium Equalizing Heterogeneous Expert Affinities — Layer C).**
    For `M` experts with arbitrary heterogeneous affinities `u j ≥ (r_star / (1 - r_star)) * (gL + D_pool)`
    (`0 < r_star < 1`), `f_star j = (u j * (1 - r_star) / r_star - (gL + D_pool)) / (g * m_fat) ≥ 0`
    is the **unique** fatigue vector equalizing every expert's post-shunt routing target to `r_star`
    (`0.0` load variance), with `u a < u b → f_star a < f_star b`. -/
theorem r57_unique_fatigue_equilibrium_exact_heterogeneous_load_equalization
    {M : ℕ} (u : Fin M → ℝ) (g gL D_pool m_fat r_star : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hD : 0 ≤ D_pool) (hmfat : 0 < m_fat)
    (hr0 : 0 < r_star) (hr1 : r_star < 1)
    (hu_ge : ∀ j : Fin M, (r_star / (1 - r_star)) * (gL + D_pool) ≤ u j) :
    let f_star : Fin M → ℝ := fun j =>
      (u j * (1 - r_star) / r_star - (gL + D_pool)) / (g * m_fat)
    (∀ j : Fin M, 0 ≤ f_star j) ∧
    (∀ j : Fin M, u j / (gL + u j + D_pool + g * m_fat * f_star j) = r_star) ∧
    (∀ (j : Fin M) (f : ℝ), 0 ≤ f →
      u j / (gL + u j + D_pool + g * m_fat * f) = r_star → f = f_star j) ∧
    (∀ a b : Fin M, u a < u b → f_star a < f_star b) := by
  dsimp only
  have h1mr : 0 < 1 - r_star := by linarith
  have hgmf : 0 < g * m_fat := mul_pos hg hmfat
  have hu_pos : ∀ j : Fin M, 0 < u j := by
    intro j
    have hthr_pos : 0 < (r_star / (1 - r_star)) * (gL + D_pool) :=
      mul_pos (div_pos hr0 h1mr) (by linarith)
    exact lt_of_lt_of_le hthr_pos (hu_ge j)
  have hf_nn : ∀ j : Fin M,
      0 ≤ (u j * (1 - r_star) / r_star - (gL + D_pool)) / (g * m_fat) := by
    intro j
    refine div_nonneg ?_ hgmf.le
    have hfac_pos : 0 < (1 - r_star) / r_star := div_pos h1mr hr0
    have h1 := mul_le_mul_of_nonneg_right (hu_ge j) hfac_pos.le
    have hcancel : (r_star / (1 - r_star)) * (gL + D_pool) * ((1 - r_star) / r_star) =
        gL + D_pool := by
      field_simp [hr0.ne', h1mr.ne']
    rw [hcancel] at h1
    have hrew : u j * ((1 - r_star) / r_star) = u j * (1 - r_star) / r_star := by ring
    linarith
  refine ⟨hf_nn, ?_, ?_, ?_⟩
  · intro j
    have hcancel : g * m_fat *
        ((u j * (1 - r_star) / r_star - (gL + D_pool)) / (g * m_fat)) =
        u j * (1 - r_star) / r_star - (gL + D_pool) :=
      mul_div_cancel₀ _ hgmf.ne'
    rw [hcancel]
    have hden_eq : gL + u j + D_pool + (u j * (1 - r_star) / r_star - (gL + D_pool)) =
        u j / r_star := by
      field_simp [hr0.ne']; ring
    rw [hden_eq]
    have huj : u j ≠ 0 := (hu_pos j).ne'
    field_simp [huj, hr0.ne']
  · intro j f hf_nn heq
    have huj_pos := hu_pos j
    have hden : 0 < gL + u j + D_pool + g * m_fat * f := by positivity
    rw [div_eq_iff hden.ne'] at heq
    have hsolve : g * m_fat * f = u j * (1 - r_star) / r_star - (gL + D_pool) := by
      field_simp [hr0.ne']
      nlinarith
    rw [eq_div_iff hgmf.ne', mul_comm]
    exact hsolve
  · intro a b hab
    have hfac : 0 < (1 - r_star) / r_star := div_pos h1mr hr0
    refine div_lt_div_of_pos_right ?_ hgmf
    have hlt_mul : u a * ((1 - r_star) / r_star) < u b * ((1 - r_star) / r_star) :=
      mul_lt_mul_of_pos_right hab hfac
    have ha_rew : u a * ((1 - r_star) / r_star) = u a * (1 - r_star) / r_star := by ring
    have hb_rew : u b * ((1 - r_star) / r_star) = u b * (1 - r_star) / r_star := by ring
    linarith

/-! ## §3. Rung 58 — Pearl `do(X = x)` Mutilated-Graph Pure-Shunt Surgery & Counterfactual Exactness -/

/-- Pearl's structural graph-mutilation operator `G_{\overline{X}}`: severs all incoming parent
    hyperedges into `X` while leaving every other coordinate's causal mechanism untouched. -/
def r58_mutilate {N : ℕ} (G : OneLawHypergraph N) (X : Fin N) : OneLawHypergraph N :=
  ⟨fun i => if i = X then [] else G.incoming i⟩

/-- Canonical 3-node pure positive-cone confounded medical hypergraph (`0 = U_conf`, `1 = X`, `2 = Y`):
    severity `0` excites prescription `1` and adverse outcome `2`; treatment `1` divisively shunts `2`. -/
def r58_confoundedMedGraph (m_ux m_uy m_cure : ℕ) : OneLawHypergraph 3 :=
  ⟨fun i =>
    if i = 1 then [⟨TermSign.pos, m_ux, [0]⟩]
    else if i = 2 then [⟨TermSign.pos, m_uy, [0]⟩, ⟨TermSign.zero, m_cure, [1]⟩]
    else []⟩

/-- **R58_01 (Confounded Backdoor Sign Reversal vs. True `do(X)` Causal Effect on `OneLawHypergraph 3` — Layer A).**
    On `r58_confoundedMedGraph`:
    1. *True Curative Causal Effect:* On mutilated `r58_mutilate G 1`, raising `X` from `0` to `x_hi > 0`
       strictly reduces `ol1Target` of outcome `Y` (`2`) in **every** confounder stratum `z_u ≥ 0`;
    2. *Observational Backdoor Sign Reversal:* On unmutilated `G`, severe treated state (`z_u > 0, x_sev > 0`)
       has strictly higher treatment `0 < x_sev` AND strictly higher adverse outcome `ol1Target` than
       mild untreated state (`z_u = 0, x_mild = 0`) whenever `uY * m_cure * x_sev < gL * m_uy * z_u`. -/
theorem r58_confounded_backdoor_sign_reversal_vs_true_do_causal_effect
    (m_ux m_uy m_cure : ℕ) (g gL uY z_u x_hi x_sev : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (huY : 0 < uY) (hmcure : 1 ≤ m_cure) :
    let G := r58_confoundedMedGraph m_ux m_uy m_cure
    let u_med : Fin 3 → ℝ := fun i => if i = 2 then uY else 0
    (∀ z_stratum : ℝ, 0 ≤ z_stratum → 0 < x_hi →
      ol1Target g gL (r58_mutilate G 1) u_med
          (fun i => if i = 0 then z_stratum else if i = 1 then x_hi else 0) 2 <
        ol1Target g gL (r58_mutilate G 1) u_med
          (fun i => if i = 0 then z_stratum else 0) 2) ∧
    (0 < z_u → 0 < x_sev → uY * (m_cure : ℝ) * x_sev < gL * (m_uy : ℝ) * z_u →
      ol1Target g gL G u_med (fun _ => 0) 2 <
        ol1Target g gL G u_med (fun i => if i = 0 then z_u else if i = 1 then x_sev else 0) 2) := by
  dsimp only
  have hmc_pos : (0 : ℝ) < (m_cure : ℝ) := Nat.cast_pos.2 (by omega)
  refine ⟨?_, ?_⟩
  · intro z_s hzs hxhi
    unfold ol1Target r58_mutilate r58_confoundedMedGraph OneLawHypergraph.signedSum
      OneLawHypergraph.denomSum
    simp only [Fin.isValue, (by decide : (2 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_pos huY, abs_of_nonneg hzs, abs_of_pos hxhi, abs_zero, mul_zero]
    have hnum_pos : 0 < uY + g * ((m_uy : ℝ) * z_s) := by positivity
    have hd0 : 0 < gL + uY + g * ((m_uy : ℝ) * z_s) := by positivity
    have hsh_pos : 0 < g * ((m_cure : ℝ) * x_hi) := mul_pos hg (mul_pos hmc_pos hxhi)
    exact div_lt_div_of_pos_left hnum_pos hd0 (by linarith)
  · intro hzu hxsev hbias
    unfold ol1Target r58_confoundedMedGraph OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [Fin.isValue, (by decide : (2 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_pos huY, abs_of_pos hzu, abs_of_pos hxsev, abs_zero, mul_zero]
    have hd_mild : 0 < gL + uY := by linarith
    have hd_sev : 0 < gL + uY + g * ((m_uy : ℝ) * z_u + (m_cure : ℝ) * x_sev) := by positivity
    rw [div_lt_div_iff₀ hd_mild hd_sev]
    nlinarith

/-- **R58_02 (In-Graph Pass-Gated Shunt + `u_X` Clamp All-Time Mutilated-Graph Equivalence — Layer A).**
    On `OneLawHypergraph N`, when `X`'s incoming parent edges carry pass-gate `obs_gate` held at `0`
    during `do`-mode and `u_do t X = gL * (x_do + tau) / (1 - (x_do + tau))` (`0 < x_do`, `x_do + tau < 1`),
    the unmutilated hypergraph `G` reproduces Pearl's mutilated trajectory `ol1Iter ... (r58_mutilate G X)`
    with **exact `0.0` residual across ALL `t ∈ ℕ` and ALL `i : Fin N`**, clamping `z_{t+1} X = x_do`. -/
theorem r58_pass_gated_shunt_and_clamp_all_time_mutilated_graph_equivalence
    {N : ℕ} (G : OneLawHypergraph N) (X obs_gate : Fin N)
    (g gL tau x_do : ℝ) (u_do : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hgL : 0 < gL) (htau : 0 ≤ tau) (hx0 : 0 < x_do) (hx1 : x_do + tau < 1)
    (hgated : ∀ e ∈ G.incoming X, obs_gate ∈ e.factors)
    (hu_clamp : ∀ t : ℕ, u_do t X = gL * (x_do + tau) / (1 - (x_do + tau)))
    (hgate_zero : ∀ t : ℕ, ol1Iter g gL tau (r58_mutilate G X) u_do z0 t obs_gate = 0) :
    (∀ (t : ℕ) (i : Fin N),
      ol1Iter g gL tau G u_do z0 t i = ol1Iter g gL tau (r58_mutilate G X) u_do z0 t i) ∧
    (∀ t : ℕ, ol1Iter g gL tau G u_do z0 (t + 1) X = x_do) := by
  have h1mx : 0 < 1 - (x_do + tau) := by linarith
  have hstep_eq : ∀ (u : Fin N → ℝ) (z : Fin N → ℝ), z obs_gate = 0 →
      ∀ i : Fin N, ol1Step g gL tau G u z i = ol1Step g gL tau (r58_mutilate G X) u z i := by
    intro u z hz0 i
    by_cases hi : i = X
    · subst hi
      have hS0 : G.signedSum z i = 0 := by
        unfold OneLawHypergraph.signedSum
        refine List.sum_eq_zero fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨e, he, rfl⟩
        rw [OneLawTerm.evalProd_eq_zero_of_mem e z (hgated e he) hz0, mul_zero]
      have hD0 : G.denomSum z i = 0 := by
        unfold OneLawHypergraph.denomSum
        refine List.sum_eq_zero fun y hy => ?_
        rcases List.mem_map.1 hy with ⟨e, he, rfl⟩
        rw [OneLawTerm.evalProd_eq_zero_of_mem e z (hgated e he) hz0, abs_zero, mul_zero]
      unfold ol1Step ol1Target
      rw [hS0, hD0]
      unfold r58_mutilate OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp
    · unfold ol1Step ol1Target r58_mutilate OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [hi]
  have htraj : ∀ (t : ℕ) (i : Fin N),
      ol1Iter g gL tau G u_do z0 t i = ol1Iter g gL tau (r58_mutilate G X) u_do z0 t i := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      simp only [ol1Iter]
      have hprev : ol1Iter g gL tau G u_do z0 t = ol1Iter g gL tau (r58_mutilate G X) u_do z0 t :=
        funext ih
      rw [hprev]
      exact hstep_eq (u_do t) _ (hgate_zero t) i
  refine ⟨htraj, ?_⟩
  intro t
  rw [htraj (t + 1) X]
  simp only [ol1Iter]
  unfold ol1Step ol1Target r58_mutilate OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  simp only [↓reduceIte, List.map_nil, List.sum_nil, mul_zero, add_zero, hu_clamp t]
  have hu_pos : 0 < gL * (x_do + tau) / (1 - (x_do + tau)) :=
    div_pos (mul_pos hgL (by linarith)) h1mx
  rw [abs_of_pos hu_pos]
  have hy_eq : (gL * (x_do + tau) / (1 - (x_do + tau))) /
      (gL + gL * (x_do + tau) / (1 - (x_do + tau))) = x_do + tau := by
    have hden_eq : gL + gL * (x_do + tau) / (1 - (x_do + tau)) = gL / (1 - (x_do + tau)) := by
      field_simp [h1mx.ne']; ring
    rw [hden_eq]
    field_simp [hgL.ne', h1mx.ne']
  rw [hy_eq]
  unfold shrinkTau
  rw [if_pos (by linarith)]
  ring

/-- **R58_03 (`do(X = 0)` Surgical Pure-Shunt Severance & Zero Observational / Upstream Collateral — Layer A).**
    Prepending surgical pure shunt `e_do = ⟨TermSign.zero, m_do, [do_gate]⟩` to `X` (`G_do`):
    1. Leaves `ol1Step` identically invariant across ALL `N` coordinates when `z do_gate = 0`
       (crediting & calling `r4_hypergraph_gated_term_zero_collateral_on_inactive_gate`);
    2. Matches `r58_mutilate G X` identically on every off-target coordinate `i ≠ X` for ALL `z`;
    3. Reproduces `ol1Step ... (r58_mutilate G X) u z X = 0` whenever active `do_gate` pulls `X`
       into the `tau` deadzone (`u X = 0`). -/
theorem r58_surgical_pure_shunt_do_zero_severance_and_zero_collateral
    {N : ℕ} (G : OneLawHypergraph N) (X do_gate : Fin N) (m_do : ℕ)
    (g gL tau : ℝ) (u : Fin N → ℝ) :
    let e_do : OneLawTerm N := ⟨TermSign.zero, m_do, [do_gate]⟩
    let G_do : OneLawHypergraph N :=
      ⟨fun i => if i = X then e_do :: G.incoming i else G.incoming i⟩
    (∀ z : Fin N → ℝ, z do_gate = 0 → ∀ i : Fin N,
      ol1Step g gL tau G_do u z i = ol1Step g gL tau G u z i) ∧
    (∀ (z : Fin N → ℝ) (i : Fin N), i ≠ X →
      ol1Step g gL tau G_do u z i = ol1Step g gL tau (r58_mutilate G X) u z i) ∧
    (∀ z : Fin N → ℝ, 0 ≤ g → 0 < gL → 0 ≤ tau → u X = 0 → 0 ≤ G.signedSum z X →
      (g * G.signedSum z X) / (gL + g * ((m_do : ℝ) * |z do_gate| + G.denomSum z X)) ≤ tau →
      ol1Step g gL tau G_do u z X = 0 ∧
      ol1Step g gL tau (r58_mutilate G X) u z X = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z hz0 i
    exact r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
      G g gL tau u z X do_gate ⟨TermSign.zero, m_do, [do_gate]⟩ (by simp) hz0 i
  · intro z i hi
    unfold ol1Step ol1Target r58_mutilate OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [hi]
  · intro z hg hgL htau huX hS_nn hsh
    have hS_do : (⟨fun i => if i = X then
        (⟨TermSign.zero, m_do, [do_gate]⟩ : OneLawTerm N) :: G.incoming i else G.incoming i⟩ :
        OneLawHypergraph N).signedSum z X = G.signedSum z X := by
      unfold OneLawHypergraph.signedSum
      simp [TermSign.toReal]
    have hD_do : (⟨fun i => if i = X then
        (⟨TermSign.zero, m_do, [do_gate]⟩ : OneLawTerm N) :: G.incoming i else G.incoming i⟩ :
        OneLawHypergraph N).denomSum z X = (m_do : ℝ) * |z do_gate| + G.denomSum z X := by
      unfold OneLawHypergraph.denomSum
      simp [OneLawTerm.evalProd]
    have hD_nn : 0 ≤ (m_do : ℝ) * |z do_gate| + G.denomSum z X :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg m_do) (abs_nonneg _)) (denomSum_nonneg G z X)
    have hden : 0 < gL + g * ((m_do : ℝ) * |z do_gate| + G.denomSum z X) := by nlinarith
    have hy_nn : 0 ≤ (g * G.signedSum z X) /
        (gL + g * ((m_do : ℝ) * |z do_gate| + G.denomSum z X)) :=
      div_nonneg (mul_nonneg hg hS_nn) hden.le
    refine ⟨?_, ?_⟩
    · unfold ol1Step ol1Target
      rw [huX, abs_zero, add_zero, zero_add, hS_do, hD_do]
      unfold shrinkTau
      rw [if_neg (not_lt.2 hsh), if_neg (by linarith)]
    · unfold ol1Step ol1Target r58_mutilate OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [huX, shrinkTau_zero htau]

/-- **R58_04 (Pearl Backdoor Adjustment Bias Decomposition & Simpson Sign-Reversal Witness — Layer C).**
    Decomposes observational difference minus true backdoor-adjusted `ACE` into exact posterior-shift
    confounding bias, and exhibits a 2-stratum outcome table where treatment is strictly beneficial
    in EVERY stratum (`ACE < 0`) yet confounded observational difference is strictly positive (`> 0`). -/
theorem r58_pearl_backdoor_adjustment_bias_decomposition_and_exact_recovery :
    (∀ {K : ℕ} (p p_cond1 p_cond0 : Fin K → ℝ) (Y : Bool → Fin K → ℝ),
      ((∑ u : Fin K, p_cond1 u * Y true u) - (∑ u : Fin K, p_cond0 u * Y false u)) -
          (∑ u : Fin K, p u * (Y true u - Y false u)) =
        ∑ u : Fin K, ((p_cond1 u - p u) * Y true u - (p_cond0 u - p u) * Y false u)) ∧
    (∃ (p p_cond1 p_cond0 : Fin 2 → ℝ) (Y : Bool → Fin 2 → ℝ),
      (∑ u : Fin 2, p u) = 1 ∧ (∑ u : Fin 2, p_cond1 u) = 1 ∧ (∑ u : Fin 2, p_cond0 u) = 1 ∧
      (∀ u : Fin 2, Y true u < Y false u) ∧
      (∑ u : Fin 2, p u * (Y true u - Y false u)) < 0 ∧
      0 < (∑ u : Fin 2, p_cond1 u * Y true u) - (∑ u : Fin 2, p_cond0 u * Y false u)) := by
  refine ⟨?_, ?_⟩
  · intro K p p_cond1 p_cond0 Y
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  · refine ⟨![1 / 2, 1 / 2], ![1 / 10, 9 / 10], ![9 / 10, 1 / 10],
      fun b u => if u = 0 then (if b then 1 / 10 else 2 / 10) else (if b then 7 / 10 else 8 / 10),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two]; norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · intro u; fin_cases u <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · simp [Fin.sum_univ_two]; norm_num

/-- **R58_05 (Positive-Cone Abduction Strict Monotonicity & Unique Closed-Form Inverse — Layer C).**
    For `0 < gL, 0 ≤ S_k ≤ D_k`, the positive-cone exogenous response `f(u) = (u + S_k) / (gL + u + D_k)`
    is strictly increasing on `[0, ∞)` and admits the **unique** closed-form abducted inverse
    `u_hat = (y_obs * (gL + D_k) - S_k) / (1 - y_obs) ≥ 0` for every `y_obs ∈ [S_k / (gL + D_k), 1)`. -/
theorem r58_positive_cone_abduction_strict_monotonicity_and_unique_inverse
    (gL S_k D_k : ℝ) (hgL : 0 < gL) (hS0 : 0 ≤ S_k) (hSD : S_k ≤ D_k) :
    let f : ℝ → ℝ := fun u => (u + S_k) / (gL + u + D_k)
    (∀ u1 u2 : ℝ, 0 ≤ u1 → u1 < u2 → f u1 < f u2) ∧
    (∀ y_obs : ℝ, S_k / (gL + D_k) ≤ y_obs → y_obs < 1 →
      let u_hat := (y_obs * (gL + D_k) - S_k) / (1 - y_obs)
      0 ≤ u_hat ∧ f u_hat = y_obs ∧ (∀ u_other : ℝ, 0 ≤ u_other → f u_other = y_obs → u_other = u_hat)) := by
  dsimp only
  have hD0 : 0 ≤ D_k := le_trans hS0 hSD
  have hbase : 0 < gL + D_k := by linarith
  have hmono : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 < u2 →
      (u1 + S_k) / (gL + u1 + D_k) < (u2 + S_k) / (gL + u2 + D_k) := by
    intro u1 u2 hu1 h12
    have hd1 : 0 < gL + u1 + D_k := by linarith
    have hd2 : 0 < gL + u2 + D_k := by linarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  refine ⟨hmono, ?_⟩
  intro y_obs hy_lo hy_hi
  set u_hat := (y_obs * (gL + D_k) - S_k) / (1 - y_obs)
  have h1my : 0 < 1 - y_obs := by linarith
  have hu_nn : 0 ≤ u_hat := by
    dsimp only [u_hat]
    refine div_nonneg ?_ h1my.le
    rw [div_le_iff₀ hbase] at hy_lo
    linarith
  have hf_hat : (u_hat + S_k) / (gL + u_hat + D_k) = y_obs := by
    have hden_hat : 0 < gL + u_hat + D_k := by linarith
    rw [div_eq_iff hden_hat.ne']
    dsimp only [u_hat]
    field_simp [h1my.ne']
    ring
  refine ⟨hu_nn, hf_hat, ?_⟩
  intro u_other hu_other hf_other
  rcases lt_trichotomy u_other u_hat with hlt | heq | hgt
  · have := hmono u_other u_hat hu_other hlt; linarith
  · exact heq
  · have := hmono u_hat u_other hu_nn hgt; linarith

/-- **R58_06 (Counterfactual 3-Step Twin-Network `Abduction → do-Surgery → Prediction` Exactness — Layer A).**
    On `OneLawHypergraph N`, observing factual pre-shrinkage target `y_obs = ol1Target g gL G u_fact z_fact Y`
    (`0 ≤ u_fact Y`, `0 ≤ G.signedSum z_fact Y`) uniquely abducts `u_abduct = u_fact Y` (`0.0` residual)
    and reproduces the exact individual counterfactual outcome `ol1Step ... (r58_mutilate G X) u_fact z_cf Y`
    under any counterfactual intervention state `z_cf`, whereas population-zero `u_pop Y = 0` strictly
    under-predicts whenever `0 < u_fact Y`, `Y ≠ X`, `0 ≤ G.signedSum z_cf Y`, and the counterfactual target exceeds `tau`. -/
theorem r58_counterfactual_three_step_twin_network_exactness
    {N : ℕ} (G : OneLawHypergraph N) (X Y : Fin N)
    (g gL tau : ℝ) (u_fact u_cf u_pop z_fact z_cf : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu_nn : 0 ≤ u_fact Y) (hSf_nn : 0 ≤ G.signedSum z_fact Y) :
    let y_obs := ol1Target g gL G u_fact z_fact Y
    let u_abduct := (y_obs * (gL + g * G.denomSum z_fact Y) - g * G.signedSum z_fact Y) / (1 - y_obs)
    (y_obs < 1 ∧ u_abduct = u_fact Y) ∧
    (u_cf Y = u_abduct →
      ol1Step g gL tau (r58_mutilate G X) u_cf z_cf Y =
        ol1Step g gL tau (r58_mutilate G X) u_fact z_cf Y) ∧
    (Y ≠ X → u_pop Y = 0 → 0 < u_fact Y → 0 ≤ G.signedSum z_cf Y →
      tau < ol1Target g gL (r58_mutilate G X) u_fact z_cf Y →
      ol1Step g gL tau (r58_mutilate G X) u_pop z_cf Y <
        ol1Step g gL tau (r58_mutilate G X) u_fact z_cf Y) := by
  dsimp only
  set y_obs := ol1Target g gL G u_fact z_fact Y
  have hS_le_D : G.signedSum z_fact Y ≤ G.denomSum z_fact Y :=
    (le_abs_self _).trans (signedSum_abs_le_denomSum G z_fact Y)
  have hDf_nn : 0 ≤ G.denomSum z_fact Y := denomSum_nonneg G z_fact Y
  have hden_f : 0 < gL + u_fact Y + g * G.denomSum z_fact Y := by nlinarith
  have hy_def : y_obs = (u_fact Y + g * G.signedSum z_fact Y) /
      (gL + u_fact Y + g * G.denomSum z_fact Y) := by
    dsimp only [y_obs]
    unfold ol1Target
    rw [abs_of_nonneg hu_nn]
  have hy_lt1 : y_obs < 1 := by
    rw [hy_def, div_lt_one hden_f]
    nlinarith
  have h1my : 0 < 1 - y_obs := by linarith
  have habd : (y_obs * (gL + g * G.denomSum z_fact Y) - g * G.signedSum z_fact Y) / (1 - y_obs) =
      u_fact Y := by
    rw [div_eq_iff h1my.ne', hy_def]
    field_simp [hden_f.ne']
    ring
  refine ⟨⟨hy_lt1, habd⟩, ?_, ?_⟩
  · intro hucf
    unfold ol1Step ol1Target
    rw [hucf, habd]
  · intro hYX hupop0 huf_pos hScf_nn htau_lt
    have hDcf_nn : 0 ≤ (r58_mutilate G X).denomSum z_cf Y :=
      denomSum_nonneg (r58_mutilate G X) z_cf Y
    have hScf_mut : (r58_mutilate G X).signedSum z_cf Y = G.signedSum z_cf Y := by
      unfold r58_mutilate OneLawHypergraph.signedSum; simp [hYX]
    have hDcf_mut : (r58_mutilate G X).denomSum z_cf Y = G.denomSum z_cf Y := by
      unfold r58_mutilate OneLawHypergraph.denomSum; simp [hYX]
    have hScf_le_Dcf : G.signedSum z_cf Y ≤ G.denomSum z_cf Y :=
      (le_abs_self _).trans (signedSum_abs_le_denomSum G z_cf Y)
    have htarg_lt : ol1Target g gL (r58_mutilate G X) u_pop z_cf Y <
        ol1Target g gL (r58_mutilate G X) u_fact z_cf Y := by
      unfold ol1Target
      rw [hupop0, abs_zero, add_zero, zero_add, abs_of_pos huf_pos, hScf_mut, hDcf_mut]
      have hd0 : 0 < gL + g * G.denomSum z_cf Y := by nlinarith
      have hd1 : 0 < gL + u_fact Y + g * G.denomSum z_cf Y := by nlinarith
      rw [div_lt_div_iff₀ hd0 hd1]
      have hid :
          (u_fact Y + g * G.signedSum z_cf Y) * (gL + g * G.denomSum z_cf Y) -
          g * G.signedSum z_cf Y * (gL + u_fact Y + g * G.denomSum z_cf Y) =
          u_fact Y * (gL + g * (G.denomSum z_cf Y - G.signedSum z_cf Y)) := by ring
      have hpos : 0 < u_fact Y * (gL + g * (G.denomSum z_cf Y - G.signedSum z_cf Y)) :=
        mul_pos huf_pos (add_pos_of_pos_of_nonneg hgL (mul_nonneg hg (sub_nonneg.2 hScf_le_Dcf)))
      linarith
    have hpop_nn : 0 ≤ ol1Target g gL (r58_mutilate G X) u_pop z_cf Y := by
      unfold ol1Target
      rw [hupop0, abs_zero, add_zero, zero_add, hScf_mut]
      have hd0 : 0 < gL + g * (r58_mutilate G X).denomSum z_cf Y := by nlinarith
      exact div_nonneg (mul_nonneg hg hScf_nn) hd0.le
    unfold ol1Step
    unfold shrinkTau
    rw [if_pos htau_lt]
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith

/-! ## §4. Rung 59 — Autonomous Clockless Positive-Cone 2-Counter Minsky Universal Register Machine -/

/-- **R59_01 (Positive-Cone Order-3 `DEC_JZ` Branch Mutual Exclusivity & RTZ Spacer Silence — Layer A).**
    On `OneLawHypergraph N`, pure-excitatory Order-3 `DEC_JZ` branch detectors `br_nz` (`[g_eval, pc_q, c0_one]`)
    and `br_z` (`[g_eval, pc_q, c0_zero]`) (`u = 0`) output exact `(0, 0)` whenever `g_eval = 0`,
    `pc_q = 0`, or `(c0_one, c0_zero) = (0, 0)` (RTZ spacer), and fire with strict 1-hot mutual
    exclusivity (`br_nz > 0 ∧ br_z = 0` iff `is_pos = true`; `br_z > 0 ∧ br_nz = 0` iff `is_pos = false`)
    on every valid 1-hot counter zero-test rail. -/
theorem r59_positive_cone_decjz_branch_exclusivity_and_spacer_silence
    {N : ℕ} (G : OneLawHypergraph N) (g_eval pc_q c0_one c0_zero br_nz br_z : Fin N) (m_br : ℕ)
    (g gL tau z_hi : ℝ) (u z : Fin N → ℝ)
    (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hinc_nz : G.incoming br_nz = [⟨TermSign.pos, m_br, [g_eval, pc_q, c0_one]⟩])
    (hinc_z  : G.incoming br_z  = [⟨TermSign.pos, m_br, [g_eval, pc_q, c0_zero]⟩])
    (hu_nz : u br_nz = 0) (hu_z : u br_z = 0) :
    ((z g_eval = 0 ∨ z pc_q = 0 ∨ (z c0_one = 0 ∧ z c0_zero = 0)) →
      ol1Step g gL tau G u z br_nz = 0 ∧ ol1Step g gL tau G u z br_z = 0) ∧
    (∀ is_pos : Bool,
      0 ≤ z g_eval → 0 ≤ z pc_q → 0 ≤ z_hi →
      z c0_one = (if is_pos then z_hi else 0) →
      z c0_zero = (if is_pos then 0 else z_hi) →
      tau < (g * (m_br : ℝ) * (z g_eval * (z pc_q * z_hi))) /
        (gL + g * (m_br : ℝ) * (z g_eval * (z pc_q * z_hi))) →
      ((0 < ol1Step g gL tau G u z br_nz ∧ ol1Step g gL tau G u z br_z = 0) ↔ is_pos = true) ∧
      ((0 < ol1Step g gL tau G u z br_z ∧ ol1Step g gL tau G u z br_nz = 0) ↔ is_pos = false)) := by
  have _ := hgL
  refine ⟨?_, ?_⟩
  · intro hsp
    refine ⟨?_, ?_⟩
    · refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z br_nz hu_nz ?_
      intro e he _; rw [hinc_nz, List.mem_singleton] at he; subst he
      rcases hsp with h1 | h2 | ⟨h3, _⟩
      · exact ⟨g_eval, by simp, h1⟩
      · exact ⟨pc_q, by simp, h2⟩
      · exact ⟨c0_one, by simp, h3⟩
    · refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z br_z hu_z ?_
      intro e he _; rw [hinc_z, List.mem_singleton] at he; subst he
      rcases hsp with h1 | h2 | ⟨_, h4⟩
      · exact ⟨g_eval, by simp, h1⟩
      · exact ⟨pc_q, by simp, h2⟩
      · exact ⟨c0_zero, by simp, h4⟩
  · intro is_pos hge hpc hzhi hc1 hc0 hthr
    have hp_nn : 0 ≤ z g_eval * (z pc_q * z_hi) := mul_nonneg hge (mul_nonneg hpc hzhi)
    cases is_pos
    · have hnz0 : ol1Step g gL tau G u z br_nz = 0 := by
        refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z br_nz hu_nz ?_
        intro e he _; rw [hinc_nz, List.mem_singleton] at he; subst he
        exact ⟨c0_one, by simp, by simp [hc1]⟩
      have hz_pos : 0 < ol1Step g gL tau G u z br_z := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc_z, hu_z]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hc0, Bool.false_eq_true, ↓reduceIte, abs_zero, zero_add, abs_of_nonneg hp_nn]
        have heq_y : (g * ((m_br : ℝ) * (z g_eval * (z pc_q * z_hi)))) /
            (gL + g * ((m_br : ℝ) * (z g_eval * (z pc_q * z_hi)))) =
            (g * (m_br : ℝ) * (z g_eval * (z pc_q * z_hi))) /
            (gL + g * (m_br : ℝ) * (z g_eval * (z pc_q * z_hi))) := by ring
        rw [heq_y]
        unfold shrinkTau
        rw [if_pos hthr]
        linarith
      simp [hnz0, hz_pos]
    · have hz0 : ol1Step g gL tau G u z br_z = 0 := by
        refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z br_z hu_z ?_
        intro e he _; rw [hinc_z, List.mem_singleton] at he; subst he
        exact ⟨c0_zero, by simp, by simp [hc0]⟩
      have hnz_pos : 0 < ol1Step g gL tau G u z br_nz := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc_nz, hu_nz]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hc1, ↓reduceIte, abs_zero, zero_add, abs_of_nonneg hp_nn]
        have heq_y : (g * ((m_br : ℝ) * (z g_eval * (z pc_q * z_hi)))) /
            (gL + g * ((m_br : ℝ) * (z g_eval * (z pc_q * z_hi)))) =
            (g * (m_br : ℝ) * (z g_eval * (z pc_q * z_hi))) /
            (gL + g * (m_br : ℝ) * (z g_eval * (z pc_q * z_hi))) := by ring
        rw [heq_y]
        unfold shrinkTau
        rw [if_pos hthr]
        linarith
      simp [hnz_pos, hz0]

/-- Unary thermometer counter micro-operations (`HOLD`, `INC`, `DEC`). -/
inductive r59_CounterOp : Type
  | hold | inc | dec
  deriving DecidableEq, Repr

/-- Bounded-depth `D` unary thermometer encoding of integer `v` (`1^v 0^(D-v)`). -/
def r59_thermEncode (D v : ℕ) : Fin D → Bool :=
  fun k => decide (k.1 < v)

/-- Pure positive-cone Order-2 shift update on a depth-`D` unary thermometer counter. -/
def r59_thermStep (D : ℕ) (op : r59_CounterOp) (cells : Fin D → Bool) : Fin D → Bool :=
  fun k =>
    match op with
    | .hold => cells k
    | .inc  => if hk : k.1 = 0 then true else cells ⟨k.1 - 1, by omega⟩
    | .dec  => if hk : k.1 + 1 < D then cells ⟨k.1 + 1, hk⟩ else false

/-- **R59_02 (Unary Thermometer Counter `O(1)` Zero-Test, `INC`, `DEC` & Zero-Underflow Law — Layer C).**
    Proves that bottom cell `0` is an exact `O(1)` `v > 0` detector, `INC` maps `v ↦ v + 1` (`v < D`),
    `DEC` maps `v ↦ v - 1` (`v ≤ D`, including `0 ↦ 0` zero-underflow safety!), and `HOLD` is identity. -/
theorem r59_unary_thermometer_counter_inc_dec_hold_and_zero_underflow (D v : ℕ) :
    (∀ hD : 0 < D, r59_thermEncode D v ⟨0, hD⟩ = decide (0 < v)) ∧
    (v < D → r59_thermStep D .inc (r59_thermEncode D v) = r59_thermEncode D (v + 1)) ∧
    (v ≤ D → r59_thermStep D .dec (r59_thermEncode D v) = r59_thermEncode D (v - 1)) ∧
    r59_thermStep D .hold (r59_thermEncode D v) = r59_thermEncode D v := by
  refine ⟨fun _ => rfl, ?_, ?_, funext fun _ => rfl⟩
  · intro _hv
    funext k
    unfold r59_thermStep r59_thermEncode
    dsimp only
    split_ifs with hk
    · symm; rw [decide_eq_true_eq]; omega
    · simp only [decide_eq_decide]; omega
  · intro hv
    funext k
    unfold r59_thermStep r59_thermEncode
    dsimp only
    split_ifs with hk
    · simp only [decide_eq_decide]; omega
    · symm; rw [decide_eq_false_iff_not]; omega

/-- **R59_03 (Master–Slave 2-Counter Register Machine Async Evaluation-Window Freeze — Layer A).**
    Under autonomous zero input (`u ≡ 0`), throughout ANY `T`-step asynchronous Slave instruction/counter
    evaluation window (`phi_erase = 0 ∧ phi_copy = 0`), every Master PC and Counter rail `m` (`MasterReg m`)
    remains bit-identically frozen across `ol1AsyncIter` for ALL `t ≤ T`, ALL subsets `S`, and ALL rates `r`. -/
theorem r59_master_slave_minsky_register_async_eval_window_freeze
    {N : ℕ} (G_hold : OneLawHypergraph N) (commit_edges : Fin N → List (OneLawTerm N))
    (MasterReg : Fin N → Prop)
    (g gL tau : ℝ) (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (z0 : Fin N → ℝ) (phi_erase phi_copy : Fin N) (T : ℕ)
    (hgated : ∀ m : Fin N, MasterReg m → ∀ e ∈ commit_edges m,
      phi_erase ∈ e.factors ∨ phi_copy ∈ e.factors)
    (hfix : ∀ (z : Fin N → ℝ), (∀ m : Fin N, MasterReg m → z m = z0 m) →
      ∀ m : Fin N, MasterReg m → ol1Step g gL tau G_hold (fun _ => 0) z m = z0 m) :
    let G_minsky : OneLawHypergraph N := ⟨fun i => commit_edges i ++ G_hold.incoming i⟩
    (∀ t < T,
      ol1AsyncIter g gL tau G_minsky S r (fun _ _ => 0) z0 t phi_erase = 0 ∧
      ol1AsyncIter g gL tau G_minsky S r (fun _ _ => 0) z0 t phi_copy = 0) →
    ∀ t ≤ T, ∀ m : Fin N, MasterReg m →
      ol1AsyncIter g gL tau G_minsky S r (fun _ _ => 0) z0 t m = z0 m := by
  exact r48_master_slave_ca_ring_freeze_eliminates_async_neighbor_overwrite
    G_hold commit_edges MasterReg g gL tau S r (fun _ => 0) z0 phi_erase phi_copy T hgated hfix

/-- **R59_04 (Autonomous `u ≡ 0` Halted Minsky Configuration All-Time Async Fixed-Point Absorption — Layer A).**
    Once an autonomous (`u ≡ 0`) `OneLawHypergraph N` reaches a halted Master–Slave rest configuration
    `z_halt` (`∀ i, ol1Step g gL tau G 0 z_halt i = z_halt i`), `ol1AsyncIter` holds `z_halt` identically
    across **all `t ∈ ℕ`, all asynchronous schedules `S`, all rates `r`, and all coordinates `i`**. -/
theorem r59_autonomous_halted_minsky_all_time_async_fixed_point
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (z_halt : Fin N → ℝ)
    (hfix : ∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z_halt i = z_halt i) :
    ∀ (t : ℕ) (i : Fin N),
      ol1AsyncIter g gL tau G S r (fun _ _ => 0) z_halt t i = z_halt i := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro i
    have ih_eq : ol1AsyncIter g gL tau G S r (fun _ _ => 0) z_halt t = z_halt := funext ih
    simp only [ol1AsyncIter, ih_eq, ol1AsyncStep]
    by_cases hSi : S t i
    · simp only [hSi, ↓reduceIte, hfix i]; ring
    · simp only [Bool.not_eq_true] at hSi
      simp only [hSi, Bool.false_eq_true, ↓reduceIte]

/-- Bounded-capacity `D` counter step (returns `none` iff either counter exceeds physical depth `D`). -/
def r59_minskyBoundedStep {P : ℕ} (D : ℕ) (prog : Fin P → r59_MinskyInstr P)
    (cfg : r59_MinskyCfg P) : Option (r59_MinskyCfg P) :=
  let nxt := r59_minskyStep prog cfg
  if nxt.c0 ≤ D ∧ nxt.c1 ≤ D then some nxt else none

/-- `t`-step bounded-capacity `D` Minsky trajectory. -/
def r59_minskyBoundedIter {P : ℕ} (D : ℕ) (prog : Fin P → r59_MinskyInstr P)
    (cfg0 : r59_MinskyCfg P) : ℕ → Option (r59_MinskyCfg P)
  | 0 => if cfg0.c0 ≤ D ∧ cfg0.c1 ≤ D then some cfg0 else none
  | t + 1 => (r59_minskyBoundedIter D prog cfg0 t).bind (r59_minskyBoundedStep D prog)

/-- **R59_05 (Bounded-Capacity `D` Extensible Minsky Simulation Equivalence for Arbitrary Horizon `T` — Layer C).**
    For ANY 2-counter Minsky program `prog`, initial state `cfg0`, and horizon `T` whose counter
    excursions remain `≤ D`, the bounded-capacity `D` machine reproduces the exact unbounded Minsky
    trajectory across ALL `t ≤ T`, and extending counter capacity to any `D' ≥ D` leaves the trajectory
    identically invariant. -/
theorem r59_bounded_capacity_extensible_minsky_simulation_equivalence
    {P : ℕ} (D D' : ℕ) (hDD : D ≤ D') (prog : Fin P → r59_MinskyInstr P)
    (cfg0 : r59_MinskyCfg P) (T : ℕ)
    (hcap : ∀ t ≤ T, (r59_minskyIter prog cfg0 t).c0 ≤ D ∧ (r59_minskyIter prog cfg0 t).c1 ≤ D) :
    ∀ t ≤ T,
      r59_minskyBoundedIter D prog cfg0 t = some (r59_minskyIter prog cfg0 t) ∧
      r59_minskyBoundedIter D' prog cfg0 t = r59_minskyBoundedIter D prog cfg0 t := by
  have hrun : ∀ (K : ℕ),
      (∀ s ≤ T, (r59_minskyIter prog cfg0 s).c0 ≤ K ∧ (r59_minskyIter prog cfg0 s).c1 ≤ K) →
      ∀ t ≤ T, r59_minskyBoundedIter K prog cfg0 t = some (r59_minskyIter prog cfg0 t) := by
    intro K hK t
    induction t with
    | zero =>
      intro _
      simp only [r59_minskyBoundedIter]
      have h0 := hK 0 (Nat.zero_le T)
      simp only [r59_minskyIter] at h0
      rw [if_pos h0]
      rfl
    | succ t ih =>
      intro ht
      have ht_le : t ≤ T := Nat.le_of_succ_le ht
      simp only [r59_minskyBoundedIter, ih ht_le, Option.bind, r59_minskyBoundedStep]
      have h1 := hK (t + 1) ht
      simp only [r59_minskyIter] at h1
      rw [if_pos h1]
      rfl
  intro t ht
  have hD_eq := hrun D hcap t ht
  have hD'_eq := hrun D' (fun s hs => ⟨(hcap s hs).1.trans hDD, (hcap s hs).2.trans hDD⟩) t ht
  exact ⟨hD_eq, hD'_eq.trans hD_eq.symm⟩

/-- Parametric 3-state 2-counter addition/transfer program (`C1 += C0; C0 := 0`). -/
def r59_addTransferProg : Fin 3 → r59_MinskyInstr 3
  | ⟨0, _⟩ => .decJz false 1 2
  | ⟨1, _⟩ => .inc true 0
  | ⟨2, _⟩ => .halt

/-- 9-state 2-counter `MultiplyBy7` program (`C0 = a ↦ C1 = 7 * a, C0 = 0`). -/
def r59_mulBy7Prog : Fin 9 → r59_MinskyInstr 9
  | ⟨0, _⟩ => .decJz false 1 8
  | ⟨1, _⟩ => .inc true 2
  | ⟨2, _⟩ => .inc true 3
  | ⟨3, _⟩ => .inc true 4
  | ⟨4, _⟩ => .inc true 5
  | ⟨5, _⟩ => .inc true 6
  | ⟨6, _⟩ => .inc true 7
  | ⟨7, _⟩ => .inc true 0
  | ⟨8, _⟩ => .halt

/-- 13-state 2-counter `DivModBy6` program (`C0 = a ↦ C1 = a / 6, C0 = a % 6`). -/
def r59_divModBy6Prog : Fin 13 → r59_MinskyInstr 13
  | ⟨0, _⟩  => .decJz false 1 12
  | ⟨1, _⟩  => .decJz false 2 11
  | ⟨2, _⟩  => .decJz false 3 10
  | ⟨3, _⟩  => .decJz false 4 9
  | ⟨4, _⟩  => .decJz false 5 8
  | ⟨5, _⟩  => .decJz false 6 7
  | ⟨6, _⟩  => .inc true 0
  | ⟨7, _⟩  => .inc false 8
  | ⟨8, _⟩  => .inc false 9
  | ⟨9, _⟩  => .inc false 10
  | ⟨10, _⟩ => .inc false 11
  | ⟨11, _⟩ => .inc false 12
  | ⟨12, _⟩ => .halt

/-- 20-state universal 2-counter `Collatz` program (`n ↦ n/2` if even, `3n+1 = 6k+4` if `n = 2k+1 ≥ 3`, halting at `1`). -/
def r59_collatzProg (q : Fin 20) : r59_MinskyInstr 20 :=
  if q.1 = 0 then .decJz false 1 19
  else if q.1 = 1 then .decJz false 2 4
  else if q.1 = 2 then .inc true 3
  else if q.1 = 3 then .decJz false 1 5
  else if q.1 = 4 then .decJz true 7 18
  else if q.1 = 5 then .decJz true 6 0
  else if q.1 = 6 then .inc false 5
  else if q.1 = 7 then .inc false 8
  else if q.1 = 8 then .inc false 9
  else if q.1 = 9 then .inc false 10
  else if q.1 = 10 then .inc false 11
  else if q.1 = 11 then .inc false 12
  else if q.1 = 12 then .inc false 13
  else if q.1 = 13 then .decJz true 7 14
  else if q.1 = 14 then .inc false 15
  else if q.1 = 15 then .inc false 16
  else if q.1 = 16 then .inc false 17
  else if q.1 = 17 then .inc false 0
  else if q.1 = 18 then .inc false 19
  else .halt

private lemma r59_iter_add {P : ℕ} (prog : Fin P → r59_MinskyInstr P) (cfg : r59_MinskyCfg P)
    (s t : ℕ) : r59_minskyIter prog cfg (s + t) = r59_minskyIter prog (r59_minskyIter prog cfg s) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [r59_minskyIter, ih]

set_option maxRecDepth 20000 in
/-- **R59_06 (Verified 2-Counter Minsky Programs: Parametric Addition, `6 × 7 = 42`, `29 ÷ 6 = (4, 5)`, and `Collatz(3) → 1` — Layer C).**
    1. Proves parametrically for ALL `a c1 : ℕ` that `r59_addTransferProg` halts in `2 * a + 1` steps at `⟨2, 0, c1 + a⟩`;
    2. Certifies bounded-capacity execution of `Multiply(6, 7) = 42` (`D = 42`), `DivMod(29, 6) = (quot = 4, rem = 5)` (`D = 29`),
       and 20-state `Collatz(3) → 10 → 5 → 16 → 8 → 4 → 2 → 1 → HALT` (`158` steps within `D = 16`, overflowing `D = 10`). -/
theorem r59_verified_universal_2counter_programs_mul_divmod_and_collatz :
    (∀ a c1 : ℕ, r59_minskyIter r59_addTransferProg ⟨0, a, c1⟩ (2 * a + 1) = ⟨2, 0, c1 + a⟩) ∧
    r59_minskyBoundedIter 42 r59_mulBy7Prog ⟨0, 6, 0⟩ 49 = some ⟨8, 0, 42⟩ ∧
    r59_minskyBoundedIter 29 r59_divModBy6Prog ⟨0, 29, 0⟩ 39 = some ⟨12, 5, 4⟩ ∧
    r59_minskyBoundedIter 16 r59_collatzProg ⟨0, 3, 0⟩ 158 = some ⟨19, 1, 0⟩ ∧
    r59_minskyBoundedIter 10 r59_collatzProg ⟨0, 3, 0⟩ 158 = none := by
  have hadd : ∀ a c1 : ℕ,
      r59_minskyIter r59_addTransferProg ⟨0, a, c1⟩ (2 * a + 1) = ⟨2, 0, c1 + a⟩ := by
    intro a
    induction a with
    | zero =>
      intro c1
      rfl
    | succ a ih =>
      intro c1
      have hsplit : 2 * (a + 1) + 1 = 2 + (2 * a + 1) := by omega
      rw [hsplit, r59_iter_add]
      have h2steps : r59_minskyIter r59_addTransferProg ⟨0, a + 1, c1⟩ 2 = ⟨0, a, c1 + 1⟩ := by
        simp [r59_minskyIter, r59_minskyStep, r59_addTransferProg]
      rw [h2steps, ih (c1 + 1)]
      congr 1
      omega
  exact ⟨hadd, by decide, by decide, by decide, by decide⟩

end Theia.Steering.Part14
