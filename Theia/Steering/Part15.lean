import Mathlib
import Theia.Steering.Part12
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# `Theia.Steering.Part15` — One-Law Steering Foundations Rungs 60–63

Mechanizes `24` Wave-5 Concurrency, Dynamic Programming, Operator-Theoretic & Zero-Error Information
theorems (`12` Layer-A `OneLawHypergraph` laws + `2` Layer-B `shrinkTau` laws + `10` Layer-C exact
Petri-net / Bellman / Koopman / Shannon algebraic laws, `0 sorry`, standard axioms only, leaving
`OneLawSteeringFoundations{,Part2..Part12}.lean` line numbers permanently frozen):

1. **Rung 60 (`§1`):** Petri nets, empty-siphon all-time async deadlock traps, Commoner marked-trap
   retention, weighted place invariants & Ezpeleta–Colom–Martínez controlled-siphon monitor shunts
   (`r60_*`, `6` theorems = `3 A + 1 B + 2 C`).
2. **Rung 61 (`§2`):** Discounted Bellman / HJB sup-norm contraction, greedy optimality, positive-cone
   `Order-2` `Q(s,a)` hazard-absorbing backups & mutual-shunt greedy action selection
   (`r61_*`, `6` theorems = `3 A + 0 B + 3 C`).
3. **Rung 62 (`§3`):** Koopman & Perron–Frobenius operator theory, exact 2D projective reciprocal
   Koopman eigenfunctions (`0` Carleman truncation error), degree-`≤ 2` polynomial eigenfunction
   collapse on bistable maps & `2^N` orthogonal product-basin invariants
   (`r62_*`, `6` theorems = `3 A + 1 B + 2 C`).
4. **Rung 63 (`§4`):** Zero-error Shannon capacity, confusion-graph independent sets, Lovász pentagon
   `C_5` supermultiplicative 5-code, positive-cone `Order-2` zero-error coincidence decoding &
   post-saturation `Order-3` block contrast gain (`r63_*`, `6` theorems = `3 A + 0 B + 3 C`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part15
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open Arche.Core
open Theia.Steering.Part06

/-! ## §0. Shared Monotone `shrinkTau` & Mutual-Shunt Order Helpers -/

private lemma shrinkTau_nonneg_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    0 ≤ shrinkTau tau y := by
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

private lemma div_add_strict_order_and_shrinkTau
    {tau x_lo x_hi c_lo c_hi : ℝ} (htau : 0 ≤ tau)
    (hx_lo : 0 ≤ x_lo) (hx_lt : x_lo < x_hi)
    (hc_hi : 0 < c_hi) (hc_le : c_hi ≤ c_lo) :
    let y_lo := x_lo / (c_lo + x_lo)
    let y_hi := x_hi / (c_hi + x_hi)
    y_lo < y_hi ∧
    shrinkTau tau y_lo ≤ shrinkTau tau y_hi ∧
    (0 < shrinkTau tau y_hi → shrinkTau tau y_lo < shrinkTau tau y_hi) := by
  dsimp only
  have hden_lo : 0 < c_lo + x_lo := by linarith
  have hden_hi : 0 < c_hi + x_hi := by linarith
  have hy_lo_nn : 0 ≤ x_lo / (c_lo + x_lo) := div_nonneg hx_lo (le_of_lt hden_lo)
  have hlt : x_lo / (c_lo + x_lo) < x_hi / (c_hi + x_hi) := by
    rw [div_lt_div_iff₀ hden_lo hden_hi]
    nlinarith
  exact ⟨hlt,
    shrinkTau_mono_nonneg htau hy_lo_nn (le_of_lt hlt),
    shrinkTau_strict_of_pos_nonneg htau hy_lo_nn hlt⟩

/-! ## §1. Rung 60 — Petri Nets, Empty-Siphon Deadlock Traps, Commoner Liveness & Monitor Shunts -/

/-- Discrete Petri-net transition `(pre, post)` over place type `P`. -/
structure r60_PetriTransition (P : Type) where
  pre : P → ℕ
  post : P → ℕ

/-- A Petri transition `tr` is enabled at marking `M` iff `tr.pre p ≤ M p` for every place `p`. -/
def r60_petriEnabled {P : Type} (M : P → ℕ) (tr : r60_PetriTransition P) : Prop :=
  ∀ p : P, tr.pre p ≤ M p

/-- Firing an enabled Petri transition updates marking `M` to `M - pre + post`. -/
def r60_petriFire {P : Type} (M : P → ℕ) (tr : r60_PetriTransition P) : P → ℕ :=
  fun p => M p - tr.pre p + tr.post p

/-- **R60_01 (Empty Petri Siphon All-Time Asynchronous Deadlock Trap — Layer A).**
    On `OneLawHypergraph N`, if `Siphon : Fin N → Prop` is a structural siphon (every non-shunt
    incoming edge of a siphon place requires at least one factor inside `Siphon`, with `u t p = 0`
    on `Siphon`), then once `Siphon` is empty (`z0 p = 0` on `Siphon`), **every** place in `Siphon`
    stays at **exact `0` for ALL `t ∈ ℕ`** across arbitrary asynchronous schedules `(S, r)`, and
    every transition node requiring a factor in `Siphon` is permanently locked at `ol1Step = 0`. -/
theorem r60_petri_empty_siphon_all_time_async_deadlock_trap
    {N : ℕ} (G : OneLawHypergraph N) (Siphon : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_siph : ∀ (t : ℕ) (p : Fin N), Siphon p → u t p = 0)
    (hsiph : ∀ p : Fin N, Siphon p → ∀ e ∈ G.incoming p, e.sign ≠ TermSign.zero →
      ∃ q ∈ e.factors, Siphon q)
    (hz0_empty : ∀ p : Fin N, Siphon p → z0 p = 0) :
    ∀ t : ℕ,
      (∀ p : Fin N, Siphon p → ol1AsyncIter g gL tau G S r u z0 t p = 0) ∧
      (∀ tr_node : Fin N, u t tr_node = 0 →
        (∀ e ∈ G.incoming tr_node, e.sign ≠ TermSign.zero → ∃ p ∈ e.factors, Siphon p) →
        ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) tr_node = 0) := by
  have hsiph_zero : ∀ t : ℕ, ∀ p : Fin N, Siphon p →
      ol1AsyncIter g gL tau G S r u z0 t p = 0 := by
    intro t
    induction t with
    | zero => exact hz0_empty
    | succ t ih =>
      intro p hp
      simp only [ol1AsyncIter, ol1AsyncStep]
      have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) p = 0 :=
        ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
          (ol1AsyncIter g gL tau G S r u z0 t) p (hu_siph t p hp)
          (fun e he hs => by
            obtain ⟨q, hq_mem, hq_s⟩ := hsiph p hp e he hs
            exact ⟨q, hq_mem, ih q hq_s⟩)
      rw [ih p hp, hstep0]
      split_ifs <;> ring
  intro t
  refine ⟨hsiph_zero t, fun tr_node hut hgated => ?_⟩
  exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
    (ol1AsyncIter g gL tau G S r u z0 t) tr_node hut
    (fun e he hs => by
      obtain ⟨p, hp_mem, hp_s⟩ := hgated e he hs
      exact ⟨p, hp_mem, hsiph_zero t p hp_s⟩)

/-- **R60_02 (Commoner Marked-Trap All-Time Asynchronous Positive Retention — Layer A).**
    At canonical `(g = 11/32, gL = 1/2, tau = 1/1048576)`, on any pure-excitatory (`s = +1`)
    `OneLawHypergraph N` with `u ≥ 0`, `z0 ≥ 0`, and `r t i ∈ [0, 1]`, a Commoner self-restoring
    trap place `p_trap` (`⟨.pos, 8, [p_trap, p_trap]⟩ ∈ G.incoming p_trap`) initialized marked
    (`7/10 ≤ z0 p_trap`) remains marked (`7/10 ≤ z_t p_trap`) for **all `t ∈ ℕ`** under `ol1AsyncIter`. -/
theorem r60_petri_marked_trap_commoner_all_time_async_retention
    {N : ℕ} (G : OneLawHypergraph N) (p_trap : Fin N)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (htrap_self : (⟨TermSign.pos, 8, [p_trap, p_trap]⟩ : OneLawTerm N) ∈ G.incoming p_trap)
    (hr0 : ∀ t i, 0 ≤ r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i) (hz0_nn : ∀ i, 0 ≤ z0 i)
    (hmarked : 7 / 10 ≤ z0 p_trap) :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := 1 / 1048576
    ∀ t : ℕ,
      (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i) ∧
      7 / 10 ≤ ol1AsyncIter g gL tau G S r u z0 t p_trap := by
  dsimp only
  intro t
  induction t with
  | zero => exact ⟨hz0_nn, hmarked⟩
  | succ t ih =>
    rcases ih with ⟨ih_nn, ih_trap⟩
    set zt := ol1AsyncIter (11 / 32) (1 / 2) (1 / 1048576) G S r u z0 t
    have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd zt := fun e =>
      List.prod_nonneg (fun x hx => by rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact ih_nn j)
    have hS_eq_D : ∀ i : Fin N, G.signedSum zt i = G.denomSum zt i := by
      intro i
      unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      congr 1
      refine List.map_congr_left (fun e he => ?_)
      rw [hexc i e he, TermSign.toReal, one_mul, abs_of_nonneg (hprod_nn e)]
    have hstep_nn : ∀ i : Fin N,
        0 ≤ ol1Step (11 / 32) (1 / 2) (1 / 1048576) G (u t) zt i := by
      intro i
      unfold ol1Step ol1Target
      have hD_nn : 0 ≤ G.denomSum zt i := denomSum_nonneg G zt i
      have hS_nn : 0 ≤ G.signedSum zt i := by rw [hS_eq_D i]; exact hD_nn
      have hu_i : 0 ≤ u t i := hu t i
      have hy_nn : 0 ≤ (u t i + (11 / 32 : ℝ) * G.signedSum zt i) /
          ((1 / 2 : ℝ) + |u t i| + (11 / 32 : ℝ) * G.denomSum zt i) := by
        apply div_nonneg (by linarith)
        have : 0 ≤ |u t i| := abs_nonneg _
        linarith
      exact shrinkTau_nonneg_of_nonneg (by norm_num) hy_nn
    refine ⟨?_, ?_⟩
    · intro i
      simp only [ol1AsyncIter, ol1AsyncStep]
      split_ifs
      · have h0 := hr0 t i
        have h1 := hr1 t i
        have hzi := ih_nn i
        have hsi := hstep_nn i
        nlinarith
      · exact ih_nn i
    · have hmem_le : (8 : ℝ) * (zt p_trap * (zt p_trap * 1)) ≤ G.denomSum zt p_trap := by
        unfold OneLawHypergraph.denomSum
        have hrec : ∀ es : List (OneLawTerm N),
            (⟨TermSign.pos, 8, [p_trap, p_trap]⟩ : OneLawTerm N) ∈ es →
            (8 : ℝ) * |(⟨TermSign.pos, 8, [p_trap, p_trap]⟩ : OneLawTerm N).evalProd zt| ≤
              (es.map fun e => (e.mult : ℝ) * |e.evalProd zt|).sum := by
          intro es hmem
          induction es with
          | nil => cases hmem
          | cons hd tl ihtl =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.1 hmem with rfl | htl
            · have htl_nn : 0 ≤ (tl.map fun e => (e.mult : ℝ) * |e.evalProd zt|).sum :=
                List.sum_nonneg (fun x hx => by
                  rcases List.mem_map.1 hx with ⟨e', _, rfl⟩
                  exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
              norm_num
              linarith
            · have hhd_nn : 0 ≤ (hd.mult : ℝ) * |hd.evalProd zt| :=
                mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
              linarith [ihtl htl]
        have h1 := hrec (G.incoming p_trap) htrap_self
        have hev : (⟨TermSign.pos, 8, [p_trap, p_trap]⟩ : OneLawTerm N).evalProd zt =
            zt p_trap * (zt p_trap * 1) := by
          simp [OneLawTerm.evalProd]
        rw [hev, abs_of_nonneg (by nlinarith [ih_trap])] at h1
        exact h1
      have hD_lb : (98 / 25 : ℝ) ≤ G.denomSum zt p_trap := by nlinarith [ih_trap, hmem_le]
      have hstep_trap : 7 / 10 ≤
          ol1Step (11 / 32) (1 / 2) (1 / 1048576) G (u t) zt p_trap := by
        unfold ol1Step ol1Target shrinkTau
        rw [hS_eq_D p_trap, abs_of_nonneg (hu t p_trap)]
        have hden_pos : 0 < (1 / 2 : ℝ) + u t p_trap + (11 / 32 : ℝ) * G.denomSum zt p_trap := by
          linarith [hu t p_trap, hD_lb]
        have hy_lb : (71 / 100 : ℝ) <
            (u t p_trap + (11 / 32 : ℝ) * G.denomSum zt p_trap) /
              ((1 / 2 : ℝ) + u t p_trap + (11 / 32 : ℝ) * G.denomSum zt p_trap) := by
          rw [lt_div_iff₀ hden_pos]
          linarith [hu t p_trap, hD_lb]
        rw [if_pos (by linarith)]
        linarith
      simp only [ol1AsyncIter, ol1AsyncStep]
      split_ifs
      · have h0 := hr0 t p_trap
        have h1 := hr1 t p_trap
        nlinarith
      · exact ih_trap

/-- **R60_03 (Weighted Petri Place-Invariant Token Conservation — Layer C).**
    For any place weight vector `w : P → ℕ` balancing transition `tr` (`∑ w * pre = ∑ w * post`),
    firing `tr` from any enabled marking `M` exactly conserves total weighted tokens
    `∑ w(p) M'(p) = ∑ w(p) M(p)` and bounds every individual place's post-fire load. -/
theorem r60_petri_place_invariant_weighted_token_conservation
    {P : Type} [Fintype P] (w M : P → ℕ) (tr : r60_PetriTransition P)
    (hen : r60_petriEnabled M tr)
    (hinv : (Finset.univ : Finset P).sum (fun p => w p * tr.pre p) =
            (Finset.univ : Finset P).sum (fun p => w p * tr.post p)) :
    (Finset.univ : Finset P).sum (fun p => w p * r60_petriFire M tr p) =
      (Finset.univ : Finset P).sum (fun p => w p * M p) ∧
    (∀ p0 : P, w p0 * r60_petriFire M tr p0 ≤
      (Finset.univ : Finset P).sum (fun p => w p * M p)) := by
  have hpt : ∀ p : P,
      w p * r60_petriFire M tr p + w p * tr.pre p = w p * M p + w p * tr.post p := by
    intro p
    unfold r60_petriFire
    have hp := hen p
    calc w p * (M p - tr.pre p + tr.post p) + w p * tr.pre p
        = (w p * (M p - tr.pre p) + w p * tr.pre p) + w p * tr.post p := by
            rw [Nat.mul_add]; omega
      _ = w p * (M p - tr.pre p + tr.pre p) + w p * tr.post p := by
            rw [← Nat.mul_add]
      _ = w p * M p + w p * tr.post p := by
            rw [Nat.sub_add_cancel hp]
  have hsum_add :
      (Finset.univ : Finset P).sum (fun p => w p * r60_petriFire M tr p) +
        (Finset.univ : Finset P).sum (fun p => w p * tr.pre p) =
      (Finset.univ : Finset P).sum (fun p => w p * M p) +
        (Finset.univ : Finset P).sum (fun p => w p * tr.post p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => hpt p)
  have hcons :
      (Finset.univ : Finset P).sum (fun p => w p * r60_petriFire M tr p) =
        (Finset.univ : Finset P).sum (fun p => w p * M p) := by
    omega
  refine ⟨hcons, fun p0 => ?_⟩
  rw [← hcons]
  exact Finset.single_le_sum (f := fun p => w p * r60_petriFire M tr p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p0)

/-- **R60_04 (Petri `Order-3` `AND`-Join Synchronization Barrier Exactness — Layer B).**
    At canonical `(a = 16/11, tau = 1/1048576)`, the `Order-3` `AND`-join transition
    `shrinkTau tau ((8 z1 z2 z3) / (a + 8 z1 z2 z3))` outputs **exact `0`** whenever any upstream
    place lacks a token (`z1 = 0 ∨ z2 = 0 ∨ z3 = 0`), and fires into `(65/100, 1)` once all three
    upstream places carry `≥ 7/10`. -/
theorem r60_petri_order3_and_join_synchronization_barrier_iff
    (z1 z2 z3 : ℝ) (_hz1 : 0 ≤ z1) (_hz2 : 0 ≤ z2) (_hz3 : 0 ≤ z3) :
    let a : ℝ := 16 / 11
    let tau : ℝ := 1 / 1048576
    let J := shrinkTau tau ((8 * (z1 * z2 * z3)) / (a + 8 * (z1 * z2 * z3)))
    ((z1 = 0 ∨ z2 = 0 ∨ z3 = 0) → J = 0) ∧
    ((7 / 10 ≤ z1 ∧ 7 / 10 ≤ z2 ∧ 7 / 10 ≤ z3) → 65 / 100 < J ∧ J < 1) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hzero
    have hprod0 : z1 * z2 * z3 = 0 := by
      rcases hzero with rfl | rfl | rfl <;> ring
    rw [hprod0]
    norm_num [shrinkTau]
  · rintro ⟨h1, h2, h3⟩
    have h12 : (49 / 100 : ℝ) ≤ z1 * z2 := by nlinarith
    have h123 : (343 / 1000 : ℝ) ≤ z1 * z2 * z3 := by nlinarith
    have hden_pos : 0 < (16 / 11 : ℝ) + 8 * (z1 * z2 * z3) := by linarith
    have hy_lb : (652 / 1000 : ℝ) <
        (8 * (z1 * z2 * z3)) / ((16 / 11 : ℝ) + 8 * (z1 * z2 * z3)) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    have hy_ub : (8 * (z1 * z2 * z3)) / ((16 / 11 : ℝ) + 8 * (z1 * z2 * z3)) < 1 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    unfold shrinkTau
    rw [if_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- **R60_05 (Circular-Wait Uncontrolled Siphon Deadlock vs. Controlled-Siphon Monitor Liveness — Layer C).**
    In the 6-place 2-worker / 2-resource circular-wait Petri net, uncontrolled simultaneous resource
    acquisition (`t_acq1` then `t_acq2`) empties the resource siphon `{R1, R2}` (`M_dead 4 + M_dead 5 = 0`)
    and deadlocks all `4` transitions, whereas enforcing the Ezpeleta–Colom–Martínez monitor invariant
    `M 1 + M 3 ≤ 1` preserves `1 ≤ M 4 + M 5` and guarantees at least one enabled transition at every
    reachable marking. -/
theorem r60_circular_wait_uncontrolled_siphon_deadlock_vs_monitor_liveness :
    let t_acq1 : r60_PetriTransition (Fin 6) := ⟨![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0]⟩
    let t_fin1 : r60_PetriTransition (Fin 6) := ⟨![0, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 1]⟩
    let t_acq2 : r60_PetriTransition (Fin 6) := ⟨![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 0]⟩
    let t_fin2 : r60_PetriTransition (Fin 6) := ⟨![0, 0, 0, 1, 1, 0], ![0, 0, 1, 0, 1, 1]⟩
    let M0 : Fin 6 → ℕ := ![1, 0, 1, 0, 1, 1]
    let M1 := r60_petriFire M0 t_acq1
    let M_dead := r60_petriFire M1 t_acq2
    r60_petriEnabled M0 t_acq1 ∧
    r60_petriEnabled M1 t_acq2 ∧
    M_dead 4 + M_dead 5 = 0 ∧
    ¬ r60_petriEnabled M_dead t_acq1 ∧
    ¬ r60_petriEnabled M_dead t_fin1 ∧
    ¬ r60_petriEnabled M_dead t_acq2 ∧
    ¬ r60_petriEnabled M_dead t_fin2 ∧
    (∀ M : Fin 6 → ℕ,
      M 0 + M 1 = 1 → M 2 + M 3 = 1 → M 4 + M 1 = 1 → M 5 + M 3 = 1 → M 1 + M 3 ≤ 1 →
      1 ≤ M 4 + M 5 ∧
      (r60_petriEnabled M t_acq1 ∨ r60_petriEnabled M t_fin1 ∨
       r60_petriEnabled M t_acq2 ∨ r60_petriEnabled M t_fin2)) := by
  dsimp only
  refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro h; have h4 := h 4; revert h4; decide
  · intro h; have h5 := h 5; revert h5; decide
  · intro h; have h5 := h 5; revert h5; decide
  · intro h; have h4 := h 4; revert h4; decide
  · intro M h01 h23 h41 h53 hmon
    refine ⟨by omega, ?_⟩
    by_cases hm1 : M 1 = 0
    · by_cases hm3 : M 3 = 0
      · left
        intro p; fin_cases p <;> simp <;> omega
      · right; right; right
        intro p; fin_cases p <;> simp <;> omega
    · right; left
      intro p; fin_cases p <;> simp <;> omega

/-- **R60_06 (Controlled-Siphon Monitor Pure-Shunt Deadlock Prevention with Zero Uncontested Drag — Layer A).**
    Attaching pure-shunt monitor edge `⟨.zero, d_mon, [hold_A]⟩` to conflicting resource acquisition
    node `acq_B` on `OneLawHypergraph N` suppresses `ol1Step ... acq_B` to **exact `0`** when `hold_A`
    holds the complementary resource above the shunt threshold, while exerting **exact `0` drag**
    (`ol1Step G_mon = ol1Step G_free` everywhere) whenever `z hold_A = 0`. -/
theorem r60_controlled_siphon_monitor_shunt_blocks_deadlock_zero_uncontested_drag
    {N : ℕ} (G_free : OneLawHypergraph N) (g gL tau : ℝ)
    (acq_B hold_A : Fin N) (d_mon : ℕ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) :
    let e_mon : OneLawTerm N := ⟨TermSign.zero, d_mon, [hold_A]⟩
    let G_mon : OneLawHypergraph N :=
      ⟨fun i => if i = acq_B then e_mon :: G_free.incoming i else G_free.incoming i⟩
    (u acq_B = 0 → 0 ≤ z hold_A → 0 ≤ G_free.signedSum z acq_B →
      g * G_free.signedSum z acq_B ≤
        tau * (gL + g * ((d_mon : ℝ) * z hold_A + G_free.denomSum z acq_B)) →
      ol1Step g gL tau G_mon u z acq_B = 0) ∧
    (z hold_A = 0 → ∀ i : Fin N,
      ol1Step g gL tau G_mon u z i = ol1Step g gL tau G_free u z i) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hu0 hzA hS_nn hbound
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [ite_true, List.map_cons, List.map_nil, List.sum_cons, TermSign.toReal,
      zero_mul, zero_add, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one]
    rw [hu0, abs_zero, zero_add, add_zero, abs_of_nonneg hzA]
    change shrinkTau tau ((g * G_free.signedSum z acq_B) /
      (gL + g * ((d_mon : ℝ) * z hold_A + G_free.denomSum z acq_B))) = 0
    have hD_free : 0 ≤ G_free.denomSum z acq_B := denomSum_nonneg G_free z acq_B
    have hdm_nn : 0 ≤ (d_mon : ℝ) * z hold_A := mul_nonneg (Nat.cast_nonneg _) hzA
    have hden_pos : 0 < gL + g * ((d_mon : ℝ) * z hold_A + G_free.denomSum z acq_B) := by nlinarith
    have hy_nn : 0 ≤ (g * G_free.signedSum z acq_B) /
        (gL + g * ((d_mon : ℝ) * z hold_A + G_free.denomSum z acq_B)) :=
      div_nonneg (mul_nonneg (le_of_lt hg) hS_nn) (le_of_lt hden_pos)
    have hy_le : (g * G_free.signedSum z acq_B) /
        (gL + g * ((d_mon : ℝ) * z hold_A + G_free.denomSum z acq_B)) ≤ tau :=
      (div_le_iff₀ hden_pos).2 hbound
    unfold shrinkTau
    rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
  · intro hzA0 i
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    by_cases hi : i = acq_B
    · subst hi
      simp [OneLawTerm.evalProd, hzA0, TermSign.toReal]
    · simp [hi]

/-! ## §2. Rung 61 — Bellman Dynamic Programming, HJB Contraction & Positive-Cone Greedy Action Selection -/

/-- One-step deterministic discounted Bellman optimality backup `(T V)(s) = max_a (R(s,a) + γ V(next(s,a)))`. -/
noncomputable def r61_bellmanBackup {S A : Type} [Fintype A] [Nonempty A]
    (gamma : ℝ) (rew : S → A → ℝ) (next : S → A → S) (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => rew s a + gamma * V (next s a))

/-- `H`-step discounted return of stationary policy `pi` with terminal value `V_term`. -/
def r61_policyReturn {S A : Type}
    (gamma : ℝ) (rew : S → A → ℝ) (next : S → A → S) (V_term : S → ℝ) (pi : S → A) :
    ℕ → S → ℝ
  | 0, s => V_term s
  | H + 1, s => rew s (pi s) + gamma * r61_policyReturn gamma rew next V_term pi H (next s (pi s))

/-- **R61_01 (Discounted Bellman Operator Monotonicity & Exact `‖·‖_∞` Contraction — Layer C).**
    For any `γ ≥ 0`, `r61_bellmanBackup` is order-preserving (`V1 ≤ V2 ⇒ T V1 ≤ T V2`) and
    satisfies the exact sup-norm contraction bound `|(T V1)(s) - (T V2)(s)| ≤ γ sup_{s'} |V1(s') - V2(s')|`. -/
theorem r61_discounted_bellman_operator_sup_norm_contraction_and_monotonicity
    {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (gamma : ℝ) (hgamma : 0 ≤ gamma) (rew : S → A → ℝ) (next : S → A → S) (V1 V2 : S → ℝ) :
    ((∀ s : S, V1 s ≤ V2 s) →
      ∀ s : S, r61_bellmanBackup gamma rew next V1 s ≤ r61_bellmanBackup gamma rew next V2 s) ∧
    (∀ s : S,
      |r61_bellmanBackup gamma rew next V1 s - r61_bellmanBackup gamma rew next V2 s| ≤
        gamma * Finset.univ.sup' Finset.univ_nonempty (fun s' : S => |V1 s' - V2 s'|)) := by
  refine ⟨?_, ?_⟩
  · intro hle s
    unfold r61_bellmanBackup
    refine Finset.sup'_le _ _ (fun a ha => ?_)
    have h1 : rew s a + gamma * V1 (next s a) ≤ rew s a + gamma * V2 (next s a) := by
      have hm := mul_le_mul_of_nonneg_left (hle (next s a)) hgamma
      linarith
    exact le_trans h1
      (Finset.le_sup' (f := fun a' => rew s a' + gamma * V2 (next s a')) ha)
  · intro s
    set D := Finset.univ.sup' Finset.univ_nonempty (fun s' : S => |V1 s' - V2 s'|)
    have hle_D : ∀ s' : S, |V1 s' - V2 s'| ≤ D := fun s' =>
      Finset.le_sup' (f := fun x : S => |V1 x - V2 x|) (Finset.mem_univ s')
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : r61_bellmanBackup gamma rew next V1 s ≤
          r61_bellmanBackup gamma rew next V2 s + gamma * D := by
        unfold r61_bellmanBackup
        refine Finset.sup'_le _ _ (fun a ha => ?_)
        have hd : V1 (next s a) - V2 (next s a) ≤ D :=
          le_trans (le_abs_self _) (hle_D (next s a))
        have hm : gamma * (V1 (next s a) - V2 (next s a)) ≤ gamma * D :=
          mul_le_mul_of_nonneg_left hd hgamma
        have hbase : rew s a + gamma * V2 (next s a) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun a' => rew s a' + gamma * V2 (next s a')) :=
          Finset.le_sup' (f := fun a' => rew s a' + gamma * V2 (next s a')) ha
        linarith
      linarith
    · have h2 : r61_bellmanBackup gamma rew next V2 s ≤
          r61_bellmanBackup gamma rew next V1 s + gamma * D := by
        unfold r61_bellmanBackup
        refine Finset.sup'_le _ _ (fun a ha => ?_)
        have hd : V2 (next s a) - V1 (next s a) ≤ D := by
          have habs : |V2 (next s a) - V1 (next s a)| = |V1 (next s a) - V2 (next s a)| :=
            abs_sub_comm _ _
          exact le_trans (le_abs_self _) (habs ▸ hle_D (next s a))
        have hm : gamma * (V2 (next s a) - V1 (next s a)) ≤ gamma * D :=
          mul_le_mul_of_nonneg_left hd hgamma
        have hbase : rew s a + gamma * V1 (next s a) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun a' => rew s a' + gamma * V1 (next s a')) :=
          Finset.le_sup' (f := fun a' => rew s a' + gamma * V1 (next s a')) ha
        linarith
      linarith

/-- **R61_02 (Bellman Fixed-Point Policy Upper Bound & Greedy Policy Exact Optimality — Layer C).**
    If `V_star` is a Bellman fixed point (`T V_star = V_star`) and `pi_star` selects a Bellman-greedy
    action at every state, then across every horizon `H ∈ ℕ`, every policy `pi` satisfies
    `r61_policyReturn ... pi H s ≤ V_star s` while `pi_star` attains exact equality `= V_star s`. -/
theorem r61_bellman_fixed_point_policy_evaluation_upper_bound_and_greedy_optimality
    {S A : Type} [Fintype A] [Nonempty A]
    (gamma : ℝ) (hgamma : 0 ≤ gamma) (rew : S → A → ℝ) (next : S → A → S)
    (V_star : S → ℝ) (hfix : ∀ s : S, r61_bellmanBackup gamma rew next V_star s = V_star s)
    (pi pi_star : S → A)
    (hgreedy : ∀ s : S, rew s (pi_star s) + gamma * V_star (next s (pi_star s)) = V_star s) :
    ∀ (H : ℕ) (s : S),
      r61_policyReturn gamma rew next V_star pi H s ≤ V_star s ∧
      r61_policyReturn gamma rew next V_star pi_star H s = V_star s := by
  intro H
  induction H with
  | zero =>
    intro s
    exact ⟨le_rfl, rfl⟩
  | succ H ih =>
    intro s
    refine ⟨?_, ?_⟩
    · simp only [r61_policyReturn]
      have hnext := (ih (next s (pi s))).1
      have hm := mul_le_mul_of_nonneg_left hnext hgamma
      have hsup : rew s (pi s) + gamma * V_star (next s (pi s)) ≤
          r61_bellmanBackup gamma rew next V_star s :=
        Finset.le_sup' (f := fun a => rew s a + gamma * V_star (next s a)) (Finset.mem_univ (pi s))
      linarith [hfix s]
    · simp only [r61_policyReturn, (ih (next s (pi_star s))).2, hgreedy s]

/-- **R61_03 (Positive-Cone `Order-2` `Q(s,a)` Backup Monotonicity & Zero-Hazard Absorption — Layer A).**
    On `OneLawHypergraph N`, an `Order-2` state-action backup node `q_sa` (`[⟨.pos, m_b, [r_node, v_next]⟩]`,
    `u q_sa = 0`) is non-negative, order-preserving in `(r_node, v_next)` over the positive cone, and
    absorbs zero-survival fatal hazard transitions (`v_next = 0` or `r_node = 0`) to **exact `0`**
    (unlike `Order-1` additive `r_node + v_next`, which leaks positive lure reward into fatal states). -/
theorem r61_positive_cone_q_branch_order2_backup_monotonicity_and_hazard_zero
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (q_sa r_node v_next : Fin N) (m_b : ℕ) (u z1 z2 : Fin N → ℝ)
    (hu0 : u q_sa = 0)
    (hinc : G.incoming q_sa = [⟨TermSign.pos, m_b, [r_node, v_next]⟩])
    (hz1_nn : ∀ i, 0 ≤ z1 i) (hz_le : ∀ i, z1 i ≤ z2 i) :
    (0 ≤ ol1Step g gL tau G u z1 q_sa ∧
      ol1Step g gL tau G u z1 q_sa ≤ ol1Step g gL tau G u z2 q_sa) ∧
    ((z1 r_node = 0 ∨ z1 v_next = 0) → ol1Step g gL tau G u z1 q_sa = 0) := by
  have hz2_nn : ∀ i, 0 ≤ z2 i := fun i => le_trans (hz1_nn i) (hz_le i)
  have hprod_le : z1 r_node * z1 v_next ≤ z2 r_node * z2 v_next :=
    mul_le_mul (hz_le r_node) (hz_le v_next) (hz1_nn v_next) (hz2_nn r_node)
  have hprod1_nn : 0 ≤ z1 r_node * z1 v_next := mul_nonneg (hz1_nn r_node) (hz1_nn v_next)
  have hprod2_nn : 0 ≤ z2 r_node * z2 v_next := le_trans hprod1_nn hprod_le
  set x1 : ℝ := g * ((m_b : ℝ) * (z1 r_node * z1 v_next))
  set x2 : ℝ := g * ((m_b : ℝ) * (z2 r_node * z2 v_next))
  have hx1_nn : 0 ≤ x1 := mul_nonneg hg (mul_nonneg (Nat.cast_nonneg _) hprod1_nn)
  have hx_le : x1 ≤ x2 :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)) hg
  have ht1 : ol1Target g gL G u z1 q_sa = x1 / (gL + x1) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc, hu0]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hprod1_nn, x1, mul_assoc]
  have ht2 : ol1Target g gL G u z2 q_sa = x2 / (gL + x2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc, hu0]
    simp [OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hprod2_nn, x2, mul_assoc]
  have hd1 : 0 < gL + x1 := by linarith
  have hd2 : 0 < gL + x2 := by linarith
  have hy1_nn : 0 ≤ x1 / (gL + x1) := div_nonneg hx1_nn (le_of_lt hd1)
  have hy_le : x1 / (gL + x1) ≤ x2 / (gL + x2) := by
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold ol1Step; rw [ht1]
    exact shrinkTau_nonneg_of_nonneg htau hy1_nn
  · unfold ol1Step; rw [ht1, ht2]
    exact shrinkTau_mono_nonneg htau hy1_nn hy_le
  · intro hzero
    unfold ol1Step; rw [ht1]
    have hx1_zero : x1 = 0 := by
      rcases hzero with hr0 | hv0
      · simp [x1, hr0]
      · simp [x1, hv0]
    rw [hx1_zero, zero_div]
    exact shrinkTau_zero htau

/-- **R61_04 (Mutual-Shunt Greedy Action Selector Preserves Bellman `Q`-Order — Layer A).**
    On `OneLawHypergraph N`, two competing action nodes `(act1, act2)` driven by `Q`-branches
    `(q1, q2)` (`m_q ≥ 1`) and coupled by symmetric `Order-2` pure lateral shunts `d_lat` strictly
    preserve greedy Bellman action ordering (`0 ≤ z q2 < z q1` and `0 ≤ z act2 ≤ z act1` imply
    `ol1Target act2 < ol1Target act1` and strict `ol1Step act2 < ol1Step act1` whenever active). -/
theorem r61_mutual_shunt_greedy_action_selector_preserves_bellman_q_order
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (act1 act2 q1 q2 : Fin N) (m_q d_lat : ℕ) (hmq : 1 ≤ m_q)
    (u z : Fin N → ℝ) (hu1 : u act1 = 0) (hu2 : u act2 = 0)
    (hinc1 : G.incoming act1 = [⟨TermSign.pos, m_q, [q1]⟩, ⟨TermSign.zero, d_lat, [act2, act2]⟩])
    (hinc2 : G.incoming act2 = [⟨TermSign.pos, m_q, [q2]⟩, ⟨TermSign.zero, d_lat, [act1, act1]⟩])
    (hq_ord : 0 ≤ z q2 ∧ z q2 < z q1)
    (ha_ord : 0 ≤ z act2 ∧ z act2 ≤ z act1) :
    ol1Target g gL G u z act2 < ol1Target g gL G u z act1 ∧
    ol1Step g gL tau G u z act2 ≤ ol1Step g gL tau G u z act1 ∧
    (0 < ol1Step g gL tau G u z act1 →
      ol1Step g gL tau G u z act2 < ol1Step g gL tau G u z act1) := by
  have hq1_nn : 0 ≤ z q1 := le_trans hq_ord.1 (le_of_lt hq_ord.2)
  have ha1_nn : 0 ≤ z act1 := le_trans ha_ord.1 ha_ord.2
  have ha2_sq_nn : 0 ≤ z act2 * z act2 := mul_nonneg ha_ord.1 ha_ord.1
  have ha1_sq_nn : 0 ≤ z act1 * z act1 := mul_nonneg ha1_nn ha1_nn
  have ha_sq_le : z act2 * z act2 ≤ z act1 * z act1 :=
    mul_le_mul ha_ord.2 ha_ord.2 ha_ord.1 ha1_nn
  set x_lo : ℝ := g * ((m_q : ℝ) * z q2)
  set x_hi : ℝ := g * ((m_q : ℝ) * z q1)
  set c_lo : ℝ := gL + g * ((d_lat : ℝ) * (z act1 * z act1))
  set c_hi : ℝ := gL + g * ((d_lat : ℝ) * (z act2 * z act2))
  have hm_pos : (0 : ℝ) < (m_q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hmq)
  have hx_lo_nn : 0 ≤ x_lo :=
    mul_nonneg (le_of_lt hg) (mul_nonneg (le_of_lt hm_pos) hq_ord.1)
  have hx_lt : x_lo < x_hi :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq_ord.2 hm_pos) hg
  have hc_hi_pos : 0 < c_hi := by
    have : 0 ≤ g * ((d_lat : ℝ) * (z act2 * z act2)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg _) ha2_sq_nn)
    linarith
  have hc_le : c_hi ≤ c_lo := by
    have : g * ((d_lat : ℝ) * (z act2 * z act2)) ≤ g * ((d_lat : ℝ) * (z act1 * z act1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_sq_le (Nat.cast_nonneg _)) (le_of_lt hg)
    linarith
  have ht1 : ol1Target g gL G u z act1 = x_hi / (c_hi + x_hi) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc1, hu1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TermSign.toReal,
      OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one, abs_zero, zero_add, add_zero]
    rw [abs_of_nonneg hq1_nn, abs_of_nonneg ha2_sq_nn]
    dsimp only [x_hi, c_hi]
    ring
  have ht2 : ol1Target g gL G u z act2 = x_lo / (c_lo + x_lo) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc2, hu2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TermSign.toReal,
      OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one, abs_zero, zero_add, add_zero]
    rw [abs_of_nonneg hq_ord.1, abs_of_nonneg ha1_sq_nn]
    dsimp only [x_lo, c_lo]
    ring
  unfold ol1Step
  rw [ht1, ht2]
  exact div_add_strict_order_and_shrinkTau htau hx_lo_nn hx_lt hc_hi_pos hc_le

/-- **R61_05 (Myopic Horizon-1 Greedy Trap vs. Discounted Bellman Policy Reversal — Layer C).**
    Between a terminal lure trap (`Q_trap = 3/4`) and a long-horizon investment path
    (`Q_invest(γ) = 1/2 + γ / (1 - γ)`, `0 ≤ γ < 1`), a myopic `γ = 0` greedy policy falls into the
    trap (`Q_invest(0) < Q_trap`), whereas Bellman value propagation reverses preference strictly
    in favor of investment if and only if `1/5 < γ`. -/
theorem r61_myopic_horizon1_greedy_trap_vs_discounted_bellman_reversal
    (gamma : ℝ) (_hgamma0 : 0 ≤ gamma) (hgamma1 : gamma < 1) :
    let Q_trap : ℝ := 3 / 4
    let Q_invest := fun g_disc : ℝ => (1 / 2 : ℝ) + g_disc / (1 - g_disc)
    Q_invest 0 < Q_trap ∧ (Q_trap < Q_invest gamma ↔ (1 / 5 : ℝ) < gamma) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have h1mg : 0 < 1 - gamma := by linarith
  constructor
  · intro hlt
    have hdiv : (1 / 4 : ℝ) < gamma / (1 - gamma) := by linarith
    rw [lt_div_iff₀ h1mg] at hdiv
    linarith
  · intro hg
    have hdiv : (1 / 4 : ℝ) < gamma / (1 - gamma) := by
      rw [lt_div_iff₀ h1mg]
      linarith
    linarith

/-- **R61_06 (Absorbing Terminal-Zero & Reward-Beacon Asynchronous HJB Boundary Invariance — Layer A).**
    On `OneLawHypergraph N`, across every asynchronous schedule `(S, r)` and **all `t ∈ ℕ`**,
    absorbing zero-value hazard boundary nodes (`ZeroTerm`) stay pinned at **exact `0`** while
    constant-drive reward beacons (`Beacon`, `G.incoming b = []`) stay pinned at their exact
    equilibrium value `shrinkTau tau (u0 b / (gL + |u0 b|))`. -/
theorem r61_absorbing_terminal_and_reward_beacon_async_boundary_invariance
    {N : ℕ} (G : OneLawHypergraph N) (ZeroTerm Beacon : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u0 z0 : Fin N → ℝ)
    (hu_zero : ∀ v : Fin N, ZeroTerm v → u0 v = 0)
    (hgated_zero : ∀ v : Fin N, ZeroTerm v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      ∃ w ∈ e.factors, ZeroTerm w)
    (hz0_zero : ∀ v : Fin N, ZeroTerm v → z0 v = 0)
    (hbeac_inc : ∀ b : Fin N, Beacon b → G.incoming b = [])
    (hz0_beac : ∀ b : Fin N, Beacon b → z0 b = shrinkTau tau (u0 b / (gL + |u0 b|))) :
    ∀ t : ℕ,
      (∀ v : Fin N, ZeroTerm v → ol1AsyncIter g gL tau G S r (fun _ => u0) z0 t v = 0) ∧
      (∀ b : Fin N, Beacon b → ol1AsyncIter g gL tau G S r (fun _ => u0) z0 t b = z0 b) := by
  intro t
  induction t with
  | zero =>
    exact ⟨hz0_zero, fun _ _ => rfl⟩
  | succ t ih =>
    rcases ih with ⟨ih_zero, ih_beac⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [ol1AsyncIter, ol1AsyncStep]
      have hstep0 : ol1Step g gL tau G u0 (ol1AsyncIter g gL tau G S r (fun _ => u0) z0 t) v = 0 :=
        ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u0
          (ol1AsyncIter g gL tau G S r (fun _ => u0) z0 t) v (hu_zero v hv)
          (fun e he hs => by
            obtain ⟨w, hw_mem, hw_z⟩ := hgated_zero v hv e he hs
            exact ⟨w, hw_mem, ih_zero w hw_z⟩)
      rw [ih_zero v hv, hstep0]
      split_ifs <;> ring
    · intro b hb
      simp only [ol1AsyncIter, ol1AsyncStep]
      have hstep_b :
          ol1Step g gL tau G u0 (ol1AsyncIter g gL tau G S r (fun _ => u0) z0 t) b = z0 b := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hbeac_inc b hb]
        simp [hz0_beac b hb]
      rw [ih_beac b hb, hstep_b]
      split_ifs <;> ring

/-! ## §3. Rung 62 — Koopman & Perron–Frobenius Operator Theory on One-Law Hypergraphs -/

/-- Exact infinite-dimensional Koopman composition operator `(K ψ)(z) = ψ(ol1Step(z))` on `Fin N → ℝ`. -/
noncomputable def r62_ol1Koopman {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (u : Fin N → ℝ) (psi : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → ℝ :=
  fun z => psi (ol1Step g gL tau G u z)

/-- **R62_01 (Koopman Operator Exact Linearity, Multiplicativity & `ol1Iter` Conjugacy — Layer A).**
    Despite the rational-divisive + `shrinkTau` nonlinearity of `ol1Step`, `r62_ol1Koopman` is
    globally linear, preserves pointwise products of observables (`K(ψ1 · ψ2) = K ψ1 · K ψ2`),
    and satisfies exact `t`-step semi-group conjugacy `(K^[t] ψ)(z0) = ψ(ol1Iter z0 t)` for all `t ∈ ℕ`. -/
theorem r62_koopman_operator_exact_linearity_multiplicativity_and_ol1Iter_conjugacy
    {N : ℕ} (g gL tau c1 c2 : ℝ) (G : OneLawHypergraph N) (u : Fin N → ℝ)
    (psi1 psi2 : (Fin N → ℝ) → ℝ) :
    r62_ol1Koopman g gL tau G u (fun z => c1 * psi1 z + c2 * psi2 z) =
      (fun z => c1 * r62_ol1Koopman g gL tau G u psi1 z +
                c2 * r62_ol1Koopman g gL tau G u psi2 z) ∧
    r62_ol1Koopman g gL tau G u (fun z => psi1 z * psi2 z) =
      (fun z => r62_ol1Koopman g gL tau G u psi1 z *
                r62_ol1Koopman g gL tau G u psi2 z) ∧
    (∀ (t : ℕ) (z0 : Fin N → ℝ),
      ((r62_ol1Koopman g gL tau G u)^[t] psi1) z0 =
        psi1 (ol1Iter g gL tau G (fun _ => u) z0 t)) := by
  have hiter : ∀ (t : ℕ) (psi : (Fin N → ℝ) → ℝ) (z0 : Fin N → ℝ),
      ((r62_ol1Koopman g gL tau G u)^[t] psi) z0 =
        psi (ol1Iter g gL tau G (fun _ => u) z0 t) := by
    intro t
    induction t with
    | zero => intros; rfl
    | succ t ih =>
      intro psi z0
      rw [Function.iterate_succ_apply, ih (r62_ol1Koopman g gL tau G u psi) z0]
      rfl
  exact ⟨rfl, rfl, fun t z0 => hiter t psi1 z0⟩

/-- **R62_02 (Exact 2D Projective Reciprocal Koopman Subspace & Closed-Form Eigenfunction — Layer C).**
    For the `k = 1` One-Law / Michaelis–Menten rational map `F(z) = m z / (a + m z)` (`a, m, z0 > 0`),
    the reciprocal observable `1 / z` closes **exactly** in the 2D subspace `span{1, 1/z}` with
    **zero Carleman truncation error** (`1 / F(z0) = (a/m)(1/z0) + 1`), yielding exact global
    Koopman eigenfunction `ψ(w) = 1/w - m/(m - a)` with eigenvalue `λ = a / m` across all `t ∈ ℕ`. -/
theorem r62_exact_2d_reciprocal_koopman_subspace_and_eigenfunction_for_k1_one_law
    (a m z0 : ℝ) (ha : 0 < a) (hm : 0 < m) (hz0 : 0 < z0) :
    let F := fun z : ℝ => (m * z) / (a + m * z)
    0 < F z0 ∧
    1 / F z0 = (a / m) * (1 / z0) + 1 ∧
    (m ≠ a →
      let psi := fun w : ℝ => 1 / w - m / (m - a)
      ∀ t : ℕ, 0 < (F^[t]) z0 ∧ psi ((F^[t]) z0) = (a / m) ^ t * psi z0) := by
  dsimp only
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hstep_pos : ∀ w : ℝ, 0 < w → 0 < (m * w) / (a + m * w) := fun w hw => by positivity
  have hstep_rec : ∀ w : ℝ, 0 < w → 1 / ((m * w) / (a + m * w)) = (a / m) * (1 / w) + 1 := by
    intro w hw
    have hw_ne : w ≠ 0 := ne_of_gt hw
    have hden_ne : a + m * w ≠ 0 := by positivity
    field_simp
  refine ⟨hstep_pos z0 hz0, hstep_rec z0 hz0, ?_⟩
  intro hma t
  have hma_sub : m - a ≠ 0 := sub_ne_zero.2 hma
  induction t with
  | zero =>
    simp [hz0]
  | succ t ih =>
    rcases ih with ⟨hwt_pos, ih_eq⟩
    rw [Function.iterate_succ_apply']
    set wt := ((fun z : ℝ => (m * z) / (a + m * z))^[t]) z0
    refine ⟨hstep_pos wt hwt_pos, ?_⟩
    rw [hstep_rec wt hwt_pos]
    have halg : (a / m) * (1 / wt) + 1 - m / (m - a) = (a / m) * (1 / wt - m / (m - a)) := by
      have hwt_ne : wt ≠ 0 := ne_of_gt hwt_pos
      field_simp
      ring
    rw [halg, ih_eq]
    ring

/-- **R62_03 (Bistable `k = 2` Canonical Latch Disjoint Basin Koopman Invariants — Layer B).**
    At canonical `(a = 16/11, tau = 1/1048576, m = 8)`, the low basin `[0, 1/5]` and high basin
    `[3/10, 1)` are forward-invariant under `F2(w) = shrinkTau tau (8 w^2 / (a + 8 w^2))`, making
    their indicator observables orthogonal `λ = 1` Koopman eigenfunctions across the union of basins. -/
theorem r62_bistable_k2_canonical_latch_disjoint_basin_koopman_invariants
    (z : ℝ) :
    let a : ℝ := 16 / 11
    let tau : ℝ := 1 / 1048576
    let F2 := fun w : ℝ => shrinkTau tau ((8 * w ^ 2) / (a + 8 * w ^ 2))
    let ind_lo := fun w : ℝ => if 0 ≤ w ∧ w ≤ 1 / 5 then (1 : ℝ) else 0
    let ind_hi := fun w : ℝ => if 3 / 10 ≤ w ∧ w < 1 then (1 : ℝ) else 0
    ((0 ≤ z ∧ z ≤ 1 / 5) → 0 ≤ F2 z ∧ F2 z ≤ 1 / 5) ∧
    ((3 / 10 ≤ z ∧ z < 1) → 3 / 10 ≤ F2 z ∧ F2 z < 1) ∧
    (((0 ≤ z ∧ z ≤ 1 / 5) ∨ (3 / 10 ≤ z ∧ z < 1)) →
      ind_lo (F2 z) = ind_lo z ∧ ind_hi (F2 z) = ind_hi z ∧ ind_lo z * ind_hi z = 0) := by
  dsimp only
  have hlo : (0 ≤ z ∧ z ≤ 1 / 5) →
      0 ≤ shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) ∧
      shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) ≤ 1 / 5 := by
    rintro ⟨hz0, hz1⟩
    have hzsq_nn : 0 ≤ z ^ 2 := sq_nonneg z
    have hzsq_ub : z ^ 2 ≤ 1 / 25 := by nlinarith
    have hden_pos : 0 < (16 / 11 : ℝ) + 8 * z ^ 2 := by positivity
    have hy_nn : 0 ≤ (8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2) := by positivity
    have hy_ub : (8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2) ≤ 1 / 5 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    unfold shrinkTau
    split_ifs with h1 h2
    · exact ⟨by linarith, by linarith⟩
    · linarith
    · norm_num
  have hhi : (3 / 10 ≤ z ∧ z < 1) →
      3 / 10 ≤ shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) ∧
      shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) < 1 := by
    rintro ⟨hz0, _hz1⟩
    have hzsq_lb : (9 / 100 : ℝ) ≤ z ^ 2 := by nlinarith
    have hden_pos : 0 < (16 / 11 : ℝ) + 8 * z ^ 2 := by positivity
    have hy_lb : (31 / 100 : ℝ) < (8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    have hy_ub : (8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2) < 1 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    unfold shrinkTau
    rw [if_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hlo, hhi, ?_⟩
  rintro (hb_lo | hb_hi)
  · have hf_lo := hlo hb_lo
    have hnot_hi_z : ¬ (3 / 10 ≤ z ∧ z < 1) := fun h => by linarith [hb_lo.2, h.1]
    have hnot_hi_f : ¬ (3 / 10 ≤ shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) ∧
        shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) < 1) :=
      fun h => by linarith [hf_lo.2, h.1]
    rw [if_pos hf_lo, if_pos hb_lo, if_neg hnot_hi_f, if_neg hnot_hi_z]
    norm_num
  · have hf_hi := hhi hb_hi
    have hnot_lo_z : ¬ (0 ≤ z ∧ z ≤ 1 / 5) := fun h => by linarith [hb_hi.1, h.2]
    have hnot_lo_f : ¬ (0 ≤ shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) ∧
        shrinkTau (1 / 1048576) ((8 * z ^ 2) / ((16 / 11 : ℝ) + 8 * z ^ 2)) ≤ 1 / 5) :=
      fun h => by linarith [hf_hi.1, h.2]
    rw [if_neg hnot_lo_f, if_neg hnot_lo_z, if_pos hf_hi, if_pos hb_hi]
    norm_num

/-- **R62_04 (Degree-`≤ 2` Polynomial Koopman Eigenfunction Impossibility on Bistable Maps — Layer C).**
    On any dynamical map `F : ℝ → ℝ` possessing three distinct fixed points `z0 < z1 < z2` (such as
    a bistable `k = 2` One-Law latch), no non-zero degree-`≤ 2` polynomial observable
    `c0 + c1 z + c2 z^2` can satisfy `(K ψ)(z) = λ ψ(z)` with `λ ≠ 1` (`c0 = c1 = c2 = 0`). -/
theorem r62_degree2_polynomial_koopman_eigenfunction_impossibility_on_bistable_map
    (F : ℝ → ℝ) (z0 z1 z2 lam c0 c1 c2 : ℝ)
    (h01 : z0 < z1) (h12 : z1 < z2)
    (hf0 : F z0 = z0) (hf1 : F z1 = z1) (hf2 : F z2 = z2)
    (hlam : lam ≠ 1)
    (heig : ∀ z : ℝ, (c0 + c1 * F z + c2 * (F z) ^ 2) = lam * (c0 + c1 * z + c2 * z ^ 2)) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have h1mlam : 1 - lam ≠ 0 := sub_ne_zero.2 (Ne.symm hlam)
  have eq0 : c0 + c1 * z0 + c2 * z0 ^ 2 = 0 := by
    have h := heig z0; rw [hf0] at h
    have h' : (1 - lam) * (c0 + c1 * z0 + c2 * z0 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left h1mlam
  have eq1 : c0 + c1 * z1 + c2 * z1 ^ 2 = 0 := by
    have h := heig z1; rw [hf1] at h
    have h' : (1 - lam) * (c0 + c1 * z1 + c2 * z1 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left h1mlam
  have eq2 : c0 + c1 * z2 + c2 * z2 ^ 2 = 0 := by
    have h := heig z2; rw [hf2] at h
    have h' : (1 - lam) * (c0 + c1 * z2 + c2 * z2 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_left h1mlam
  have d01 : c1 + c2 * (z1 + z0) = 0 := by
    have hsub : (z1 - z0) * (c1 + c2 * (z1 + z0)) = 0 := by linarith
    exact (mul_eq_zero.1 hsub).resolve_left (by linarith)
  have d12 : c1 + c2 * (z2 + z1) = 0 := by
    have hsub : (z2 - z1) * (c1 + c2 * (z2 + z1)) = 0 := by linarith
    exact (mul_eq_zero.1 hsub).resolve_left (by linarith)
  have hc2 : c2 = 0 := by
    have hsub : (z2 - z0) * c2 = 0 := by linarith
    exact (mul_eq_zero.1 hsub).resolve_left (by linarith)
  rw [hc2] at d01 eq0
  have hc1 : c1 = 0 := by linarith
  rw [hc1] at eq0
  have hc0 : c0 = 0 := by linarith
  exact ⟨hc0, hc1, hc2⟩

/-- **R62_05 (Perron–Frobenius Ensemble Mass Conservation & Exact Koopman Duality — Layer A).**
    For any probability-weighted `M`-particle ensemble `(particles, w)` (`w ≥ 0`, `∑ w = 1`)
    evolving under `ol1Iter` on `OneLawHypergraph N`, `[0, 1]`-bounded observables preserve
    ensemble expectation bounds `[0, 1]` and satisfy exact Perron–Frobenius / Koopman duality
    `∑ w_m (K^[t] ψ)(x_m) = ∑ w_m ψ(ol1Iter x_m t)`. -/
theorem r62_perron_frobenius_ensemble_mass_conservation_and_koopman_duality
    {N M : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N) (u : Fin N → ℝ)
    (particles : Fin M → (Fin N → ℝ)) (w : Fin M → ℝ)
    (hw_nn : ∀ m : Fin M, 0 ≤ w m)
    (hw_sum : (Finset.univ : Finset (Fin M)).sum w = 1)
    (phi psi : (Fin N → ℝ) → ℝ)
    (hphi : ∀ z : Fin N → ℝ, 0 ≤ phi z ∧ phi z ≤ 1) (t : ℕ) :
    let E_t := (Finset.univ : Finset (Fin M)).sum
      (fun m => w m * phi (ol1Iter g gL tau G (fun _ => u) (particles m) t))
    0 ≤ E_t ∧ E_t ≤ 1 ∧
    (Finset.univ : Finset (Fin M)).sum
      (fun m => w m * (((r62_ol1Koopman g gL tau G u)^[t] psi) (particles m))) =
    (Finset.univ : Finset (Fin M)).sum
      (fun m => w m * psi (ol1Iter g gL tau G (fun _ => u) (particles m) t)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun m _ => mul_nonneg (hw_nn m) (hphi _).1)
  · calc (Finset.univ : Finset (Fin M)).sum
          (fun m => w m * phi (ol1Iter g gL tau G (fun _ => u) (particles m) t))
        ≤ (Finset.univ : Finset (Fin M)).sum (fun m => w m * 1) :=
          Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (hphi _).2 (hw_nn m))
      _ = (Finset.univ : Finset (Fin M)).sum w := by simp
      _ = 1 := hw_sum
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [(r62_koopman_operator_exact_linearity_multiplicativity_and_ol1Iter_conjugacy
      g gL tau 0 0 G u psi psi).2.2 t (particles m)]

/-- **R62_06 (`2^N` Multi-Bit Hypergraph Product-Basin Koopman Invariance & Orthogonality — Layer A).**
    On an `N`-latch positive-cone `OneLawHypergraph N` (`G_bank`), every `N`-bit codeword
    `code : Fin N → Bool` defines a product-basin indicator `Ψ_code` that is invariant across **all
    `t ∈ ℕ`** under `ol1Iter` and mutually orthogonal (`Ψ_c1 · Ψ_c2 = 0` whenever `c1 ≠ c2`),
    certifying `2^N` linearly independent `λ = 1` Koopman invariants. -/
theorem r62_hypergraph_multibit_product_basin_koopman_invariance_all_time
    {N : ℕ} (code1 code2 : Fin N → Bool) (z0 : Fin N → ℝ)
    (hz0_basin : ∀ i : Fin N, (0 ≤ z0 i ∧ z0 i ≤ 1 / 5) ∨ (3 / 10 ≤ z0 i ∧ z0 i < 1)) :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := 1 / 1048576
    let G_bank : OneLawHypergraph N := ⟨fun i => [⟨TermSign.pos, 8, [i, i]⟩]⟩
    let Psi := fun (c : Fin N → Bool) (z : Fin N → ℝ) =>
      (Finset.univ : Finset (Fin N)).prod (fun i =>
        if c i then (if 3 / 10 ≤ z i ∧ z i < 1 then (1 : ℝ) else 0)
        else (if 0 ≤ z i ∧ z i ≤ 1 / 5 then (1 : ℝ) else 0))
    (∀ t : ℕ, Psi code1 (ol1Iter g gL tau G_bank (fun _ _ => 0) z0 t) = Psi code1 z0) ∧
    (code1 ≠ code2 → Psi code1 z0 * Psi code2 z0 = 0) := by
  dsimp only
  set G_bank : OneLawHypergraph N := ⟨fun i => [⟨TermSign.pos, 8, [i, i]⟩]⟩
  have hcoord_eq : ∀ (z : Fin N → ℝ) (i : Fin N),
      ol1Step (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ => 0) z i =
        shrinkTau (1 / 1048576) ((8 * (z i) ^ 2) / ((16 / 11 : ℝ) + 8 * (z i) ^ 2)) := by
    intro z i
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [G_bank, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      TermSign.toReal, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      abs_zero, zero_add, add_zero]
    have hsq : 0 ≤ z i * z i := mul_self_nonneg (z i)
    rw [abs_of_nonneg hsq]
    congr 1
    have hden1 : (1 / 2 : ℝ) + (11 / 32 : ℝ) * (8 * (z i * z i)) ≠ 0 := by positivity
    have hden2 : (16 / 11 : ℝ) + 8 * (z i) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcoord_inv : ∀ t : ℕ, ∀ i : Fin N,
      ((0 ≤ ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i ∧
        ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i ≤ 1 / 5) ∨
       (3 / 10 ≤ ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i ∧
        ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i < 1)) ∧
      (∀ b : Bool,
        (if b then
          (if 3 / 10 ≤ ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i ∧
              ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i < 1
           then (1 : ℝ) else 0)
         else
          (if 0 ≤ ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i ∧
              ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i ≤ 1 / 5
           then (1 : ℝ) else 0)) =
        (if b then (if 3 / 10 ≤ z0 i ∧ z0 i < 1 then (1 : ℝ) else 0)
         else (if 0 ≤ z0 i ∧ z0 i ≤ 1 / 5 then (1 : ℝ) else 0))) := by
    intro t
    induction t with
    | zero =>
      intro i
      exact ⟨hz0_basin i, fun _ => rfl⟩
    | succ t ih =>
      intro i
      simp only [ol1Iter, hcoord_eq]
      have h62_3 := r62_bistable_k2_canonical_latch_disjoint_basin_koopman_invariants
        (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i)
      dsimp only at h62_3
      have hbas_t := (ih i).1
      have hbas_next :
          (0 ≤ shrinkTau (1 / 1048576) ((8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2) /
                ((16 / 11 : ℝ) + 8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2)) ∧
            shrinkTau (1 / 1048576) ((8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2) /
                ((16 / 11 : ℝ) + 8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2)) ≤ 1 / 5) ∨
          (3 / 10 ≤ shrinkTau (1 / 1048576) ((8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2) /
                ((16 / 11 : ℝ) + 8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2)) ∧
            shrinkTau (1 / 1048576) ((8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2) /
                ((16 / 11 : ℝ) + 8 * (ol1Iter (11 / 32) (1 / 2) (1 / 1048576) G_bank (fun _ _ => 0) z0 t i) ^ 2)) < 1) := by
        rcases hbas_t with hlo | hhi
        · exact Or.inl (h62_3.1 hlo)
        · exact Or.inr (h62_3.2.1 hhi)
      refine ⟨hbas_next, fun b => ?_⟩
      have hind := h62_3.2.2 hbas_t
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hind.1.trans ((ih i).2 false)
      · simp only [↓reduceIte]
        exact hind.2.1.trans ((ih i).2 true)
  refine ⟨?_, ?_⟩
  · intro t
    exact Finset.prod_congr rfl (fun i _ => (hcoord_inv t i).2 (code1 i))
  · intro hneq
    have hex : ∃ i0 : Fin N, code1 i0 ≠ code2 i0 := by
      by_contra h
      apply hneq
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i0, hi0⟩ := hex
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    have h62_3 := (r62_bistable_k2_canonical_latch_disjoint_basin_koopman_invariants (z0 i0)).2.2
      (hz0_basin i0)
    dsimp only at h62_3
    cases hc1 : code1 i0 <;> cases hc2 : code2 i0
    · exfalso; exact hi0 (hc1.trans hc2.symm)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h62_3.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mul_comm]
      exact h62_3.2.2
    · exfalso; exact hi0 (hc1.trans hc2.symm)

/-! ## §4. Rung 63 — Zero-Error Shannon Capacity, Confusion Graphs & Mutual-Shunt MAP Decoding -/

/-- Noisy pentagon `C_5` channel transition relation (`y ∈ {x, (x + 1) mod 5}`). -/
def r63_pentagonPossible (x y : Fin 5) : Bool :=
  (y == x) || (y == ⟨(x.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩)

/-- Shannon–Lovász 2-symbol supermultiplicative 5-code `{(0,0), (1,2), (2,4), (3,1), (4,3)}` on `C_5²`. -/
def r63_shannonPentagon5 : Fin 5 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 4)
  | ⟨3, _⟩ => (3, 1)
  | ⟨4, _⟩ => (4, 3)

/-- **R63_01 (Shannon Zero-Error Codebook ↔ Confusion-Graph Independent Set — Layer C).**
    A `K`-message codebook `C : Fin K → X` over transition relation `Possible : X → Y → Prop`
    achieves zero-error unique decoding across every reachable output `y : Y` if and only if
    `C` is an injective independent set in Shannon's confusion graph (`Confusable`). -/
theorem r63_shannon_confusion_graph_independent_set_zero_error_iff
    {X Y : Type} {K : ℕ} (Possible : X → Y → Prop) (C : Fin K → X) :
    let Confusable := fun x1 x2 : X => ∃ y : Y, Possible x1 y ∧ Possible x2 y
    (∀ (c1 c2 : Fin K) (y : Y), Possible (C c1) y → Possible (C c2) y → c1 = c2) ↔
    (∀ c1 c2 : Fin K, c1 ≠ c2 → ¬ Confusable (C c1) (C c2)) := by
  dsimp only
  constructor
  · intro hdec c1 c2 hne ⟨y, hy1, hy2⟩
    exact hne (hdec c1 c2 y hy1 hy2)
  · intro hind c1 c2 y hy1 hy2
    by_contra hne
    exact hind c1 c2 hne ⟨y, hy1, hy2⟩

/-- **R63_02 (Pentagon `C_5` 1-Symbol Capacity Wall `α(C_5) = 2` vs. Lovász 2-Symbol 5-Code `α(C_5²) = 5` — Layer C).**
    On the 5-cycle noisy channel `C_5`, every 3-message 1-symbol codebook suffers a shared-output
    confusion collision (`α(C_5) < 3`), whereas `r63_shannonPentagon5` transmits `5 > 2² = 4`
    messages over 2 channel uses with **zero** decoding error (`Θ(C_5) ≥ √5`). -/
theorem r63_pentagon_c5_lovasz_two_symbol_supermultiplicative_five_code :
    (∀ c0 c1 c2 : Fin 5, ∃ y : Fin 5,
      ((r63_pentagonPossible c0 y && r63_pentagonPossible c1 y) ||
       (r63_pentagonPossible c0 y && r63_pentagonPossible c2 y) ||
       (r63_pentagonPossible c1 y && r63_pentagonPossible c2 y)) = true) ∧
    (∀ c1 c2 y1 y2 : Fin 5,
      (r63_pentagonPossible (r63_shannonPentagon5 c1).1 y1 &&
       r63_pentagonPossible (r63_shannonPentagon5 c1).2 y2) = true →
      (r63_pentagonPossible (r63_shannonPentagon5 c2).1 y1 &&
       r63_pentagonPossible (r63_shannonPentagon5 c2).2 y2) = true →
      c1 = c2) ∧
    (∀ c : Fin 5,
      (r63_pentagonPossible (r63_shannonPentagon5 c).1 (r63_shannonPentagon5 c).1 &&
       r63_pentagonPossible (r63_shannonPentagon5 c).2 (r63_shannonPentagon5 c).2) = true) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **R63_03 (Positive-Cone `Order-2` Coincidence Zero-Error Block Decoder Exact Winner — Layer A).**
    On `OneLawHypergraph N`, when receiver indicator latches `(rx1, rx2)` fire for a valid 2-symbol
    reception of `dec_true`, `Order-2` coincidence hyperedges ignite `0 < ol1Step ... dec_true`
    while every non-confusable codeword decoder `dec_other` (whose valid-reception edges each miss
    at least one active symbol) stays at **exact `0`**. -/
theorem r63_positive_cone_coincidence_zero_error_decoder_exact_winner_on_hypergraph
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (dec_true dec_other rx1 rx2 : Fin N) (m_hit : ℕ) (u z : Fin N → ℝ)
    (hu_true : u dec_true = 0) (hu_other : u dec_other = 0)
    (hz_nn : ∀ i, 0 ≤ z i)
    (hexc_true : ∀ e ∈ G.incoming dec_true, e.sign = TermSign.pos)
    (hhit : (⟨TermSign.pos, m_hit, [rx1, rx2]⟩ : OneLawTerm N) ∈ G.incoming dec_true)
    (habove : tau < (g * ((m_hit : ℝ) * (z rx1 * z rx2))) /
                    (gL + g * ((m_hit : ℝ) * (z rx1 * z rx2))))
    (hmiss : ∀ e ∈ G.incoming dec_other, e.sign ≠ TermSign.zero →
      ∃ r_m ∈ e.factors, z r_m = 0) :
    0 < ol1Step g gL tau G u z dec_true ∧
    ol1Step g gL tau G u z dec_other = 0 := by
  refine ⟨?_, ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z dec_other hu_other hmiss⟩
  have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z := fun e =>
    List.prod_nonneg (fun x hx => by rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz_nn j)
  have hSD_eq : G.signedSum z dec_true = G.denomSum z dec_true := by
    unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    congr 1
    refine List.map_congr_left (fun e he => ?_)
    rw [hexc_true e he, TermSign.toReal, one_mul, abs_of_nonneg (hprod_nn e)]
  have hhit_le : (m_hit : ℝ) * (z rx1 * z rx2) ≤ G.denomSum z dec_true := by
    unfold OneLawHypergraph.denomSum
    have hrec : ∀ es : List (OneLawTerm N),
        (⟨TermSign.pos, m_hit, [rx1, rx2]⟩ : OneLawTerm N) ∈ es →
        (m_hit : ℝ) * |(⟨TermSign.pos, m_hit, [rx1, rx2]⟩ : OneLawTerm N).evalProd z| ≤
          (es.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum := by
      intro es hmem
      induction es with
      | nil => cases hmem
      | cons hd tl ihtl =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hmem with rfl | htl
        · have htl_nn : 0 ≤ (tl.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
            List.sum_nonneg (fun x hx => by
              rcases List.mem_map.1 hx with ⟨e', _, rfl⟩
              exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
          linarith
        · have hhd_nn : 0 ≤ (hd.mult : ℝ) * |hd.evalProd z| :=
            mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
          linarith [ihtl htl]
    have h1 := hrec (G.incoming dec_true) hhit
    have hev : (⟨TermSign.pos, m_hit, [rx1, rx2]⟩ : OneLawTerm N).evalProd z = z rx1 * z rx2 := by
      simp [OneLawTerm.evalProd]
    rw [hev, abs_of_nonneg (mul_nonneg (hz_nn rx1) (hz_nn rx2))] at h1
    exact h1
  set x0 : ℝ := (m_hit : ℝ) * (z rx1 * z rx2)
  set D : ℝ := G.denomSum z dec_true
  have hx0_nn : 0 ≤ x0 := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hz_nn rx1) (hz_nn rx2))
  have hD_nn : 0 ≤ D := le_trans hx0_nn hhit_le
  have hden0 : 0 < gL + g * x0 := by nlinarith
  have hdenD : 0 < gL + g * D := by nlinarith
  have hmon : (g * x0) / (gL + g * x0) ≤ (g * D) / (gL + g * D) := by
    rw [div_le_div_iff₀ hden0 hdenD]
    have hsub : (g * D) * (gL + g * x0) - (g * x0) * (gL + g * D) = g * gL * (D - x0) := by ring
    have hnn : 0 ≤ g * gL * (D - x0) :=
      mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hgL)) (sub_nonneg.2 hhit_le)
    linarith
  unfold ol1Step ol1Target
  rw [hu_true, abs_zero, zero_add, add_zero, hSD_eq]
  change 0 < shrinkTau tau ((g * D) / (gL + g * D))
  have htau_lt : tau < (g * D) / (gL + g * D) := lt_of_lt_of_le habove hmon
  unfold shrinkTau
  rw [if_pos htau_lt]
  linarith

/-- **R63_04 (Confusable Codewords Ambiguous-Output Tie Converse on `OneLawHypergraph` — Layer A).**
    Conversely, if two decoder nodes `(dec1, dec2)` share an ambiguous channel output `rx_shared`
    while their non-shared outputs `(rx_a, rx_b)` are `0`, `ol1Target` and `ol1Step` tie identically
    (`0.0` decision margin), proving confusion-graph independence is necessary for zero-error decoding. -/
theorem r63_confusable_codewords_ambiguous_output_tie_converse_on_hypergraph
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (dec1 dec2 rx_a rx_b rx_shared : Fin N) (m : ℕ) (u z : Fin N → ℝ)
    (hu : u dec1 = u dec2)
    (hinc1 : G.incoming dec1 = [⟨TermSign.pos, m, [rx_a]⟩, ⟨TermSign.pos, m, [rx_shared]⟩])
    (hinc2 : G.incoming dec2 = [⟨TermSign.pos, m, [rx_b]⟩, ⟨TermSign.pos, m, [rx_shared]⟩])
    (ha0 : z rx_a = 0) (hb0 : z rx_b = 0) :
    ol1Target g gL G u z dec1 = ol1Target g gL G u z dec2 ∧
    ol1Step g gL tau G u z dec1 = ol1Step g gL tau G u z dec2 := by
  have htarget : ol1Target g gL G u z dec1 = ol1Target g gL G u z dec2 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc1, hinc2, hu]
    simp [OneLawTerm.evalProd, ha0, hb0]
  exact ⟨htarget, by unfold ol1Step; rw [htarget]⟩

/-- **R63_05 (Soft-Likelihood Mutual-Shunt MAP Winner Order Preservation — Layer A).**
    Under soft analog channel likelihoods `0 ≤ u dec_lo < u dec_hi`, mutual pure-shunt competition
    with self-excitatory evidence retention strictly preserves Maximum-A-Posteriori winner order
    (`ol1Target dec_lo < ol1Target dec_hi`, `ol1Step dec_lo < ol1Step dec_hi` whenever active). -/
theorem r63_soft_likelihood_mutual_shunt_map_winner_order_on_hypergraph
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (dec_hi dec_lo : Fin N) (m_s d_c : ℕ) (u z : Fin N → ℝ)
    (hinc_hi : G.incoming dec_hi = [⟨TermSign.pos, m_s, [dec_hi, dec_hi]⟩, ⟨TermSign.zero, d_c, [dec_lo]⟩])
    (hinc_lo : G.incoming dec_lo = [⟨TermSign.pos, m_s, [dec_lo, dec_lo]⟩, ⟨TermSign.zero, d_c, [dec_hi]⟩])
    (hu_ord : 0 ≤ u dec_lo ∧ u dec_lo < u dec_hi)
    (hz_ord : 0 ≤ z dec_lo ∧ z dec_lo ≤ z dec_hi) :
    ol1Target g gL G u z dec_lo < ol1Target g gL G u z dec_hi ∧
    ol1Step g gL tau G u z dec_lo ≤ ol1Step g gL tau G u z dec_hi ∧
    (0 < ol1Step g gL tau G u z dec_hi →
      ol1Step g gL tau G u z dec_lo < ol1Step g gL tau G u z dec_hi) := by
  have hu_hi_nn : 0 ≤ u dec_hi := le_trans hu_ord.1 (le_of_lt hu_ord.2)
  have hz_hi_nn : 0 ≤ z dec_hi := le_trans hz_ord.1 hz_ord.2
  have hz_lo_sq : 0 ≤ z dec_lo * z dec_lo := mul_nonneg hz_ord.1 hz_ord.1
  have hz_hi_sq : 0 ≤ z dec_hi * z dec_hi := mul_nonneg hz_hi_nn hz_hi_nn
  have hz_sq_le : z dec_lo * z dec_lo ≤ z dec_hi * z dec_hi :=
    mul_le_mul hz_ord.2 hz_ord.2 hz_ord.1 hz_hi_nn
  set x_lo : ℝ := u dec_lo + g * ((m_s : ℝ) * (z dec_lo * z dec_lo))
  set x_hi : ℝ := u dec_hi + g * ((m_s : ℝ) * (z dec_hi * z dec_hi))
  set c_lo : ℝ := gL + g * ((d_c : ℝ) * z dec_hi)
  set c_hi : ℝ := gL + g * ((d_c : ℝ) * z dec_lo)
  have hx_lo_nn : 0 ≤ x_lo := by
    have : 0 ≤ g * ((m_s : ℝ) * (z dec_lo * z dec_lo)) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg _) hz_lo_sq)
    linarith [hu_ord.1]
  have hx_lt : x_lo < x_hi := by
    have : g * ((m_s : ℝ) * (z dec_lo * z dec_lo)) ≤ g * ((m_s : ℝ) * (z dec_hi * z dec_hi)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_sq_le (Nat.cast_nonneg _)) (le_of_lt hg)
    linarith [hu_ord.2]
  have hc_hi_pos : 0 < c_hi := by
    have : 0 ≤ g * ((d_c : ℝ) * z dec_lo) :=
      mul_nonneg (le_of_lt hg) (mul_nonneg (Nat.cast_nonneg _) hz_ord.1)
    linarith
  have hc_le : c_hi ≤ c_lo := by
    have : g * ((d_c : ℝ) * z dec_lo) ≤ g * ((d_c : ℝ) * z dec_hi) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_ord.2 (Nat.cast_nonneg _)) (le_of_lt hg)
    linarith
  have ht_hi : ol1Target g gL G u z dec_hi = x_hi / (c_hi + x_hi) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc_hi]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TermSign.toReal,
      OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one, add_zero]
    rw [abs_of_nonneg hu_hi_nn, abs_of_nonneg hz_hi_sq, abs_of_nonneg hz_ord.1]
    dsimp only [x_hi, c_hi]
    ring
  have ht_lo : ol1Target g gL G u z dec_lo = x_lo / (c_lo + x_lo) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc_lo]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TermSign.toReal,
      OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one, add_zero]
    rw [abs_of_nonneg hu_ord.1, abs_of_nonneg hz_lo_sq, abs_of_nonneg hz_hi_nn]
    dsimp only [x_lo, c_lo]
    ring
  unfold ol1Step
  rw [ht_lo, ht_hi]
  exact div_add_strict_order_and_shrinkTau htau hx_lo_nn hx_lt hc_hi_pos hc_le

/-- **R63_06 (`Order-3` Three-Symbol Block Likelihood Post-Saturation Contrast Amplification — Layer C).**
    For per-symbol channel likelihoods `0 < p_lo ≤ 1` and `p_lo < p_hi`, `Order-3` 3-symbol block
    coincidence `y3(p) = m p^3 / (a + m p^3)` strictly amplifies the post-saturation divisive
    contrast ratio over 1-symbol readout `y1(p) = m p / (a + m p)` (`y1(p_hi)/y1(p_lo) < y3(p_hi)/y3(p_lo)`). -/
theorem r63_order3_three_symbol_block_likelihood_exponential_contrast_gain
    (a m p_lo p_hi : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hplo0 : 0 < p_lo) (hplo1 : p_lo ≤ 1) (hphi : p_lo < p_hi) :
    let y1 := fun p : ℝ => (m * p) / (a + m * p)
    let y3 := fun p : ℝ => (m * p ^ 3) / (a + m * p ^ 3)
    1 < p_hi / p_lo ∧
    p_hi / p_lo < (p_hi ^ 2) / (p_lo ^ 2) ∧
    (p_hi ^ 2) / (p_lo ^ 2) < (p_hi ^ 3) / (p_lo ^ 3) ∧
    y1 p_hi / y1 p_lo < y3 p_hi / y3 p_lo := by
  dsimp only
  have hphi0 : 0 < p_hi := lt_trans hplo0 hphi
  have h1 : 1 < p_hi / p_lo := (one_lt_div hplo0).2 hphi
  have h2 : p_hi / p_lo < (p_hi ^ 2) / (p_lo ^ 2) := by
    rw [div_lt_div_iff₀ hplo0 (pow_pos hplo0 2)]
    have hsub : p_hi ^ 2 * p_lo - p_hi * p_lo ^ 2 = p_hi * p_lo * (p_hi - p_lo) := by ring
    have hpos2 : 0 < p_hi * p_lo * (p_hi - p_lo) :=
      mul_pos (mul_pos hphi0 hplo0) (sub_pos.2 hphi)
    linarith
  have h3 : (p_hi ^ 2) / (p_lo ^ 2) < (p_hi ^ 3) / (p_lo ^ 3) := by
    rw [div_lt_div_iff₀ (pow_pos hplo0 2) (pow_pos hplo0 3)]
    have hsub : p_hi ^ 3 * p_lo ^ 2 - p_hi ^ 2 * p_lo ^ 3 =
        p_hi ^ 2 * p_lo ^ 2 * (p_hi - p_lo) := by ring
    have hpos3 : 0 < p_hi ^ 2 * p_lo ^ 2 * (p_hi - p_lo) :=
      mul_pos (mul_pos (pow_pos hphi0 2) (pow_pos hplo0 2)) (sub_pos.2 hphi)
    linarith
  refine ⟨h1, h2, h3, ?_⟩
  have hd1_hi : 0 < a + m * p_hi := by positivity
  have hd1_lo : 0 < a + m * p_lo := by positivity
  have hd3_hi : 0 < a + m * p_hi ^ 3 := by positivity
  have hd3_lo : 0 < a + m * p_lo ^ 3 := by positivity
  have hy1_lo_pos : 0 < (m * p_lo) / (a + m * p_lo) := by positivity
  have hy3_lo_pos : 0 < (m * p_lo ^ 3) / (a + m * p_lo ^ 3) := by positivity
  rw [div_lt_div_iff₀ hy1_lo_pos hy3_lo_pos]
  rw [div_mul_div_comm, div_mul_div_comm]
  rw [div_lt_div_iff₀ (mul_pos hd1_hi hd3_lo) (mul_pos hd3_hi hd1_lo)]
  have hdiff :
      ((m * p_hi ^ 3) * (m * p_lo)) * ((a + m * p_hi) * (a + m * p_lo ^ 3)) -
      ((m * p_hi) * (m * p_lo ^ 3)) * ((a + m * p_hi ^ 3) * (a + m * p_lo)) =
      m ^ 2 * p_hi * p_lo * (p_hi - p_lo) *
        (a ^ 2 * (p_hi + p_lo) + a * m * (p_hi ^ 2 * (1 - p_lo ^ 2) + p_hi * p_lo + p_lo ^ 2)) := by
    ring
  have h1m_plosq : 0 ≤ 1 - p_lo ^ 2 := by nlinarith
  have hinner_pos : 0 < p_hi ^ 2 * (1 - p_lo ^ 2) + p_hi * p_lo + p_lo ^ 2 := by
    have : 0 ≤ p_hi ^ 2 * (1 - p_lo ^ 2) := mul_nonneg (sq_nonneg p_hi) h1m_plosq
    have : 0 < p_hi * p_lo + p_lo ^ 2 := by positivity
    linarith
  have hbracket_pos :
      0 < a ^ 2 * (p_hi + p_lo) + a * m * (p_hi ^ 2 * (1 - p_lo ^ 2) + p_hi * p_lo + p_lo ^ 2) := by
    have : 0 < a ^ 2 * (p_hi + p_lo) := by positivity
    have : 0 < a * m * (p_hi ^ 2 * (1 - p_lo ^ 2) + p_hi * p_lo + p_lo ^ 2) :=
      mul_pos (mul_pos ha hm) hinner_pos
    linarith
  have hfront_pos : 0 < m ^ 2 * p_hi * p_lo * (p_hi - p_lo) := by
    have : 0 < m ^ 2 * p_hi * p_lo := by positivity
    have : 0 < p_hi - p_lo := sub_pos.2 hphi
    positivity
  have hpos : 0 < ((m * p_hi ^ 3) * (m * p_lo)) * ((a + m * p_hi) * (a + m * p_lo ^ 3)) -
      ((m * p_hi) * (m * p_lo ^ 3)) * ((a + m * p_hi ^ 3) * (a + m * p_lo)) := by
    rw [hdiff]
    exact mul_pos hfront_pos hbracket_pos
  linarith

end Theia.Steering.Part15
