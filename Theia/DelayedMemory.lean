import Mathlib
import Arche.Core

/-! A single cue followed by identical blank inputs. Only coordinate zero is visible.
Time zero of the memory task is the instant immediately after the write.

Pure positive-cone hypergraph delayed-memory, monotone stage-chain arrival, and two-cycle
dark-trapping laws (`Mathlib` + `TopologicalOrganismRev3Laws` only). -/
namespace Theia.DelayedMemory
open Arche.Core
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n]

def ringGraph (n : ℕ) [NeZero n] : OneLawHypergraph n :=
  ⟨fun i => [⟨TermSign.pos, 8, [i - 1]⟩]⟩

def Phase (p : Fin n) (z : Fin n → ℝ) : Prop :=
  ∀ i, if i = p then 1/2 ≤ z i else z i = 0

noncomputable def writeCue (p : Fin n) :=
  ol1Step (11/32) (1/2) (1/1048576) (ringGraph n)
    (fun i => if i = p then 1 else 0) (fun _ => 0)

noncomputable def run (z : Fin n → ℝ) :=
  ol1Iter (11/32) (1/2) (1/1048576) (ringGraph n) (fun _ _ => 0) z

theorem cue_reachable (p : Fin n) : Phase p (writeCue p) := by
  intro i
  by_cases h : i = p <;>
    norm_num [writeCue, ol1Step, ol1Target, ringGraph, OneLawHypergraph.signedSum,
      OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, shrinkTau, h]

theorem phase_step {p : Fin n} {z : Fin n → ℝ} (hz : Phase p z) :
    Phase (p + 1) (run z 1) := by
  intro i
  have h := hz (i - 1)
  simp only [sub_eq_iff_eq_add] at h
  by_cases e : i = p + 1
  · rw [if_pos e] at h ⊢
    have hb : (1:ℝ)/2 + 1/1048576 ≤
        (11/32 * (8 * z (i-1))) / (1/2 + 11/32 * (8 * z (i-1))) := by
      apply (le_div_iff₀ (by linarith : (0:ℝ) < 1/2 + 11/32 * (8 * z (i-1)))).2
      linarith
    simp only [run, ol1Iter, ol1Step, ol1Target, ringGraph, OneLawHypergraph.signedSum,
      OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
      mul_one, one_mul, add_zero, zero_add, abs_zero, abs_of_nonneg (by linarith : 0 ≤ z (i-1))]
    push_cast
    unfold shrinkTau
    split_ifs <;> linarith
  · rw [if_neg e] at h ⊢
    norm_num [run, ol1Iter, ol1Step, ol1Target, ringGraph, OneLawHypergraph.signedSum,
      OneLawHypergraph.denomSum, OneLawTerm.evalProd, TermSign.toReal, shrinkTau, h]

theorem phase_all {p : Fin n} {z : Fin n → ℝ} (hz : Phase p z) (t : ℕ) :
    Phase (p + (t : Fin n)) (run z t) := by
  induction t with
  | zero => simpa [run, ol1Iter] using hz
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact phase_step ih

theorem trace_iff {p : Fin n} {z : Fin n → ℝ} (hz : Phase p z) (t : ℕ) :
    1/2 ≤ run z t 0 ↔ p + (t : Fin n) = 0 := by
  have h := phase_all hz t 0
  split_ifs at h with e
  · exact iff_of_true h e.symm
  · rw [h]
    exact iff_of_false (by norm_num) (Ne.symm e)

theorem separating_delay {p q : Fin n} (hne : p ≠ q) :
    ∃ t : ℕ, t < n ∧ p + (t : Fin n) = 0 ∧ q + (t : Fin n) ≠ 0 := by
  refine ⟨(-p).val, (-p).isLt, ?_⟩
  have hc : ((-p).val : Fin n) = -p := by
    ext
    exact Nat.mod_eq_of_lt (-p).isLt
  rw [hc, add_neg_cancel, ← sub_eq_add_neg]
  exact ⟨rfl, sub_ne_zero.mpr hne.symm⟩

theorem memory_lower_bound {M : Type} [Fintype M] (enc : Fin n → M)
    (out : M → ℕ → Prop) (h : ∀ i (t : ℕ), out (enc i) t ↔ i + (t : Fin n) = 0) :
    n ≤ Fintype.card M := by
  have inj : Function.Injective enc := by
    intro p q he
    by_contra hn
    obtain ⟨t, _, hp, hq⟩ := separating_delay hn
    exact hq ((h q t).mp (he ▸ (h p t).mpr hp))
  simpa using Fintype.card_le_of_injective enc inj

theorem physical_minimum {M : Type} [Fintype M] (enc : Fin n → M)
    (out : M → ℕ → Prop)
    (h : ∀ p t, out (enc p) t ↔ 1/2 ≤ run (writeCue p) t 0) :
    Fintype.card (Fin n) ≤ Fintype.card M := by
  rw [Fintype.card_fin]
  exact memory_lower_bound enc out fun p t => (h p t).trans (trace_iff (cue_reachable p) t)

/-- Exact behavioral equivalence on the union of the invariant phase regions. -/
theorem same_future_iff {p q : Fin n} {z w : Fin n → ℝ} (hz : Phase p z) (hw : Phase q w) :
    (∀ t : ℕ, 1/2 ≤ run z t 0 ↔ 1/2 ≤ run w t 0) ↔ p = q := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨t, _, hp, hq⟩ := separating_delay hn
    exact hq ((trace_iff hw t).mp ((h t).mp ((trace_iff hz t).mpr hp)))
  · rintro rfl t
    exact (trace_iff hz t).trans (trace_iff hw t).symm

/-- Monotone stage-chain persistent arrival composed over a finite chain (`L` stages).
The winning action is needed only at its scheduled tick; rooms latch, so the result is
persistent arrival, not exclusivity. Proved directly from `ol1Step`/`ol1Iter`/`shrinkTau`. -/
theorem persistent_arrival {N L : ℕ} (G : OneLawHypergraph N)
    (room act : ℕ → Fin N) (z₀ : Fin N → ℝ)
    (rows : ∀ k < L, G.incoming (room (k+1)) =
      [⟨TermSign.pos, 8, [room (k+1), room (k+1)]⟩,
       ⟨TermSign.pos, 8, [room k, act k]⟩])
    (start : 1/2 ≤ z₀ (room 0))
    (z : ℕ → Fin N → ℝ)
    (traj : z = ol1Iter (11/32) (1/2) (1/1048576) G (fun _ _ => 0) z₀)
    (nn : ∀ t i, 0 ≤ z t i)
    (win : ∀ k < L, 1/2 ≤ z k (act k)) :
    ∀ k < L, ∀ t ≥ k+1, 1/2 ≤ z t (room (k+1)) := by
  have step (t : ℕ) : z (t+1) = ol1Step (11/32) (1/2) (1/1048576) G (fun _ => 0) (z t) := by
    rw [traj]; rfl
  have local_ge (k : ℕ) (hk : k < L) (w : Fin N → ℝ)
      (hnn : ∀ i, 0 ≤ w i)
      (hsum : (1 : ℝ) / 4 ≤ w (room (k+1)) * w (room (k+1)) + w (room k) * w (act k)) :
      (1 : ℝ) / 2 ≤ ol1Step (11/32) (1/2) (1/1048576) G (fun _ => 0) w (room (k+1)) := by
    set A : ℝ := w (room (k+1)) * w (room (k+1))
    set B : ℝ := w (room k) * w (act k)
    have hA : 0 ≤ A := mul_nonneg (hnn _) (hnn _)
    have hB : 0 ≤ B := mul_nonneg (hnn _) (hnn _)
    have hAB : (1 : ℝ) / 4 ≤ A + B := hsum
    have hden_pos : (0 : ℝ) < 1 / 2 + 11 / 32 * (8 * A + 8 * B) := by linarith
    have htarget : (1 : ℝ) / 2 + 1 / 1048576 ≤
        (11 / 32 * (8 * A + 8 * B)) / (1 / 2 + 11 / 32 * (8 * A + 8 * B)) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have heq : ol1Target (11/32) (1/2) G (fun _ => 0) w (room (k+1)) =
        (11 / 32 * (8 * A + 8 * B)) / (1 / 2 + 11 / 32 * (8 * A + 8 * B)) := by
      simp only [ol1Target, OneLawHypergraph.signedSum, OneLawHypergraph.denomSum,
        rows k hk, OneLawTerm.evalProd, TermSign.toReal,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
        mul_one, one_mul, add_zero, zero_add, abs_zero]
      push_cast
      rw [abs_of_nonneg hA, abs_of_nonneg hB]
    unfold ol1Step
    rw [heq]
    unfold shrinkTau
    split_ifs <;> linarith
  have advance (k : ℕ) (hk : k < L) (cur : 1/2 ≤ z k (room k)) :
      ∀ t ≥ k+1, 1/2 ≤ z t (room (k+1)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [step]
      apply local_ge k hk (z k) (nn k)
      have hA : 0 ≤ z k (room (k+1)) * z k (room (k+1)) := mul_nonneg (nn k _) (nn k _)
      have hB : (1 : ℝ) / 4 ≤ z k (room k) * z k (act k) := by nlinarith [win k hk]
      linarith
    | succ t _ held =>
      rw [step]
      apply local_ge k hk (z t) (nn t)
      have hA : (1 : ℝ) / 4 ≤ z t (room (k+1)) * z t (room (k+1)) := by nlinarith
      have hB : 0 ≤ z t (room k) * z t (act k) := mul_nonneg (nn t _) (nn t _)
      linarith
  intro k
  induction k with
  | zero => exact fun hk => advance 0 hk (by rw [traj]; exact start)
  | succ k ih => exact fun hk => advance _ hk (ih (by omega) _ le_rfl)

/-- Two checked transitions at constant drive suffice to trap a gated downstream cone at
exact `0` for all time. Proved directly from `ol1Step_exactDarkRest_of_gatedTerms`. -/
theorem rebound_dark {N : ℕ} (G : OneLawHypergraph N) (cone : Fin N → Prop)
    (esc : Fin N) (g gL tau : ℝ) (u x y : Fin N → ℝ) (htau : 0 ≤ tau)
    (gated : ∀ v, cone v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      (∃ b ∈ e.factors, cone b) ∨ esc ∈ e.factors)
    (dark : ∀ v, cone v → u v = 0) (init : ∀ v, cone v → x v = 0)
    (xy : ol1Step g gL tau G u x = y) (yx : ol1Step g gL tau G u y = x)
    (ex : x esc = 0) (ey : y esc = 0) :
    ∀ t v, cone v → ol1Iter g gL tau G (fun _ => u) x t v = 0 := by
  have hesc : ∀ t, ol1Iter g gL tau G (fun _ => u) x t esc = 0 := by
    intro t
    have cycle : ol1Iter g gL tau G (fun _ => u) x t = x ∨
        ol1Iter g gL tau G (fun _ => u) x t = y := by
      induction t with
      | zero => exact Or.inl rfl
      | succ t ih =>
        rw [ol1Iter]
        rcases ih with h | h
        · exact Or.inr (by rw [h, xy])
        · exact Or.inl (by rw [h, yx])
    rcases cycle with h | h
    · rw [h, ex]
    · rw [h, ey]
  intro t
  induction t with
  | zero => exact init
  | succ t ih =>
    intro v hv
    rw [ol1Iter]
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u _ v (dark v hv) ?_
    intro e he hs
    rcases gated v hv e he hs with ⟨b, hb, hcb⟩ | hmem
    · exact ⟨b, hb, ih b hcb⟩
    · exact ⟨esc, hmem, hesc t⟩

end Theia.DelayedMemory
