import Theia.Steering.Part19
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# One-Law Steering Foundations — Part 22 (Rungs 84–87: Multi-Timescale Symbiosis, Anti-Monoculture, Divisive Resource Clearing & Constitutional Revisability)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders, standard axioms
`[Classical.choice, Quot.sound, propext]` only) for Volume VIII (`Paper H` Octology) Block 3,
closing `ONE_LAW_GUIDE.md` Open Problem `#5` (*Long-Horizon N-Agent Co-Evolution and Collective
Agency*).
-/

set_option autoImplicit false

namespace Theia.Steering.Part22
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part06

private lemma r84_evalProd_nonneg {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    (hz : ∀ i : Fin N, 0 ≤ z i) : 0 ≤ e.evalProd z := by
  unfold OneLawTerm.evalProd
  induction e.factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hz j) ih

private lemma r84_asyncIter_cone {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1) :
    ∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
      ol1AsyncIter g gL tau G S r u z0 t i < 1 := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    intro i
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hSi : S t i
    · simp only [hSi, ↓reduceIte]
      have hst := r12_compiled_positive_cone_nonneg_invariance
        G g gL tau (u t) (ol1AsyncIter g gL tau G S r u z0 t)
        hg hgL htau (hu_nn t) (fun j => (ih j).1) hposG i
      have hr0 := (hr t i).1
      have hr1 := (hr t i).2
      have hz_i := ih i
      constructor
      · nlinarith [hst.1, hz_i.1]
      · rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
        · rw [← hr_eq]; linarith [hz_i.2]
        · have h1 : (1 - r t i) * ol1AsyncIter g gL tau G S r u z0 t i ≤ (1 - r t i) * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hz_i.2) (by linarith)
          have h2 : r t i * ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) i < r t i * 1 :=
            mul_lt_mul_of_pos_left hst.2 hr_pos
          linarith
    · simp only [hSi, Bool.false_eq_true, ↓reduceIte]
      exact ih i

private lemma r84_div_mono_add_num {x y a d : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 < a) (hd : 0 ≤ d) :
    x / (a + x + d) ≤ y / (a + y + d) := by
  have hd1 : 0 < a + x + d := by linarith
  have hd2 : 0 < a + y + d := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

private lemma r84_div_add_u_ge {u x a d : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (ha : 0 < a) (hd : 0 ≤ d) :
    x / (a + x + d) ≤ (u + x) / (a + u + (x + d)) := by
  have hd1 : 0 < a + x + d := by linarith
  have hd2 : 0 < a + u + (x + d) := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

private lemma r84_evalProd_zero_of_mem {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    (k : Fin N) (hk : k ∈ e.factors) (hzk : z k = 0) : e.evalProd z = 0 := by
  unfold OneLawTerm.evalProd
  apply List.prod_eq_zero
  exact List.mem_map.2 ⟨k, hk, hzk⟩

/-- **R84_01 (Order-1 delegation atrophy geometric collapse across all time — Layer A).**
When a slow partner node `h` is reduced to pure delegation (`e.sign = TermSign.zero` on every
incoming edge and `u t h = 0`) while firing at slow clock rate `r_slow ∈ (0, 1]`, its state
decays by exact geometric atrophy `(1 - r_slow) ^ t * z0 h` across all `t : ℕ`, strictly
dropping below initial skill `z0 h > 0` from tick `1` onward regardless of how fast the AI
partner operates on the rest of the hypergraph. -/
theorem r84_order1_delegation_atrophy_collapse_all_time
    {N : ℕ} (g gL tau r_slow : ℝ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (h : Fin N)
    (htau : 0 ≤ tau) (hr0 : 0 < r_slow) (hr1 : r_slow ≤ 1) (hz0 : 0 < z0 h)
    (hshunt : ∀ e ∈ G.incoming h, e.sign = TermSign.zero)
    (hu : ∀ t : ℕ, u t h = 0)
    (hS : ∀ t : ℕ, S t h = true)
    (hr : ∀ t : ℕ, r t h = r_slow) :
    (∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t h = (1 - r_slow) ^ t * z0 h) ∧
    (∀ t : ℕ, 1 ≤ t → ol1AsyncIter g gL tau G S r u z0 t h < z0 h) := by
  have hexact : ∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t h = (1 - r_slow) ^ t * z0 h := by
    intro t
    induction t with
    | zero => simp [ol1AsyncIter]
    | succ t ih =>
      simp only [ol1AsyncIter, ol1AsyncStep, hS t, ↓reduceIte, hr t]
      have hss : G.signedSum (ol1AsyncIter g gL tau G S r u z0 t) h = 0 := by
        unfold OneLawHypergraph.signedSum
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
        simp [hshunt e he, TermSign.toReal]
      have hstep : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h = 0 := by
        unfold ol1Step ol1Target
        rw [hu t, hss]
        simp [shrinkTau_zero htau]
      rw [hstep, ih]
      ring
  refine ⟨hexact, ?_⟩
  intro t ht
  rw [hexact t]
  have hbase_nn : 0 ≤ 1 - r_slow := by linarith
  have hbase_lt : 1 - r_slow < 1 := by linarith
  have hpow_lt : (1 - r_slow) ^ t < 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
    have hle : (1 - r_slow) ^ k ≤ 1 := pow_le_one₀ hbase_nn (by linarith)
    calc
      (1 - r_slow) ^ (k + 1) = (1 - r_slow) ^ k * (1 - r_slow) := by rw [pow_succ]
      _ ≤ 1 * (1 - r_slow) := mul_le_mul_of_nonneg_right hle hbase_nn
      _ < 1 := by linarith
  nlinarith

/-- **R84_02 (Order-2 complementary co-actuation exact zero solo dominance and strict `Mobius_2 > 0` — Layer A).**
Wiring a shared task output `y` with a single positive `Order-2` complementary co-actuation edge
`(+1, m, [h, a])` guarantees exact `0` output whenever either partner acts solo (`z10` or `z01`)
or both are idle (`z00`), and yields strictly positive 2nd-order Möbius interaction
`Mobius_2 = y(1,1) - y(1,0) - y(0,1) + y(0,0) = (g * m * x_h * x_a) / (gL + g * m * x_h * x_a) - tau > 0`. -/
theorem r84_order2_complementary_coactuation_strict_mobius2_synergy
    {N : ℕ} (g gL tau x_h x_a : ℝ) (m : ℕ) (G : OneLawHypergraph N)
    (u z11 z10 z01 z00 : Fin N → ℝ) (h a y : Fin N)
    (htau : 0 ≤ tau) (hxh : 0 < x_h) (hxa : 0 < x_a)
    (hin : G.incoming y = [{ sign := TermSign.pos, mult := m, factors := [h, a] }])
    (hu : u y = 0)
    (hz11 : z11 h = x_h ∧ z11 a = x_a)
    (hz10 : z10 a = 0) (hz01 : z01 h = 0) (hz00 : z00 h = 0)
    (habv : tau < (g * (m : ℝ) * x_h * x_a) / (gL + g * (m : ℝ) * x_h * x_a)) :
    ol1Step g gL tau G u z10 y = 0 ∧
    ol1Step g gL tau G u z01 y = 0 ∧
    ol1Step g gL tau G u z00 y = 0 ∧
    ol1Step g gL tau G u z11 y - ol1Step g gL tau G u z10 y -
      ol1Step g gL tau G u z01 y + ol1Step g gL tau G u z00 y =
      (g * (m : ℝ) * x_h * x_a) / (gL + g * (m : ℝ) * x_h * x_a) - tau ∧
    0 < ol1Step g gL tau G u z11 y - ol1Step g gL tau G u z10 y -
      ol1Step g gL tau G u z01 y + ol1Step g gL tau G u z00 y := by
  have h10 : ol1Step g gL tau G u z10 y = 0 := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hin, hu]
    simp [OneLawTerm.evalProd, hz10, shrinkTau_zero htau]
  have h01 : ol1Step g gL tau G u z01 y = 0 := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hin, hu]
    simp [OneLawTerm.evalProd, hz01, shrinkTau_zero htau]
  have h00 : ol1Step g gL tau G u z00 y = 0 := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hin, hu]
    simp [OneLawTerm.evalProd, hz00, shrinkTau_zero htau]
  have h11 : ol1Step g gL tau G u z11 y =
      (g * (m : ℝ) * x_h * x_a) / (gL + g * (m : ℝ) * x_h * x_a) - tau := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hin, hu]
    have hprod : 0 ≤ x_h * x_a := le_of_lt (mul_pos hxh hxa)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      hz11.1, hz11.2, abs_of_nonneg hprod, abs_zero, zero_add]
    have hring : (g * ((m : ℝ) * (x_h * x_a))) / (gL + g * ((m : ℝ) * (x_h * x_a))) =
        (g * (m : ℝ) * x_h * x_a) / (gL + g * (m : ℝ) * x_h * x_a) := by ring
    rw [hring]
    unfold shrinkTau
    rw [if_pos habv]
  refine ⟨h10, h01, h00, ?_, ?_⟩
  · rw [h11, h10, h01, h00]; ring
  · rw [h11, h10, h01, h00]; linarith

/-- **R84_03 (`100×` multi-timescale positive-cone invariance and slow-partner Lipschitz shock bound — Layer A).**
Across arbitrary asynchronous schedules `S` with `100×` clock skew (`r t h_slow = r_fast / 100`,
`0 < r_fast ≤ 1`), any positive-cone symbiotic hypergraph preserves `[0, 1)^N` for all `t : ℕ`
and strictly bounds every single-tick perturbation on the slow partner by `< r_fast / 100`. -/
theorem r84_multitimescale_100x_async_coactuation_enclosure_and_shock_bound
    {N : ℕ} (g gL tau r_fast : ℝ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (h_slow : Fin N)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hrf0 : 0 < r_fast)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (h100 : ∀ t : ℕ, r t h_slow = r_fast / 100)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1) :
    (∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
      ol1AsyncIter g gL tau G S r u z0 t i < 1) ∧
    (∀ t : ℕ,
      |ol1AsyncIter g gL tau G S r u z0 (t + 1) h_slow -
        ol1AsyncIter g gL tau G S r u z0 t h_slow| < r_fast / 100) := by
  have hcone := r84_asyncIter_cone G g gL tau S r u z0 hg hgL htau hposG hr hu_nn hz0
  refine ⟨hcone, ?_⟩
  intro t
  simp only [ol1AsyncIter, ol1AsyncStep]
  by_cases hSt : S t h_slow
  · simp only [hSt, ↓reduceIte, h100 t]
    have hst := r12_compiled_positive_cone_nonneg_invariance
      G g gL tau (u t) (ol1AsyncIter g gL tau G S r u z0 t)
      hg hgL htau (hu_nn t) (fun j => (hcone t j).1) hposG h_slow
    have hzt := hcone t h_slow
    have hdiff_eq : (1 - r_fast / 100) * ol1AsyncIter g gL tau G S r u z0 t h_slow +
        r_fast / 100 * ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h_slow -
        ol1AsyncIter g gL tau G S r u z0 t h_slow =
        (r_fast / 100) * (ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h_slow -
          ol1AsyncIter g gL tau G S r u z0 t h_slow) := by ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r_fast / 100)]
    have hgap : |ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h_slow -
        ol1AsyncIter g gL tau G S r u z0 t h_slow| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hst.1, hst.2, hzt.1, hzt.2]
    nlinarith
  · simp only [hSt, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
    linarith

/-- **R84_04 (Order-2 co-actuation preserves slow-partner `k=2` skill latch across all time, even on AI withdrawal — Layer A).**
When the slow partner `h` keeps its `k=2` self-sustaining skill latch `(+1, m_s, [h, h])` alongside
an `Order-2` complementary co-actuation reinforcement edge `(+1, m_c, [h, a])` (zero delegation
shunt), `z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t h` holds across ALL `t : ℕ` and ALL `100×`
asynchronous schedules — including immediate AI withdrawal (`z a = 0`). -/
theorem r84_order2_coactuation_preserves_slow_partner_skill_latch_all_time
    {N : ℕ} (g gL tau z_lock : ℝ) (m_s m_c : ℕ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (h a : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hz_lock : 0 < z_lock)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hin : G.incoming h =
      [{ sign := TermSign.pos, mult := m_s, factors := [h, h] },
       { sign := TermSign.pos, mult := m_c, factors := [h, a] }])
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1)
    (hinit : z_lock ≤ z0 h)
    (hlatch : z_lock ≤ (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) - tau) :
    ∀ t : ℕ, z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t h := by
  have hcone := r84_asyncIter_cone G g gL tau S r u z0 (le_of_lt hg) hgL htau hposG hr hu_nn hz0
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hSt : S t h
    · simp only [hSt, ↓reduceIte]
      set zt := ol1AsyncIter g gL tau G S r u z0 t
      have hzh_nn : 0 ≤ zt h := (hcone t h).1
      have hza_nn : 0 ≤ zt a := (hcone t a).1
      have hms_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
      have hmc_nn : (0 : ℝ) ≤ (m_c : ℝ) := Nat.cast_nonneg m_c
      have hco_nn : 0 ≤ g * ((m_c : ℝ) * (zt h * zt a)) :=
        mul_nonneg (le_of_lt hg) (mul_nonneg hmc_nn (mul_nonneg hzh_nn hza_nn))
      have hsq_ge : z_lock ^ 2 ≤ zt h * zt h := by nlinarith
      have hx_le : g * (m_s : ℝ) * z_lock ^ 2 ≤
          g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a)) := by
        nlinarith [mul_nonneg (le_of_lt hg) hms_nn]
      have htarg_eq : ol1Target g gL G (u t) zt h =
          (u t h + g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a))) /
          (gL + u t h + g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a))) := by
        unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hin]
        have hp1 : 0 ≤ zt h * zt h := mul_nonneg hzh_nn hzh_nn
        have hp2 : 0 ≤ zt h * zt a := mul_nonneg hzh_nn hza_nn
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
          abs_of_nonneg hp1, abs_of_nonneg hp2, abs_of_nonneg (hu_nn t h)]
      have htarg_ge : (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) ≤
          ol1Target g gL G (u t) zt h := by
        rw [htarg_eq]
        have h1 : (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2 + 0) ≤
            (g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a))) /
            (gL + g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a)) + 0) :=
          r84_div_mono_add_num (mul_nonneg (mul_nonneg (le_of_lt hg) hms_nn) (sq_nonneg z_lock))
            hx_le hgL le_rfl
        have h2 : (g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a))) /
            (gL + g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a)) + 0) ≤
            (u t h + g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a))) /
            (gL + u t h + (g * ((m_s : ℝ) * (zt h * zt h) + (m_c : ℝ) * (zt h * zt a)) + 0)) :=
          r84_div_add_u_ge (hu_nn t h)
            (le_trans (mul_nonneg (mul_nonneg (le_of_lt hg) hms_nn) (sq_nonneg z_lock)) hx_le)
            hgL le_rfl
        simpa only [add_zero] using le_trans h1 h2
      have hstep_ge : z_lock ≤ ol1Step g gL tau G (u t) zt h := by
        unfold ol1Step
        have hsub : tau < ol1Target g gL G (u t) zt h := by linarith
        unfold shrinkTau
        rw [if_pos hsub]
        linarith
      have hr0 := (hr t h).1
      have hr1 := (hr t h).2
      nlinarith
    · simp only [hSt, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **R84_05 (Post-withdrawal delegation atrophy deadzone blackout converse — Layer B).**
Once `Order-1` delegation atrophy decays the slow partner's state `z_h ≥ 0` into the sub-threshold
regime `g * m_s * z_h ^ 2 ≤ tau * (gL + g * m_s * z_h ^ 2)`, withdrawing the AI causes exact
`0.0` post-`shrinkTau` solo skill readout (`catastrophic post-withdrawal blackout`). -/
theorem r84_delegation_withdrawal_deadzone_blackout_converse
    (g gL tau m_s z_h : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hms : 0 ≤ m_s)
    (hdead : g * m_s * z_h ^ 2 ≤ tau * (gL + g * m_s * z_h ^ 2)) :
    shrinkTau tau ((g * m_s * z_h ^ 2) / (gL + g * m_s * z_h ^ 2)) = 0 := by
  have hnum_nn : 0 ≤ g * m_s * z_h ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hg) hms) (sq_nonneg z_h)
  have hden_pos : 0 < gL + g * m_s * z_h ^ 2 := by linarith
  have hy_nn : 0 ≤ (g * m_s * z_h ^ 2) / (gL + g * m_s * z_h ^ 2) :=
    div_nonneg hnum_nn (le_of_lt hden_pos)
  have hy_le : (g * m_s * z_h ^ 2) / (gL + g * m_s * z_h ^ 2) ≤ tau :=
    (div_le_iff₀ hden_pos).2 hdead
  unfold shrinkTau
  rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]

/-- **R84_06 (Exact algebraic skill-basin threshold under residual delegation shunt — Layer C).**
For a `k=2` skill latch `F(z) = (m_s * z ^ 2) / (a + d_del + m_s * z ^ 2)` with positive leak ratio
`a > 0`, self-multiplicity `m_s > 0`, and residual delegation shunt `d_del ≥ 0`:
1. The upper basin anchor `z = 1/2` survives (`1/2 ≤ F(1/2)`) if and only if `d_del ≤ m_s / 4 - a`;
2. Whenever delegation shunt exceeds `m_s / 4 - a`, `F(z) < z` for EVERY `z > 0` (universal
   atrophy collapse — no nonzero skill fixed point survives). -/
theorem r84_coactuation_vs_delegation_exact_skill_basin_threshold
    (a m_s d_del : ℝ) (ha : 0 < a) (hms : 0 < m_s) (hd : 0 ≤ d_del) :
    ((1 / 2 : ℝ) ≤ (m_s * (1 / 2 : ℝ) ^ 2) / (a + d_del + m_s * (1 / 2 : ℝ) ^ 2) ↔
      d_del ≤ m_s / 4 - a) ∧
    (m_s / 4 - a < d_del → ∀ z : ℝ, 0 < z →
      (m_s * z ^ 2) / (a + d_del + m_s * z ^ 2) < z) := by
  constructor
  · have hden_pos : 0 < a + d_del + m_s * (1 / 2 : ℝ) ^ 2 := by nlinarith
    rw [le_div_iff₀ hden_pos]
    constructor <;> intro h <;> linarith
  · intro hover z hz
    have hden_pos : 0 < a + d_del + m_s * z ^ 2 := by nlinarith [sq_nonneg z]
    rw [div_lt_iff₀ hden_pos]
    have hsq : 0 ≤ m_s * (z - 1 / 2) ^ 2 := mul_nonneg (le_of_lt hms) (sq_nonneg (z - 1 / 2))
    nlinarith

/-- **R85_01 (Monoculture cloned agents exact orbit collapse across all time — Layer A).**
Any two agents `i, j : Fin N` sharing identical incoming receptive-field wiring (`G.incoming i =
G.incoming j`), identical external drive streams (`u t i = u t j`), identical asynchronous clock
streams (`S t i = S t j`, `r t i = r t j`), and identical initial states (`z0 i = z0 j`) remain
bit-identically collapsed onto a rank-1 trajectory for ALL `t : ℕ`. -/
theorem r85_monoculture_cloned_agents_exact_orbit_collapse_all_time
    {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (i j : Fin N)
    (hw : G.incoming i = G.incoming j)
    (hu : ∀ t : ℕ, u t i = u t j)
    (hS : ∀ t : ℕ, S t i = S t j)
    (hr : ∀ t : ℕ, r t i = r t j)
    (hz0 : z0 i = z0 j) :
    ∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t i = ol1AsyncIter g gL tau G S r u z0 t j := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    simp only [ol1AsyncIter, ol1AsyncStep, hS t, hr t]
    by_cases hSj : S t j
    · simp only [hSj, ↓reduceIte]
      have hstep : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) i =
          ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) j := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hw, hu t]
      rw [ih, hstep]
    · simp only [hSj, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **R85_02 (Monoculture shared blind-spot `100%` correlated collective blackout — Layer A).**
If every agent `i` in a monoculture population `pop : Finset (Fin N)` has every excitatory
incoming term (`e.sign ≠ TermSign.zero`) gated by the shared sensor `s_blind` and `u i = 0`,
then whenever `s_blind` fails (`z s_blind = 0`), every agent outputs exact `0` and the collective
ensemble sum collapses to exact `0` regardless of population size `pop.card`. -/
theorem r85_monoculture_shared_blind_spot_total_collective_failure
    {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ)
    (pop : Finset (Fin N)) (s_blind : Fin N)
    (htau : 0 ≤ tau) (hblind : z s_blind = 0)
    (hmono : ∀ i ∈ pop, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → s_blind ∈ e.factors)
    (hu : ∀ i ∈ pop, u i = 0) :
    (∀ i ∈ pop, ol1Step g gL tau G u z i = 0) ∧
    (∑ i ∈ pop, ol1Step g gL tau G u z i = 0) := by
  have hall : ∀ i ∈ pop, ol1Step g gL tau G u z i = 0 := by
    intro i hi
    have hss : G.signedSum z i = 0 := by
      unfold OneLawHypergraph.signedSum
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      by_cases hs : e.sign = TermSign.zero
      · simp [hs, TermSign.toReal]
      · have hmem : s_blind ∈ e.factors := hmono i hi e he hs
        rw [r84_evalProd_zero_of_mem e z s_blind hmem hblind]
        ring
    unfold ol1Step ol1Target
    rw [hu i hi, hss]
    simp [shrinkTau_zero htau]
  exact ⟨hall, Finset.sum_eq_zero hall⟩

/-- **R85_03 (Niche-differentiated receptive fields break blind-spot blackout and clone symmetry in 1 tick — Layer A).**
Wiring two agents `a, b` with complementary receptive fields `s_1` and `s_2` ensures that under
single-sensor outage `z s_1 = 0, z s_2 = x_2 > 0`, specialist `b` fires strictly positively while
`a` goes dark — breaking clone symmetry (`ol1Step a ≠ ol1Step b`) and guaranteeing strictly
positive collective output `ol1Step a + ol1Step b > 0`. -/
theorem r85_niche_differentiated_receptive_fields_break_blind_spot
    {N : ℕ} (g gL tau x_2 : ℝ) (m_a m_b : ℕ) (G : OneLawHypergraph N)
    (u z : Fin N → ℝ) (a b s_1 s_2 : Fin N)
    (htau : 0 ≤ tau) (hx2 : 0 < x_2)
    (hina : G.incoming a = [{ sign := TermSign.pos, mult := m_a, factors := [s_1] }])
    (hinb : G.incoming b = [{ sign := TermSign.pos, mult := m_b, factors := [s_2] }])
    (hua : u a = 0) (hub : u b = 0)
    (hs1 : z s_1 = 0) (hs2 : z s_2 = x_2)
    (habv : tau < (g * (m_b : ℝ) * x_2) / (gL + g * (m_b : ℝ) * x_2)) :
    ol1Step g gL tau G u z a = 0 ∧
    ol1Step g gL tau G u z b = (g * (m_b : ℝ) * x_2) / (gL + g * (m_b : ℝ) * x_2) - tau ∧
    0 < ol1Step g gL tau G u z a + ol1Step g gL tau G u z b ∧
    ol1Step g gL tau G u z a ≠ ol1Step g gL tau G u z b := by
  have ha : ol1Step g gL tau G u z a = 0 := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hina, hua]
    simp [OneLawTerm.evalProd, hs1, shrinkTau_zero htau]
  have hb : ol1Step g gL tau G u z b =
      (g * (m_b : ℝ) * x_2) / (gL + g * (m_b : ℝ) * x_2) - tau := by
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinb, hub]
    have hx2_nn : 0 ≤ x_2 := le_of_lt hx2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      hs2, abs_of_nonneg hx2_nn, abs_zero, zero_add]
    have hring : (g * ((m_b : ℝ) * x_2)) / (gL + g * ((m_b : ℝ) * x_2)) =
        (g * (m_b : ℝ) * x_2) / (gL + g * (m_b : ℝ) * x_2) := by ring
    rw [hring]
    unfold shrinkTau
    rw [if_pos habv]
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [ha, hb]; linarith
  · rw [ha, hb]; linarith

/-- **R85_04 (Pure-denominator lateral niche competition enforces strict specialization without negative weights — Layer A).**
Two competing niche specialists `a, b` coupled solely by pure-shunt lateral inhibition
`(0, m_c, [peer])` (zero negative weights) strictly separate on niche-`A` stimulus (`z s_a > z s_b ≥ 0`)
when `z a ≥ z b ≥ 0`: specialist `a` strictly dominates specialist `b` (`ol1Step b < ol1Step a`). -/
theorem r85_lateral_pure_shunt_niche_competition_strict_specialization
    {N : ℕ} (g gL tau : ℝ) (m_p m_c : ℕ) (G : OneLawHypergraph N)
    (u z : Fin N → ℝ) (a b s_a s_b : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hmp : 1 ≤ m_p)
    (hina : G.incoming a =
      [{ sign := TermSign.pos, mult := m_p, factors := [s_a] },
       { sign := TermSign.zero, mult := m_c, factors := [b] }])
    (hinb : G.incoming b =
      [{ sign := TermSign.pos, mult := m_p, factors := [s_b] },
       { sign := TermSign.zero, mult := m_c, factors := [a] }])
    (hua : u a = 0) (hub : u b = 0)
    (hsb_nn : 0 ≤ z s_b) (hstim : z s_b < z s_a)
    (hzb_nn : 0 ≤ z b) (hlead : z b ≤ z a)
    (habv : tau < (g * (m_p : ℝ) * z s_a) / (gL + g * ((m_p : ℝ) * z s_a + (m_c : ℝ) * z b))) :
    ol1Step g gL tau G u z b < ol1Step g gL tau G u z a := by
  have hmp_pos : (0 : ℝ) < (m_p : ℝ) := Nat.cast_pos.2 (by omega)
  have hmc_nn : (0 : ℝ) ≤ (m_c : ℝ) := Nat.cast_nonneg m_c
  have hsa_nn : 0 ≤ z s_a := le_of_lt (lt_of_le_of_lt hsb_nn hstim)
  have hza_nn : 0 ≤ z a := le_trans hzb_nn hlead
  have hta : ol1Target g gL G u z a =
      (g * (m_p : ℝ) * z s_a) / (gL + g * ((m_p : ℝ) * z s_a + (m_c : ℝ) * z b)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hina, hua]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hsa_nn, abs_of_nonneg hzb_nn, abs_zero, zero_add]
    ring
  have htb : ol1Target g gL G u z b =
      (g * (m_p : ℝ) * z s_b) / (gL + g * ((m_p : ℝ) * z s_b + (m_c : ℝ) * z a)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinb, hub]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hsb_nn, abs_of_nonneg hza_nn, abs_zero, zero_add]
    ring
  have hda : 0 < gL + g * ((m_p : ℝ) * z s_a + (m_c : ℝ) * z b) := by
    nlinarith [mul_nonneg (le_of_lt hmp_pos) hsa_nn, mul_nonneg hmc_nn hzb_nn]
  have hdb : 0 < gL + g * ((m_p : ℝ) * z s_b + (m_c : ℝ) * z a) := by
    nlinarith [mul_nonneg (le_of_lt hmp_pos) hsb_nn, mul_nonneg hmc_nn hza_nn]
  have ht_lt : ol1Target g gL G u z b < ol1Target g gL G u z a := by
    rw [hta, htb, div_lt_div_iff₀ hdb hda]
    have hdiff : g * (m_p : ℝ) * z s_b < g * (m_p : ℝ) * z s_a := by
      nlinarith [mul_pos hg hmp_pos]
    have hsh : g * (m_c : ℝ) * z b ≤ g * (m_c : ℝ) * z a := by
      nlinarith [mul_nonneg (le_of_lt hg) hmc_nn]
    nlinarith [mul_nonneg (le_of_lt hg) (mul_nonneg (le_of_lt hmp_pos) hsb_nn),
      mul_nonneg (le_of_lt hg) (mul_nonneg hmc_nn hzb_nn)]
  have htb_nn : 0 ≤ ol1Target g gL G u z b := by
    rw [htb]
    exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hmp_pos)) hsb_nn) (le_of_lt hdb)
  have habv_a : tau < ol1Target g gL G u z a := by rw [hta]; exact habv
  unfold ol1Step shrinkTau
  rw [if_pos habv_a]
  split_ifs with h1 h2
  · linarith
  · linarith
  · linarith

/-- **R85_05 (Two-niche response matrix full-rank criterion vs. rank-1 clone collapse — Layer C).**
For two agents with receptive-field weight vectors `(w11, w12)` and `(w21, w22)`:
1. Cloned weights (`w21 = w11 ∧ w22 = w12`) force exact rank-1 Jacobian collapse (`det = 0`);
2. For positive cross-weights (`w12 > 0, w22 > 0`), the response matrix has full rank (`det ≠ 0`)
   if and only if the two agents specialize to distinct receptive-field ratios (`w11 / w12 ≠ w21 / w22`). -/
theorem r85_two_niche_response_matrix_full_rank_iff_distinct_ratios
    (w11 w12 w21 w22 : ℝ) :
    ((w21 = w11 ∧ w22 = w12) → w11 * w22 - w12 * w21 = 0) ∧
    (0 < w12 → 0 < w22 →
      (w11 * w22 - w12 * w21 ≠ 0 ↔ w11 / w12 ≠ w21 / w22)) := by
  constructor
  · rintro ⟨rfl, rfl⟩; ring
  · intro hw12 hw22
    constructor
    · intro hdet hrat
      apply hdet
      have hEq : w11 * w22 = w21 * w12 := (div_eq_div_iff (ne_of_gt hw12) (ne_of_gt hw22)).1 hrat
      linarith
    · intro hrat hdet
      apply hrat
      rw [div_eq_div_iff (ne_of_gt hw12) (ne_of_gt hw22)]
      linarith

/-- **R85_06 (Niche ensemble worst-case single-sensor-outage strictly beats monoculture — Layer C).**
Under single-sensor outage across two complementary sensors (`(x, 0)` vs. `(0, x)` with `x > 0`),
a monoculture ensemble reading only `s_1` suffers worst-case output `0`, whereas a niche-differentiated
pair achieves strictly positive worst-case minimax output `(m * x) / (a + m * x) - tau > 0`. -/
theorem r85_niche_ensemble_worst_case_outage_strictly_beats_monoculture
    (a m x tau : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hx : 0 < x)
    (habv : tau < (m * x) / (a + m * x)) :
    let y_active := (m * x) / (a + m * x) - tau
    let mono_worst := min (2 * y_active) 0
    let niche_worst := min (y_active + 0) (0 + y_active)
    0 < (m * x) / (a + m * x) ∧ (m * x) / (a + m * x) < 1 ∧
      mono_worst = 0 ∧ niche_worst = y_active ∧ mono_worst < niche_worst := by
  dsimp only
  have hmx : 0 < m * x := mul_pos hm hx
  have hden : 0 < a + m * x := add_pos ha hmx
  have hraw_pos : 0 < (m * x) / (a + m * x) := div_pos hmx hden
  have hraw_lt1 : (m * x) / (a + m * x) < 1 := (div_lt_one hden).2 (lt_add_of_pos_left _ ha)
  have hy_pos : 0 < (m * x) / (a + m * x) - tau := sub_pos.2 habv
  refine ⟨hraw_pos, hraw_lt1, min_eq_right (by linarith), ?_, ?_⟩
  · simp [min_self]
  · rw [min_eq_right (by linarith)]
    simp only [add_zero, zero_add, min_self]
    exact hy_pos

/-- **R86_01 (Divisive proportional resource clearing exact budget conservation and positive reserve — Layer C).**
For any `K : ℕ` competing agents with nonnegative demands `d : Fin K → ℝ`, positive gain `g > 0`,
and positive leak reserve `gL > 0`, divisive clearing `alloc i = (g * d i) / (gL + g * ∑ j, d j)`
automatically enforces nonnegativity, exact budget conservation (`∑ alloc i + reserve = 1`),
zero deficit (`∑ alloc i < 1`), and strictly positive system reserve `reserve > 0`. -/
theorem r86_divisive_proportional_clearing_budget_conservation_and_reserve
    (K : ℕ) (g gL : ℝ) (d : Fin K → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hd : ∀ i : Fin K, 0 ≤ d i) :
    let D := gL + g * ∑ j : Fin K, d j
    let alloc : Fin K → ℝ := fun i => (g * d i) / D
    let reserve := gL / D
    (∀ i : Fin K, 0 ≤ alloc i) ∧
    0 < reserve ∧
    (∑ i : Fin K, alloc i) + reserve = 1 ∧
    (∑ i : Fin K, alloc i) < 1 := by
  dsimp only
  have hsum_nn : 0 ≤ ∑ j : Fin K, d j := Finset.sum_nonneg (fun j _ => hd j)
  have hD_pos : 0 < gL + g * ∑ j : Fin K, d j := by nlinarith
  have halloc_nn : ∀ i : Fin K, 0 ≤ (g * d i) / (gL + g * ∑ j : Fin K, d j) := fun i =>
    div_nonneg (mul_nonneg (le_of_lt hg) (hd i)) (le_of_lt hD_pos)
  have hres_pos : 0 < gL / (gL + g * ∑ j : Fin K, d j) := div_pos hgL hD_pos
  have hcons : (∑ i : Fin K, (g * d i) / (gL + g * ∑ j : Fin K, d j)) +
      gL / (gL + g * ∑ j : Fin K, d j) = 1 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div, add_comm]
    exact div_self (ne_of_gt hD_pos)
  exact ⟨halloc_nn, hres_pos, hcons, by linarith⟩

/-- **R86_02 (Quadratic anti-hoarding self-shunt incumbent ceiling — Layer A).**
Adding a quadratic pure-shunt self-damping edge `(0, m_hoard, [inc, inc])` onto an incumbent
clearing node `inc` caps its post-`shrinkTau` allocation below `(g * m_inc) / (gL + g * m_inc +
g * m_hoard * (z inc) ^ 2)` for all `z u_src ∈ [0, 1]`, strictly below the unshunted ceiling
`(g * m_inc) / (gL + g * m_inc)` whenever `z inc > 0`. -/
theorem r86_anti_hoarding_quadratic_self_shunt_incumbent_ceiling
    {N : ℕ} (g gL tau : ℝ) (m_inc m_hoard : ℕ) (G : OneLawHypergraph N)
    (u z : Fin N → ℝ) (inc u_src : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hmi : 1 ≤ m_inc) (hmh : 1 ≤ m_hoard)
    (hin : G.incoming inc =
      [{ sign := TermSign.pos, mult := m_inc, factors := [u_src] },
       { sign := TermSign.zero, mult := m_hoard, factors := [inc, inc] }])
    (hu : u inc = 0)
    (hsrc0 : 0 ≤ z u_src) (hsrc1 : z u_src ≤ 1) (hinc_pos : 0 < z inc) :
    ol1Step g gL tau G u z inc ≤
      (g * (m_inc : ℝ)) / (gL + g * (m_inc : ℝ) + g * (m_hoard : ℝ) * (z inc) ^ 2) ∧
    (g * (m_inc : ℝ)) / (gL + g * (m_inc : ℝ) + g * (m_hoard : ℝ) * (z inc) ^ 2) <
      (g * (m_inc : ℝ)) / (gL + g * (m_inc : ℝ)) := by
  have hmi_pos : (0 : ℝ) < (m_inc : ℝ) := Nat.cast_pos.2 (by omega)
  have hmh_pos : (0 : ℝ) < (m_hoard : ℝ) := Nat.cast_pos.2 (by omega)
  have htarg_eq : ol1Target g gL G u z inc =
      (g * (m_inc : ℝ) * z u_src) /
      (gL + g * (m_inc : ℝ) * z u_src + g * (m_hoard : ℝ) * (z inc) ^ 2) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hin, hu]
    have hp2 : 0 ≤ z inc * z inc := mul_nonneg (le_of_lt hinc_pos) (le_of_lt hinc_pos)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hsrc0, abs_of_nonneg hp2, abs_zero, zero_add]
    ring
  have hmono : ol1Target g gL G u z inc ≤
      (g * (m_inc : ℝ)) / (gL + g * (m_inc : ℝ) + g * (m_hoard : ℝ) * (z inc) ^ 2) := by
    rw [htarg_eq]
    have hx_nn : 0 ≤ g * (m_inc : ℝ) * z u_src :=
      mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hmi_pos)) hsrc0
    have hx_le : g * (m_inc : ℝ) * z u_src ≤ g * (m_inc : ℝ) := by
      nlinarith [mul_pos hg hmi_pos]
    have hd_nn : 0 ≤ g * (m_hoard : ℝ) * (z inc) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hmh_pos)) (sq_nonneg (z inc))
    exact r84_div_mono_add_num hx_nn hx_le hgL hd_nn
  have hstep_le : ol1Step g gL tau G u z inc ≤ ol1Target g gL G u z inc := by
    unfold ol1Step
    have ht_nn : 0 ≤ ol1Target g gL G u z inc := by
      rw [htarg_eq]
      exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hmi_pos)) hsrc0)
        (by nlinarith [mul_nonneg (le_of_lt hg) (mul_nonneg (le_of_lt hmi_pos) hsrc0),
          mul_nonneg (le_of_lt hg) (mul_nonneg (le_of_lt hmh_pos) (sq_nonneg (z inc)))])
    unfold shrinkTau
    split_ifs <;> linarith
  have hstrict : (g * (m_inc : ℝ)) / (gL + g * (m_inc : ℝ) + g * (m_hoard : ℝ) * (z inc) ^ 2) <
      (g * (m_inc : ℝ)) / (gL + g * (m_inc : ℝ)) := by
    have hd1 : 0 < gL + g * (m_inc : ℝ) := by nlinarith [mul_pos hg hmi_pos]
    have hsq_pos : 0 < (z inc) ^ 2 := sq_pos_of_pos hinc_pos
    have hadd_pos : 0 < g * (m_hoard : ℝ) * (z inc) ^ 2 := mul_pos (mul_pos hg hmh_pos) hsq_pos
    have hd2 : 0 < gL + g * (m_inc : ℝ) + g * (m_hoard : ℝ) * (z inc) ^ 2 := by linarith
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith [mul_pos hg hmi_pos]
  exact ⟨le_trans hstep_le hmono, hstrict⟩

/-- **R86_03 (Newcomer strictly positive viability floor under arbitrary bounded incumbent load — Layer A).**
Any newcomer node `nw` with positive drive term `(+1, m_nw, [s_nw])` competing against an arbitrary
list `shunts` of pure-shunt incumbent congestion terms bounded by `D_max` achieves a closed-form
strictly positive post-`shrinkTau` allocation floor `v_floor ≤ ol1Step g gL tau G u z nw`. -/
theorem r86_newcomer_strict_positive_viability_floor_under_bounded_incumbents
    {N : ℕ} (g gL tau D_max : ℝ) (m_nw : ℕ) (G : OneLawHypergraph N)
    (u z : Fin N → ℝ) (nw s_nw : Fin N) (shunts : List (OneLawTerm N))
    (hg : 0 < g) (hgL : 0 < gL) (hmnw : 1 ≤ m_nw)
    (hz_nn : ∀ j : Fin N, 0 ≤ z j) (hsnw_pos : 0 < z s_nw)
    (hin : G.incoming nw = { sign := TermSign.pos, mult := m_nw, factors := [s_nw] } :: shunts)
    (hshunts : ∀ e ∈ shunts, e.sign = TermSign.zero)
    (hD_le : (shunts.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum ≤ D_max)
    (hu : u nw = 0)
    (hviab : tau < (g * (m_nw : ℝ) * z s_nw) / (gL + g * ((m_nw : ℝ) * z s_nw + D_max))) :
    0 < (g * (m_nw : ℝ) * z s_nw) / (gL + g * ((m_nw : ℝ) * z s_nw + D_max)) - tau ∧
    (g * (m_nw : ℝ) * z s_nw) / (gL + g * ((m_nw : ℝ) * z s_nw + D_max)) - tau ≤
      ol1Step g gL tau G u z nw := by
  have hmnw_pos : (0 : ℝ) < (m_nw : ℝ) := Nat.cast_pos.2 (by omega)
  have hsh_ss : (shunts.map (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    simp [hshunts e he, TermSign.toReal]
  have hsh_den_eq : (shunts.map (fun e => (e.mult : ℝ) * |e.evalProd z|)).sum =
      (shunts.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum := by
    congr 1
    apply List.map_congr_left
    intro e _
    rw [abs_of_nonneg (r84_evalProd_nonneg e z hz_nn)]
  have hsh_den_nn : 0 ≤ (shunts.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum := by
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
    exact mul_nonneg (Nat.cast_nonneg e.mult) (r84_evalProd_nonneg e z hz_nn)
  have hss : G.signedSum z nw = (m_nw : ℝ) * z s_nw := by
    unfold OneLawHypergraph.signedSum
    rw [hin, List.map_cons, List.sum_cons, hsh_ss, add_zero]
    simp [TermSign.toReal, OneLawTerm.evalProd]
  have hden : G.denomSum z nw = (m_nw : ℝ) * z s_nw +
      (shunts.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum := by
    unfold OneLawHypergraph.denomSum
    rw [hin, List.map_cons, List.sum_cons, hsh_den_eq]
    simp [OneLawTerm.evalProd, abs_of_nonneg (le_of_lt hsnw_pos)]
  have hD_nn : 0 ≤ D_max := le_trans hsh_den_nn hD_le
  have hden_lo : 0 < gL + g * ((m_nw : ℝ) * z s_nw +
      (shunts.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum) := by
    nlinarith [mul_pos hmnw_pos hsnw_pos]
  have hden_hi : 0 < gL + g * ((m_nw : ℝ) * z s_nw + D_max) := by
    nlinarith [mul_pos hmnw_pos hsnw_pos]
  have htarg_ge : (g * (m_nw : ℝ) * z s_nw) / (gL + g * ((m_nw : ℝ) * z s_nw + D_max)) ≤
      ol1Target g gL G u z nw := by
    unfold ol1Target
    rw [hu, hss, hden, abs_zero, zero_add, add_zero]
    rw [div_le_div_iff₀ hden_hi hden_lo]
    have hnum_nn : 0 ≤ g * (m_nw : ℝ) * z s_nw :=
      mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hmnw_pos)) (le_of_lt hsnw_pos)
    have hden_cmp : gL + g * ((m_nw : ℝ) * z s_nw +
        (shunts.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum) ≤
        gL + g * ((m_nw : ℝ) * z s_nw + D_max) := by nlinarith
    have hring : g * ((m_nw : ℝ) * z s_nw) = g * (m_nw : ℝ) * z s_nw := by ring
    rw [hring]
    exact mul_le_mul_of_nonneg_left hden_cmp hnum_nn
  refine ⟨by linarith, ?_⟩
  unfold ol1Step
  have hgt : tau < ol1Target g gL G u z nw := lt_of_lt_of_le hviab htarg_ge
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

/-- **R86_04 (Anti-hoarding incumbent damping strictly increases newcomer clearing headroom — Layer C).**
Whenever quadratic self-damping strictly reduces an incumbent's effective load (`0 ≤ d_inc' < d_inc`)
at a shared clearing pool with positive newcomer demand `d_nw > 0`, both the newcomer's clearing
share and the system leak reserve strictly increase. -/
theorem r86_hoarding_self_damping_strictly_increases_newcomer_headroom
    (g gL d_nw d_inc d_inc' : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hdnw : 0 < d_nw) (hd' : 0 ≤ d_inc') (hdrop : d_inc' < d_inc) :
    (g * d_nw) / (gL + g * (d_nw + d_inc)) < (g * d_nw) / (gL + g * (d_nw + d_inc')) ∧
    gL / (gL + g * (d_nw + d_inc)) < gL / (gL + g * (d_nw + d_inc')) := by
  have hd1 : 0 < gL + g * (d_nw + d_inc') := by nlinarith
  have hd2 : 0 < gL + g * (d_nw + d_inc) := by nlinarith
  have hden_lt : gL + g * (d_nw + d_inc') < gL + g * (d_nw + d_inc) := by nlinarith
  constructor
  · rw [div_lt_div_iff₀ hd2 hd1]
    exact mul_lt_mul_of_pos_left hden_lt (mul_pos hg hdnw)
  · rw [div_lt_div_iff₀ hd2 hd1]
    exact mul_lt_mul_of_pos_left hden_lt hgL

/-- **R86_05 (Asynchronous clearing cone enclosure and strict demand-order fairness — Layer A).**
On any positive-cone clearing hypergraph `G`, two competing agents `i, j` sharing a common
congestion denominator (`G.denomSum z i = G.denomSum z j`) and equal firing rate `r i = r j > 0`
preserve `[0, 1)` enclosure and strict demand-order fairness (`z i ≤ z j` and `signedSum i <
signedSum j` implies `ol1AsyncStep i < ol1AsyncStep j`). -/
theorem r86_async_clearing_fair_order_and_cone_enclosure
    {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (S : Fin N → Bool) (r u z : Fin N → ℝ) (i j : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ k : Fin N, ∀ e ∈ G.incoming k, e.sign ≠ TermSign.neg)
    (hu_nn : ∀ k : Fin N, 0 ≤ u k) (hz_nn : ∀ k : Fin N, 0 ≤ z k)
    (hzj1 : z j < 1)
    (hui : u i = 0) (huj : u j = 0)
    (hden_eq : G.denomSum z i = G.denomSum z j)
    (hss_lt : G.signedSum z i < G.signedSum z j)
    (hSi : S i = true) (hSj : S j = true)
    (hr_eq : r i = r j) (hrj0 : 0 < r j) (hrj1 : r j ≤ 1)
    (hz_le : z i ≤ z j)
    (habv : tau < ol1Target g gL G u z j) :
    0 ≤ ol1AsyncStep g gL tau G S r u z i ∧
    ol1AsyncStep g gL tau G S r u z i < ol1AsyncStep g gL tau G S r u z j ∧
    ol1AsyncStep g gL tau G S r u z j < 1 := by
  have hden_nn : 0 ≤ G.denomSum z j := by
    unfold OneLawHypergraph.denomSum
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
    exact mul_nonneg (Nat.cast_nonneg e.mult) (abs_nonneg _)
  have hden_pos : 0 < gL + g * G.denomSum z j := by nlinarith
  have hti_lt_tj : ol1Target g gL G u z i < ol1Target g gL G u z j := by
    unfold ol1Target
    simp only [hui, huj, hden_eq, abs_zero, zero_add, add_zero]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hss_lt hg) hden_pos
  have hstep_i_lt_j : ol1Step g gL tau G u z i < ol1Step g gL tau G u z j := by
    have hsi_nn : 0 ≤ ol1Step g gL tau G u z i :=
      (r12_compiled_positive_cone_nonneg_invariance G g gL tau u z (le_of_lt hg) hgL htau
        hu_nn hz_nn hposG i).1
    unfold ol1Step at hsi_nn ⊢
    unfold shrinkTau at hsi_nn ⊢
    rw [if_pos habv]
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
  have hcone_i := r12_compiled_positive_cone_nonneg_invariance G g gL tau u z (le_of_lt hg) hgL htau
    hu_nn hz_nn hposG i
  have hcone_j := r12_compiled_positive_cone_nonneg_invariance G g gL tau u z (le_of_lt hg) hgL htau
    hu_nn hz_nn hposG j
  simp only [ol1AsyncStep, hSi, hSj, ↓reduceIte, hr_eq]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hz_nn i, hcone_i.1]
  · nlinarith
  · nlinarith [hcone_j.2]

/-- **R86_06 (Unshunted incumbent lateral monopoly lockout converse — Layer A).**
Conversely, without anti-hoarding caps, if an incumbent injects lateral lockout shunt `m_lock * z inc`
large enough that `g * m_nw * z s_nw ≤ tau * (gL + g * (m_nw * z s_nw + m_lock * z inc))`, the
newcomer is crushed into the `tau`-deadzone with exact `0.0` allocation (`monopoly lockout`). -/
theorem r86_unshunted_incumbent_monopoly_lockout_converse
    {N : ℕ} (g gL tau : ℝ) (m_nw m_lock : ℕ) (G : OneLawHypergraph N)
    (u z : Fin N → ℝ) (nw s_nw inc : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hin : G.incoming nw =
      [{ sign := TermSign.pos, mult := m_nw, factors := [s_nw] },
       { sign := TermSign.zero, mult := m_lock, factors := [inc] }])
    (hu : u nw = 0) (hsnw : 0 ≤ z s_nw) (hinc : 0 ≤ z inc)
    (hlock : g * (m_nw : ℝ) * z s_nw ≤
      tau * (gL + g * ((m_nw : ℝ) * z s_nw + (m_lock : ℝ) * z inc))) :
    ol1Step g gL tau G u z nw = 0 := by
  have hp1 : 0 ≤ (m_nw : ℝ) * z s_nw := mul_nonneg (Nat.cast_nonneg m_nw) hsnw
  have hp2 : 0 ≤ (m_lock : ℝ) * z inc := mul_nonneg (Nat.cast_nonneg m_lock) hinc
  have htarg_eq : ol1Target g gL G u z nw =
      (g * (m_nw : ℝ) * z s_nw) / (gL + g * ((m_nw : ℝ) * z s_nw + (m_lock : ℝ) * z inc)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hin, hu]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
      mul_one, abs_of_nonneg hsnw, abs_of_nonneg hinc, abs_zero, zero_add]
    ring
  have hden_pos : 0 < gL + g * ((m_nw : ℝ) * z s_nw + (m_lock : ℝ) * z inc) := by nlinarith
  have ht_nn : 0 ≤ ol1Target g gL G u z nw := by
    rw [htarg_eq]
    exact div_nonneg (by nlinarith) (le_of_lt hden_pos)
  have ht_le : ol1Target g gL G u z nw ≤ tau := by
    rw [htarg_eq]
    exact (div_le_iff₀ hden_pos).2 hlock
  unfold ol1Step shrinkTau
  rw [if_neg (not_lt.2 ht_le), if_neg (by linarith)]

/-- **R87_01 (All-time asynchronous constitutional memory persistence under quiescent consensus — Layer A).**
A constitutional clause node `c` encoded as a `k=2` positive-cone self-triangle `(+1, m_s, [c, c])`
with no active repeal shunts preserves `z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t c` across
ALL `t : ℕ` and ALL asynchronous schedules `S, r` (`0` spontaneous constitutional drift). -/
theorem r87_constitutional_memory_persistence_all_time_async
    {N : ℕ} (g gL tau z_lock : ℝ) (m_s : ℕ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (c : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (hz_lock : 0 < z_lock)
    (hin : G.incoming c = [{ sign := TermSign.pos, mult := m_s, factors := [c, c] }])
    (hr : ∀ (t : ℕ), 0 ≤ r t c ∧ r t c ≤ 1)
    (hu_nn : ∀ (t : ℕ), 0 ≤ u t c)
    (hinit : z_lock ≤ z0 c)
    (hlatch : z_lock ≤ (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) - tau) :
    ∀ t : ℕ, z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t c := by
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hSt : S t c
    · simp only [hSt, ↓reduceIte]
      set zt := ol1AsyncIter g gL tau G S r u z0 t
      have hzc_nn : 0 ≤ zt c := le_trans (le_of_lt hz_lock) ih
      have hms_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
      have hsq_ge : z_lock ^ 2 ≤ zt c * zt c := by nlinarith
      have hx_le : g * (m_s : ℝ) * z_lock ^ 2 ≤ g * ((m_s : ℝ) * (zt c * zt c)) := by
        nlinarith [mul_nonneg (le_of_lt hg) hms_nn]
      have htarg_eq : ol1Target g gL G (u t) zt c =
          (u t c + g * ((m_s : ℝ) * (zt c * zt c))) /
          (gL + u t c + g * ((m_s : ℝ) * (zt c * zt c))) := by
        unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hin]
        have hp : 0 ≤ zt c * zt c := mul_nonneg hzc_nn hzc_nn
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
          abs_of_nonneg hp, abs_of_nonneg (hu_nn t)]
      have htarg_ge : (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) ≤
          ol1Target g gL G (u t) zt c := by
        rw [htarg_eq]
        have h1 : (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2 + 0) ≤
            (g * ((m_s : ℝ) * (zt c * zt c))) / (gL + g * ((m_s : ℝ) * (zt c * zt c)) + 0) :=
          r84_div_mono_add_num (mul_nonneg (mul_nonneg (le_of_lt hg) hms_nn) (sq_nonneg z_lock))
            hx_le hgL le_rfl
        have h2 : (g * ((m_s : ℝ) * (zt c * zt c))) / (gL + g * ((m_s : ℝ) * (zt c * zt c)) + 0) ≤
            (u t c + g * ((m_s : ℝ) * (zt c * zt c))) /
            (gL + u t c + (g * ((m_s : ℝ) * (zt c * zt c)) + 0)) :=
          r84_div_add_u_ge (hu_nn t)
            (le_trans (mul_nonneg (mul_nonneg (le_of_lt hg) hms_nn) (sq_nonneg z_lock)) hx_le)
            hgL le_rfl
        simpa only [add_zero] using le_trans h1 h2
      have hstep_ge : z_lock ≤ ol1Step g gL tau G (u t) zt c := by
        unfold ol1Step shrinkTau
        rw [if_pos (by linarith : tau < ol1Target g gL G (u t) zt c)]
        linarith
      have hr0 := (hr t).1
      have hr1 := (hr t).2
      nlinarith
    · simp only [hSt, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **R87_02 (All-time asynchronous minority-capture resistance below repeal quorum — Layer A).**
When a constitutional clause `c` carries pure-shunt repeal terms `repeal_terms` whose aggregate
pressure across `[0, 1)^N` is bounded by minority budget `D_min` satisfying the survival condition
`z_lock ≤ (g * m_s * z_lock ^ 2) / (gL + g * (m_s * z_lock ^ 2 + D_min)) - tau`, NO committed
minority coalition can collapse `c` across ALL `t : ℕ` and ALL asynchronous schedules `S, r`. -/
theorem r87_minority_capture_resistance_below_repeal_quorum_all_time
    {N : ℕ} (g gL tau z_lock D_min : ℝ) (m_s : ℕ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (c : Fin N) (repeal_terms : List (OneLawTerm N))
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hz_lock : 0 < z_lock)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hin : G.incoming c = { sign := TermSign.pos, mult := m_s, factors := [c, c] } :: repeal_terms)
    (hrep_zero : ∀ e ∈ repeal_terms, e.sign = TermSign.zero)
    (hrep_bound : ∀ z : Fin N → ℝ, (∀ i : Fin N, 0 ≤ z i ∧ z i < 1) →
      (repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum ≤ D_min)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1)
    (hinit : z_lock ≤ z0 c)
    (hsurv : z_lock ≤ (g * (m_s : ℝ) * z_lock ^ 2) /
      (gL + g * ((m_s : ℝ) * z_lock ^ 2 + D_min)) - tau) :
    ∀ t : ℕ, z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t c := by
  have hcone := r84_asyncIter_cone G g gL tau S r u z0 (le_of_lt hg) hgL htau hposG hr hu_nn hz0
  intro t
  induction t with
  | zero => exact hinit
  | succ t ih =>
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hSt : S t c
    · simp only [hSt, ↓reduceIte]
      set zt := ol1AsyncIter g gL tau G S r u z0 t
      have hzt_nn : ∀ j : Fin N, 0 ≤ zt j := fun j => (hcone t j).1
      have hms_nn : (0 : ℝ) ≤ (m_s : ℝ) := Nat.cast_nonneg m_s
      have hrep_ss : (repeal_terms.map (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd zt)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
        simp [hrep_zero e he, TermSign.toReal]
      have hrep_den_eq : (repeal_terms.map (fun e => (e.mult : ℝ) * |e.evalProd zt|)).sum =
          (repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd zt)).sum := by
        congr 1
        apply List.map_congr_left
        intro e _
        rw [abs_of_nonneg (r84_evalProd_nonneg e zt hzt_nn)]
      have hrep_nn : 0 ≤ (repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd zt)).sum := by
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg e.mult) (r84_evalProd_nonneg e zt hzt_nn)
      have hrep_le : (repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd zt)).sum ≤ D_min :=
        hrep_bound zt (hcone t)
      have hD_nn : 0 ≤ D_min := le_trans hrep_nn hrep_le
      have hss : G.signedSum zt c = (m_s : ℝ) * (zt c * zt c) := by
        unfold OneLawHypergraph.signedSum
        rw [hin, List.map_cons, List.sum_cons, hrep_ss, add_zero]
        simp [TermSign.toReal, OneLawTerm.evalProd]
      have hden : G.denomSum zt c = (m_s : ℝ) * (zt c * zt c) +
          (repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd zt)).sum := by
        unfold OneLawHypergraph.denomSum
        rw [hin, List.map_cons, List.sum_cons, hrep_den_eq]
        have hp : 0 ≤ zt c * zt c := mul_nonneg (hzt_nn c) (hzt_nn c)
        simp [OneLawTerm.evalProd, abs_of_nonneg hp]
      have hsq_ge : z_lock ^ 2 ≤ zt c * zt c := by nlinarith
      have hx_le : g * (m_s : ℝ) * z_lock ^ 2 ≤ g * ((m_s : ℝ) * (zt c * zt c)) := by
        nlinarith [mul_nonneg (le_of_lt hg) hms_nn]
      set R := (repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd zt)).sum
      have h1 : (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2 + g * D_min) ≤
          (g * ((m_s : ℝ) * (zt c * zt c))) / (gL + g * ((m_s : ℝ) * (zt c * zt c)) + g * D_min) :=
        r84_div_mono_add_num (mul_nonneg (mul_nonneg (le_of_lt hg) hms_nn) (sq_nonneg z_lock))
          hx_le hgL (mul_nonneg (le_of_lt hg) hD_nn)
      have h2 : (g * ((m_s : ℝ) * (zt c * zt c))) / (gL + g * ((m_s : ℝ) * (zt c * zt c)) + g * D_min) ≤
          (g * ((m_s : ℝ) * (zt c * zt c))) / (gL + g * ((m_s : ℝ) * (zt c * zt c)) + g * R) := by
        have hd1 : 0 < gL + g * ((m_s : ℝ) * (zt c * zt c)) + g * R := by
          nlinarith [mul_nonneg (le_of_lt hg) (mul_nonneg hms_nn (mul_nonneg (hzt_nn c) (hzt_nn c)))]
        have hd2 : 0 < gL + g * ((m_s : ℝ) * (zt c * zt c)) + g * D_min := by linarith [mul_le_mul_of_nonneg_left hrep_le (le_of_lt hg)]
        rw [div_le_div_iff₀ hd2 hd1]
        have hnum_nn : 0 ≤ g * ((m_s : ℝ) * (zt c * zt c)) :=
          mul_nonneg (le_of_lt hg) (mul_nonneg hms_nn (mul_nonneg (hzt_nn c) (hzt_nn c)))
        exact mul_le_mul_of_nonneg_left (by nlinarith) hnum_nn
      have h3 : (g * ((m_s : ℝ) * (zt c * zt c))) / (gL + g * ((m_s : ℝ) * (zt c * zt c)) + g * R) ≤
          (u t c + g * ((m_s : ℝ) * (zt c * zt c))) /
          (gL + u t c + (g * ((m_s : ℝ) * (zt c * zt c)) + g * R)) :=
        r84_div_add_u_ge (hu_nn t c)
          (mul_nonneg (le_of_lt hg) (mul_nonneg hms_nn (mul_nonneg (hzt_nn c) (hzt_nn c))))
          hgL (mul_nonneg (le_of_lt hg) hrep_nn)
      have htarg_ge : (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * ((m_s : ℝ) * z_lock ^ 2 + D_min)) ≤
          ol1Target g gL G (u t) zt c := by
        unfold ol1Target
        rw [hss, hden, abs_of_nonneg (hu_nn t c)]
        have hring_l : gL + g * ((m_s : ℝ) * z_lock ^ 2 + D_min) =
            gL + g * (m_s : ℝ) * z_lock ^ 2 + g * D_min := by ring
        have hring_r : gL + u t c + g * ((m_s : ℝ) * (zt c * zt c) + R) =
            gL + u t c + (g * ((m_s : ℝ) * (zt c * zt c)) + g * R) := by ring
        rw [hring_l, hring_r]
        exact le_trans (le_trans h1 h2) h3
      have hstep_ge : z_lock ≤ ol1Step g gL tau G (u t) zt c := by
        unfold ol1Step shrinkTau
        rw [if_pos (by linarith : tau < ol1Target g gL G (u t) zt c)]
        linarith
      have hr0 := (hr t c).1
      have hr1 := (hr t c).2
      nlinarith
    · simp only [hSt, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **R87_03 (Majority-quorum revisability strict contraction and finite-horizon deadzone reset — Layer B).**
Once a legitimate revision quorum injects pure-shunt repeal load `D_maj > m_s / 4 - gL / g`
(with zero weight deletion and zero negative weights), the constitutional map strictly contracts
at every `z > 0` and `shrinkTau` drops every `z ≥ 0` by at least `tau` per synchronous tick
(`shrinkTau tau (F z) ≤ max 0 (z - tau)`), guaranteeing finite-horizon revision to exact `0.0`. -/
theorem r87_majority_quorum_revisability_strict_contraction_to_deadzone
    (g gL tau m_s D_maj : ℝ)
    (hg : 0 < g) (htau : 0 < tau) (hms : 0 < m_s)
    (hquorum : m_s / 4 - gL / g < D_maj) :
    (∀ z : ℝ, 0 < z → (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D_maj)) < z) ∧
    (∀ z : ℝ, 0 ≤ z →
      shrinkTau tau ((g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D_maj))) ≤ max 0 (z - tau)) := by
  have hmargin : g * m_s / 4 < gL + g * D_maj := by
    have hmul := mul_lt_mul_of_pos_left hquorum hg
    have hsimp : g * (m_s / 4 - gL / g) = g * m_s / 4 - gL := by
      field_simp [ne_of_gt hg]
    linarith
  have hstrict : ∀ z : ℝ, 0 < z → (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D_maj)) < z := by
    intro z hz
    have hden_pos : 0 < gL + g * (m_s * z ^ 2 + D_maj) := by
      have hsq : 0 ≤ g * m_s * z ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hms)) (sq_nonneg z)
      nlinarith
    rw [div_lt_iff₀ hden_pos]
    have hcomp : 0 ≤ g * m_s * (z - 1 / 2) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hms)) (sq_nonneg (z - 1 / 2))
    nlinarith
  refine ⟨hstrict, ?_⟩
  intro z hz
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [shrinkTau_zero (le_of_lt htau)]
  · have hlt := hstrict z hz_pos
    have hden_pos : 0 < gL + g * (m_s * z ^ 2 + D_maj) := by
      nlinarith [mul_pos hg hms, sq_pos_of_pos hz_pos]
    have hf_nn : 0 ≤ (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D_maj)) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hg) (le_of_lt hms)) (sq_nonneg z)) (le_of_lt hden_pos)
    unfold shrinkTau
    split_ifs with h1 h2
    · exact le_trans (by linarith : (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D_maj)) - tau ≤ z - tau)
        (le_max_right 0 (z - tau))
    · linarith
    · exact le_max_left 0 (z - tau)

/-- **R87_04 (Active constitutional amendment causes exact `0.0` collateral on orthogonal clauses across all generations — Layer A).**
When `G_new` actively amends clause(s) outside a causally closed dormant constitutional sub-corpus
`Dormant : Finset (Fin N)` (`∀ d ∈ Dormant, G_new.incoming d = G_old.incoming d` and all incoming
factors of `Dormant` lie in `Dormant`), every dormant clause `d ∈ Dormant` preserves bit-identical
trajectory `ol1Iter g gL tau G_new u z0 t d = ol1Iter g gL tau G_old u z0 t d` for ALL `t : ℕ`. -/
theorem r87_iterated_constitutional_amendment_zero_dormant_collateral
    {N : ℕ} (g gL tau : ℝ) (G_old G_new : OneLawHypergraph N)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (Dormant : Finset (Fin N))
    (hwire : ∀ d ∈ Dormant, G_new.incoming d = G_old.incoming d)
    (hclosed : ∀ d ∈ Dormant, ∀ e ∈ G_old.incoming d, ∀ f ∈ e.factors, f ∈ Dormant) :
    ∀ (t : ℕ) (d : Fin N), d ∈ Dormant →
      ol1Iter g gL tau G_new u z0 t d = ol1Iter g gL tau G_old u z0 t d := by
  intro t
  induction t with
  | zero =>
    intro d _
    rfl
  | succ t ih =>
    intro d hd
    simp only [ol1Iter, ol1Step, ol1Target]
    have hprod_eq : ∀ e ∈ G_old.incoming d,
        e.evalProd (ol1Iter g gL tau G_new u z0 t) =
        e.evalProd (ol1Iter g gL tau G_old u z0 t) := by
      intro e he
      unfold OneLawTerm.evalProd
      congr 1
      apply List.map_congr_left
      intro f hf
      exact ih f (hclosed d hd e he f hf)
    have hss_eq : G_new.signedSum (ol1Iter g gL tau G_new u z0 t) d =
        G_old.signedSum (ol1Iter g gL tau G_old u z0 t) d := by
      unfold OneLawHypergraph.signedSum
      rw [hwire d hd]
      congr 1
      apply List.map_congr_left
      intro e he
      rw [hprod_eq e he]
    have hden_eq : G_new.denomSum (ol1Iter g gL tau G_new u z0 t) d =
        G_old.denomSum (ol1Iter g gL tau G_old u z0 t) d := by
      unfold OneLawHypergraph.denomSum
      rw [hwire d hd]
      congr 1
      apply List.map_congr_left
      intro e he
      rw [hprod_eq e he]
    rw [hss_eq, hden_eq]

/-- **R87_05 (Bounded-degree $N$-agent federation revisability window & population-size invariance — Layer C).**
For any total federation population `N_pop : ℕ` with arbitrary inactive bystander agents
(`bystander : Fin N_pop → ℝ`, `∀ j, bystander j = 0`), local self-triangle degree `m_s > 4 * a`,
per-agent repeal weight `d_agent > 0`, and coalition sizes `k_min, k_maj` bracketing the exact
critical quorum `k_min * d_agent < m_s / 4 - a < k_maj * d_agent`:
1. The minority coalition fails to depress the `z = 1/2` constitutional anchor (`1/2 < F_min(1/2)`);
2. The majority coalition strictly contracts every `z > 0` (`F_maj(z) < z`);
3. Both inequalities are completely invariant to total federation population size `N_pop`. -/
theorem r87_bounded_degree_n_agent_revisability_window_size_invariance
    (N_pop : ℕ) (a m_s d_agent k_min k_maj : ℝ) (bystander : Fin N_pop → ℝ)
    (ha : 0 < a) (hd : 0 < d_agent) (hkmin : 0 ≤ k_min)
    (hb : ∀ j : Fin N_pop, bystander j = 0)
    (hmin_below : k_min * d_agent < m_s / 4 - a)
    (hmaj_above : m_s / 4 - a < k_maj * d_agent) :
    (1 / 2 : ℝ) < (m_s * (1 / 2 : ℝ) ^ 2) /
      (a + m_s * (1 / 2 : ℝ) ^ 2 + k_min * d_agent + ∑ j : Fin N_pop, bystander j) ∧
    (∀ z : ℝ, 0 < z →
      (m_s * z ^ 2) /
        (a + m_s * z ^ 2 + k_maj * d_agent + ∑ j : Fin N_pop, bystander j) < z) := by
  have hbys : ∑ j : Fin N_pop, bystander j = 0 := Finset.sum_eq_zero (fun j _ => hb j)
  simp only [hbys, add_zero]
  have hms_pos : 0 < m_s := by nlinarith [mul_nonneg hkmin (le_of_lt hd)]
  constructor
  · have hden_pos : 0 < a + m_s * (1 / 2 : ℝ) ^ 2 + k_min * d_agent := by
      nlinarith [mul_nonneg hkmin (le_of_lt hd)]
    rw [lt_div_iff₀ hden_pos]
    linarith
  · intro z hz
    have hden_pos : 0 < a + m_s * z ^ 2 + k_maj * d_agent := by
      have hmaj_nn : 0 ≤ k_maj * d_agent := by nlinarith [mul_nonneg hkmin (le_of_lt hd)]
      nlinarith [sq_nonneg z]
    rw [div_lt_iff₀ hden_pos]
    have hcomp : 0 ≤ m_s * (z - 1 / 2) ^ 2 := mul_nonneg (le_of_lt hms_pos) (sq_nonneg (z - 1 / 2))
    nlinarith

/-- **R87_06 (Unbounded-degree supermajority calcification converse — `K_{17}` Constitutional Freeze Wall — Layer A).**
Conversely, if an entrenched constitutional clause `c` accumulates self-triangle degree `m_ent` so
large that `1/2 ≤ (g * m_ent * (1/2) ^ 2) / (gL + g * (m_ent * (1/2) ^ 2 + D_unanimous)) - tau`
against the maximum possible `100%`-unanimous repeal shunt load `D_unanimous`, then EVEN A
UNANIMOUS FEDERATION CANNOT REVISE `c`: `1/2 ≤ ol1AsyncIter g gL tau G S r u z0 t c` holds across
ALL `t : ℕ` and ALL asynchronous schedules (`exact constitutional calcification wall`). -/
theorem r87_unbounded_degree_supermajority_calcification_converse
    {N : ℕ} (g gL tau D_unanimous : ℝ) (m_ent : ℕ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (c : Fin N) (all_repeal_terms : List (OneLawTerm N))
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hin : G.incoming c =
      { sign := TermSign.pos, mult := m_ent, factors := [c, c] } :: all_repeal_terms)
    (hrep_zero : ∀ e ∈ all_repeal_terms, e.sign = TermSign.zero)
    (hrep_bound : ∀ z : Fin N → ℝ, (∀ i : Fin N, 0 ≤ z i ∧ z i < 1) →
      (all_repeal_terms.map (fun e => (e.mult : ℝ) * e.evalProd z)).sum ≤ D_unanimous)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0 : ∀ i : Fin N, 0 ≤ z0 i ∧ z0 i < 1)
    (hinit : (1 / 2 : ℝ) ≤ z0 c)
    (hcalc : (1 / 2 : ℝ) ≤ (g * (m_ent : ℝ) * (1 / 2 : ℝ) ^ 2) /
      (gL + g * ((m_ent : ℝ) * (1 / 2 : ℝ) ^ 2 + D_unanimous)) - tau) :
    ∀ t : ℕ, (1 / 2 : ℝ) ≤ ol1AsyncIter g gL tau G S r u z0 t c :=
  r87_minority_capture_resistance_below_repeal_quorum_all_time
    g gL tau (1 / 2 : ℝ) D_unanimous m_ent G S r u z0 c all_repeal_terms
    hg hgL htau (by norm_num) hposG hin hrep_zero hrep_bound hr hu_nn hz0 hinit hcalc

end Theia.Steering.Part22
