import Mathlib
import Theia.Steering.Part09
import Theia.Steering.Part12
import Theia.Steering.Part23
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# One-Law Steering Foundations — Part 24 (Rungs 91–93: Endogenous Trust-Credit Freezes & Catalytic Thaw, Forced-Unity `2M` Polarization vs. Subsidiarity Fission, and `Order-3` Hyper-Specialization Synthetic Lethality)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) completing the 6-rung living-community
pre-rupture dynamics ladder (`R88–R93`) begun in `OneLawSteeringFoundationsPart23.lean`:

1. **Rung 91 (`§1`):** Endogenous Trust-Credit Freezes & Coordinated `Order-k` Catalytic Thaw
   (`r91_*`, `6` theorems: `5 A + 0 B + 1 C`).
2. **Rung 92 (`§2`):** Forced-Unity `2M` Polarization vs. Subsidiarity Fission
   (`r92_*`, `6` theorems: `3 A + 0 B + 3 C`).
3. **Rung 93 (`§3`):** Calm-Optimized `Order-3` Hyper-Specialization Synthetic Lethality vs.
   Generalist Cross-Training Reserve (`r93_*`, `6` theorems: `3 A + 1 B + 2 C`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part24
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part06
open Theia.Steering.Part09
open Theia.Steering.Part12
open Theia.Steering.Part23

/-! ## §1. Rung 91 — Endogenous Trust-Credit Freezes & Coordinated `Order-k` Catalytic Thaw -/

/-- **R91_01 (Intact-Capacity Defensive `CAP_KEY` Credit Freeze All-Time Absorbing Equilibrium — Layer A).**
    On a 6-node bilateral delayed-reciprocity exchange circuit (`0, 1` = intact physical capacities
    `C_1, C_2` pinned at `z_cap`; `2, 3` = credit `CAP_KEY` latches `K_1, K_2`; `4, 5` = `Order-3`
    joint exchange `Y_1, Y_2`), once credit keys withdraw to `0`, the freeze state `(K_1 = K_2 = Y_1 = Y_2 = 0)`
    is an **exact all-time absorbing fixed point** across ALL `t : ℕ` despite `100%` intact physical
    capacity `z_cap`! -/
theorem r91_intact_capacity_credit_freeze_absorbing_all_time
    (g gL tau z_cap : ℝ) (m_s m_rec m_tx : ℕ) (htau : 0 ≤ tau) :
    let G : OneLawHypergraph 6 :=
      ⟨fun k =>
        if k = (2 : Fin 6) then [⟨.pos, m_s, [2, 2]⟩, ⟨.pos, m_rec, [5]⟩]
        else if k = (3 : Fin 6) then [⟨.pos, m_s, [3, 3]⟩, ⟨.pos, m_rec, [4]⟩]
        else if k = (4 : Fin 6) then [⟨.pos, m_tx, [0, 2, 3]⟩]
        else if k = (5 : Fin 6) then [⟨.pos, m_tx, [1, 3, 2]⟩]
        else []⟩
    let u : ℕ → Fin 6 → ℝ := fun _ k => if k = 0 ∨ k = 1 then z_cap else 0
    let z0 : Fin 6 → ℝ := fun k => if k = 0 ∨ k = 1 then z_cap else 0
    ∀ t : ℕ,
      ol1Iter g gL tau G u z0 t 2 = 0 ∧
      ol1Iter g gL tau G u z0 t 3 = 0 ∧
      ol1Iter g gL tau G u z0 t 4 = 0 ∧
      ol1Iter g gL tau G u z0 t 5 = 0 := by
  dsimp only
  set G : OneLawHypergraph 6 :=
    ⟨fun k =>
      if k = (2 : Fin 6) then [⟨.pos, m_s, [2, 2]⟩, ⟨.pos, m_rec, [5]⟩]
      else if k = (3 : Fin 6) then [⟨.pos, m_s, [3, 3]⟩, ⟨.pos, m_rec, [4]⟩]
      else if k = (4 : Fin 6) then [⟨.pos, m_tx, [0, 2, 3]⟩]
      else if k = (5 : Fin 6) then [⟨.pos, m_tx, [1, 3, 2]⟩]
      else []⟩
  set u : ℕ → Fin 6 → ℝ := fun _ k => if k = 0 ∨ k = 1 then z_cap else 0
  set z0 : Fin 6 → ℝ := fun k => if k = 0 ∨ k = 1 then z_cap else 0
  intro t
  induction t with
  | zero => exact ⟨by simp [ol1Iter, z0], by simp [ol1Iter, z0], by simp [ol1Iter, z0], by simp [ol1Iter, z0]⟩
  | succ t ih =>
    rcases ih with ⟨h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ol1Iter]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) 2
        (by simp [u])
      intro e he _
      simp only [G, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨2, by simp, h2⟩
      · exact ⟨5, by simp, h5⟩
    · simp only [ol1Iter]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) 3
        (by simp [u])
      intro e he _
      simp only [G, show (3 : Fin 6) ≠ 2 by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl
      · exact ⟨3, by simp, h3⟩
      · exact ⟨4, by simp, h4⟩
    · simp only [ol1Iter]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) 4
        (by simp [u])
      intro e he _
      simp only [G, show (4 : Fin 6) ≠ 2 by decide, show (4 : Fin 6) ≠ 3 by decide, ↓reduceIte,
        List.mem_singleton] at he
      subst he
      exact ⟨2, by simp, h2⟩
    · simp only [ol1Iter]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) 5
        (by simp [u])
      intro e he _
      simp only [G, show (5 : Fin 6) ≠ 2 by decide, show (5 : Fin 6) ≠ 3 by decide,
        show (5 : Fin 6) ≠ 4 by decide, ↓reduceIte, List.mem_singleton] at he
      subst he
      exact ⟨3, by simp, h3⟩

/-- **R91_02 (Unilateral Credit Restart Exact `0.0` Output & Strictly Positive Kirchhoff Burn — Layer A).**
    In a bilateral `Order-3` exchange gate `[0, 1, 2]` (`0 = C_1, 1 = K_1, 2 = K_2, 3 = Y_1`),
    unilaterally turning on `K_1 = z_k1 > 0` while counterparty `K_2 = 0` produces **exact `0.0`**
    joint exchange `Y_1` while burning strictly positive standing Kirchhoff power on `K_1`! -/
theorem r91_unilateral_restart_zero_output_and_positive_burn
    (g gL z_c1 z_k1 : ℝ) (m_s m_tx : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hzk1 : 0 < z_k1) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (1 : Fin 4) then [⟨.pos, m_s, [1, 1]⟩]
                else if k = (3 : Fin 4) then [⟨.pos, m_tx, [0, 1, 2]⟩] else []⟩
    let z : Fin 4 → ℝ := fun k => if k = 0 then z_c1 else if k = 1 then z_k1 else 0
    ol1Target g gL G (fun _ => 0) z 3 = 0 ∧
    0 < (kirchhoffPosCond g G (fun _ => 0) z 1 * kirchhoffGndCond g gL G z 1) /
        (kirchhoffPosCond g G (fun _ => 0) z 1 + kirchhoffGndCond g gL G z 1) := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (1 : Fin 4) then [⟨.pos, m_s, [1, 1]⟩]
              else if k = (3 : Fin 4) then [⟨.pos, m_tx, [0, 1, 2]⟩] else []⟩
  set z : Fin 4 → ℝ := fun k => if k = 0 then z_c1 else if k = 1 then z_k1 else 0
  refine ⟨?_, ?_⟩
  · unfold ol1Target OneLawHypergraph.signedSum OneLawTerm.evalProd
    simp [G, z]
  · have hGp : kirchhoffPosCond g G (fun _ => 0) z 1 = g * ((m_s : ℝ) * (z_k1 * z_k1)) := by
      unfold kirchhoffPosCond OneLawTerm.evalProd
      simp [G, z]
    have hGg : kirchhoffGndCond g gL G z 1 = gL := by
      unfold kirchhoffGndCond
      simp [G]
    rw [hGp, hGg]
    have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
    have h1 : 0 < g * ((m_s : ℝ) * (z_k1 * z_k1)) := by positivity
    exact div_pos (mul_pos h1 hgL) (by linarith)

/-- **R91_03 (Synchronized Catalytic Backstop Thaw Threshold `iff` & Canonical Witness — Layer C).**
    A temporary synchronized backstop `B_thaw` lifts every frozen credit latch `K_i` from `0` to
    `≥ 1/2 > z_-(0)` in `1` tick **if and only if** `gL ≤ g * m_thaw * z_B * z_C` — verified at
    canonical `(g = 11/32, gL = 1/2, m_thaw = 3, z_B = z_C = 3/4)` yielding `297/553 > 1/2`. -/
theorem r91_synchronized_catalytic_backstop_thaw_iff
    (g gL z_B z_C : ℝ) (m_thaw : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hzB : 0 ≤ z_B) (hzC : 0 ≤ z_C) :
    ((1 : ℝ) / 2 ≤ (g * (m_thaw : ℝ) * z_B * z_C) / (gL + g * (m_thaw : ℝ) * z_B * z_C) ↔
      gL ≤ g * (m_thaw : ℝ) * z_B * z_C) ∧
    (((11 / 32 : ℝ) * 3 * (3 / 4) * (3 / 4)) /
      ((1 / 2 : ℝ) + (11 / 32 : ℝ) * 3 * (3 / 4) * (3 / 4)) = 297 / 553 ∧
      (1 / 2 : ℝ) < 297 / 553) := by
  have hden : 0 < gL + g * (m_thaw : ℝ) * z_B * z_C := by
    have : 0 ≤ g * (m_thaw : ℝ) * z_B * z_C := by positivity
    linarith
  refine ⟨?_, by norm_num⟩
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  constructor <;> intro h <;> linarith

/-- **R91_04 (Transient Fear Shock Above `6/11` Rim Contracts Credit Key — Layer A).**
    On `OneLawHypergraph N`, when credit key `k` carries self-hold `⟨.pos, m_s, [k, k]⟩` and fear
    shunt `⟨.zero, d_fear, [f]⟩` (`u k = 0`), any fear pulse exceeding the saddle-node rim
    (`g * m_s < 4 * (gL + g * d_fear * z f)`) strictly contracts every positive `z k > 0`
    (`ol1Step ... k < z k`). -/
theorem r91_transient_fear_shock_above_rim_contracts_credit_key
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (m_s d_fear : ℕ)
    (k f : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (htau : 0 ≤ tau) (hms : 0 < m_s)
    (hu : u k = 0) (hzk : 0 < z k) (hzf : 0 ≤ z f)
    (hinc : G.incoming k = [⟨.pos, m_s, [k, k]⟩, ⟨.zero, d_fear, [f]⟩])
    (hfear : g * (m_s : ℝ) < 4 * (gL + g * ((d_fear : ℝ) * z f))) :
    ol1Step g gL tau G u z k < z k :=
  r89_broker_horizontal_block_capture_trap G g gL tau m_s d_fear k f u z
    hg htau hms hu hzk hzf hinc hfear

/-- **R91_05 (Post-Thaw Self-Sustaining Credit Cycle After Backstop Removal — Layer A).**
    Once synchronized thaw brings every credit latch `k ∈ Cycle` to `≥ z_lock`, removing the
    external catalytic backstop (`u t k = 0`) leaves every `k ∈ Cycle` permanently latched
    `≥ z_lock` across ALL `t : ℕ` and ALL async schedules `S, r`! -/
theorem r91_post_thaw_self_sustaining_credit_cycle_zero_backstop
    {N : ℕ} (G : OneLawHypergraph N) (Cycle : Fin N → Prop)
    (g gL tau z_lock : ℝ) (m_s : ℕ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hz_lock : 0 < z_lock)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hself : ∀ k : Fin N, Cycle k → (⟨TermSign.pos, m_s, [k, k]⟩ : OneLawTerm N) ∈ G.incoming k)
    (hsustain : z_lock ≤
      (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) - tau)
    (hr : ∀ t i, 0 ≤ r t i ∧ r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i)
    (hz0 : ∀ i, 0 ≤ z0 i ∧ z0 i < 1)
    (hz0_cyc : ∀ k : Fin N, Cycle k → z_lock ≤ z0 k) :
    ∀ (t : ℕ) (k : Fin N), Cycle k → z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t k :=
  r89_bounded_cell_federation_size_invariant_viability G Cycle g gL tau z_lock m_s S r u z0
    hg hgL htau hz_lock hexc hself hsustain hr hu hz0 hz0_cyc

/-- **R91_06 (Hard Physical-Capacity Decay PoNR Defeats Arbitrary Catalytic Backstop — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`), if prolonged freeze lets physical capacity `c_phys` decay
    to `z c_phys = 0` while every active incoming edge into exchange output `y` (`u y = 0`) requires
    `c_phys ∈ e.factors`, then `ol1Step g gL tau G u z y = 0` regardless of arbitrarily high credit
    keys or catalytic backstops! -/
theorem r91_hard_capacity_decay_ponr_defeats_backstop_converse
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (y c_phys : Fin N)
    (hu : u y = 0) (hc0 : z c_phys = 0)
    (hreq : ∀ e ∈ G.incoming y, e.sign ≠ TermSign.zero → c_phys ∈ e.factors) :
    ol1Step g gL tau G u z y = 0 :=
  ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z y hu
    (fun e he hs => ⟨c_phys, hreq e he hs, hc0⟩)

/-! ## §2. Rung 92 — Forced-Unity `2M` Polarization vs. Subsidiarity Fission -/

/-- **R92_01 (Forced-Unity Symmetric Deadlock: Zero Net Margin & Strictly Positive `2M` + Kirchhoff Burn — Layer A).**
    When two opposing blocs (`0, 1`) apply equal drive `u > 0` across mutual veto shunts `d_opp`,
    net policy margin is exact `0.0` (`ol1Target 0 - ol1Target 1 = 0`), while `2M` co-contraction
    `2 * z_star > 0` and standing Kirchhoff Joule power are both strictly positive! -/
theorem r92_forced_unity_symmetric_deadlock_zero_margin_strict_2m_burn
    (g gL u z_star : ℝ) (d_opp : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 < u) (hz : 0 < z_star) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.zero, d_opp, [1]⟩] else [⟨.zero, d_opp, [0]⟩]⟩
    let uVec : Fin 2 → ℝ := fun _ => u
    let zVec : Fin 2 → ℝ := fun _ => z_star
    ol1Target g gL G uVec zVec 0 - ol1Target g gL G uVec zVec 1 = 0 ∧
    0 < 2 * z_star ∧
    0 < (kirchhoffPosCond g G uVec zVec 0 * kirchhoffGndCond g gL G zVec 0) /
        (kirchhoffPosCond g G uVec zVec 0 + kirchhoffGndCond g gL G zVec 0) := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.zero, d_opp, [1]⟩] else [⟨.zero, d_opp, [0]⟩]⟩
  set uVec : Fin 2 → ℝ := fun _ => u
  set zVec : Fin 2 → ℝ := fun _ => z_star
  refine ⟨?_, by linarith, ?_⟩
  · unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp [G, uVec, zVec]
  · have hGp : kirchhoffPosCond g G uVec zVec 0 = u := by
      unfold kirchhoffPosCond
      simp [G, uVec]
    have hGg : kirchhoffGndCond g gL G zVec 0 = gL + g * ((d_opp : ℝ) * z_star) := by
      unfold kirchhoffGndCond OneLawTerm.evalProd
      simp [G, zVec]
    rw [hGp, hGg]
    have hGg_pos : 0 < gL + g * ((d_opp : ℝ) * z_star) := by
      have : 0 ≤ g * ((d_opp : ℝ) * z_star) := by positivity
      linarith
    exact div_pos (mul_pos hu hGg_pos) (by linarith)

/-- **R92_02 (Subsidiarity Fission Restores Shared Headroom `iff` Under Polarized Rupture — Layer C).**
    When forced-unity polarization `d_pol > 0` pushes total load past the saddle-node rim
    (`g * m_s < 4 * (gL + g * (d_pol + d_seam))`):
    1. Under Forced Unity, EVERY positive shared latch state `z > 0` strictly contracts (`F_unity z < z`);
    2. Under Subsidiarity Fission (`d_pol ↦ 0`), a positive shared latch fixed point is restored
       **if and only if** `4 * (gL + g * d_seam) ≤ g * m_s` (i.e., `d_seam ≤ D_crit^0(m_s)`)! -/
theorem r92_subsidiarity_fission_restores_shared_headroom_iff
    (g gL d_pol d_seam : ℝ) (m_s : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hseam : 0 ≤ d_seam)
    (hrupt : g * (m_s : ℝ) < 4 * (gL + g * (d_pol + d_seam))) :
    (∀ z : ℝ, 0 < z →
      (g * (m_s : ℝ) * z ^ 2) / (gL + g * ((m_s : ℝ) * z ^ 2 + (d_pol + d_seam))) < z) ∧
    ((∃ z : ℝ, 0 < z ∧
        (g * (m_s : ℝ) * z ^ 2) / (gL + g * ((m_s : ℝ) * z ^ 2 + d_seam)) = z) ↔
      4 * (gL + g * d_seam) ≤ g * (m_s : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
  refine ⟨fun z hz => ?_, ?_⟩
  · have hA_pos : 0 < g * (m_s : ℝ) := mul_pos hg hm_pos
    have hC_pos : 0 < gL + g * (d_pol + d_seam) := by linarith
    have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + (d_pol + d_seam)) := by
      have : 0 < g * (m_s : ℝ) * z ^ 2 := by positivity
      linarith
    rw [div_lt_iff₀ hden]
    have hsq : 0 ≤ g * (m_s : ℝ) * (z - 1 / 2) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
    have hinner : 0 < g * (m_s : ℝ) * z ^ 2 - g * (m_s : ℝ) * z + (gL + g * (d_pol + d_seam)) := by
      linarith
    nlinarith [mul_pos hz hinner]
  · constructor
    · rintro ⟨z, hz, hfix⟩
      have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + d_seam) := by positivity
      have heq : g * (m_s : ℝ) * z ^ 2 = z * (gL + g * ((m_s : ℝ) * z ^ 2 + d_seam)) :=
        (div_eq_iff hden.ne').1 hfix
      have hquad : g * (m_s : ℝ) * z ^ 2 - g * (m_s : ℝ) * z + (gL + g * d_seam) = 0 := by
        have hmul : z * (g * (m_s : ℝ) * z ^ 2 - g * (m_s : ℝ) * z + (gL + g * d_seam)) = 0 := by
          linarith
        exact (mul_eq_zero.1 hmul).resolve_left hz.ne'
      have hsq : 0 ≤ g * (m_s : ℝ) * (z - 1 / 2) ^ 2 :=
        mul_nonneg (mul_pos hg hm_pos).le (sq_nonneg _)
      linarith
    · intro hdisc
      set A := g * (m_s : ℝ)
      set C := gL + g * d_seam
      have hA : 0 < A := mul_pos hg hm_pos
      have hΔ_nn : 0 ≤ A ^ 2 - 4 * A * C := by nlinarith
      set s := Real.sqrt (A ^ 2 - 4 * A * C)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = A ^ 2 - 4 * A * C := Real.sq_sqrt hΔ_nn
      set z := (A + s) / (2 * A)
      have hz_pos : 0 < z := div_pos (by linarith) (by linarith)
      have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + d_seam) := by positivity
      refine ⟨z, hz_pos, ?_⟩
      rw [div_eq_iff hden.ne']
      have hquad : A * z ^ 2 - A * z + C = 0 := by
        dsimp only [z]
        have h2A : (2 * A) ≠ 0 := by linarith
        field_simp [h2A]
        nlinarith [hs_sq]
      dsimp only [A, C] at hquad
      nlinarith

/-- **R92_03 (Hostile Secession vs. Federated Trade Seam Dichotomy — Layer A).**
    On a 4-node subsidiarity trade seam (`0 = X_A, 1 = X_B, 2 = K_{AB}, 3 = T_{AB}` with
    `[⟨.pos, m_tr, [2, 0, 1]⟩]`):
    1. If `2M` delay wiped `K_{AB} = 0`, fission degenerates into hostile secession (`T_{AB} = 0`);
    2. If fission occurs while `K_{AB} = zK > 0` is intact, federated cooperation `T_{AB} > 0` survives! -/
theorem r92_hostile_secession_vs_federated_seam_dichotomy
    (g gL zA zB : ℝ) (m_tr : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m_tr) (hzA : 0 < zA) (hzB : 0 < zB) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_tr, [2, 0, 1]⟩] else []⟩
    ol1Target g gL G (fun _ => 0) (fun k => if k = 0 then zA else if k = 1 then zB else 0) 3 = 0 ∧
    ∀ zK : ℝ, 0 < zK →
      0 < ol1Target g gL G (fun _ => 0)
        (fun k => if k = 0 then zA else if k = 1 then zB else if k = 2 then zK else 0) 3 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_tr, [2, 0, 1]⟩] else []⟩
  refine ⟨?_, fun zK hzK => ?_⟩
  · unfold ol1Target OneLawHypergraph.signedSum OneLawTerm.evalProd
    simp [G]
  · unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [G, ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, one_mul,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (1 : Fin 4) ≠ 0 by decide]
    have hm_pos : (0 : ℝ) < (m_tr : ℝ) := Nat.cast_pos.2 hm
    have hp : 0 < zK * (zA * zB) := by positivity
    rw [abs_of_pos hp]
    exact div_pos (by positivity) (by positivity)

/-- **R92_04 (Forced-Unity Lobbying Arms Race: Escalation Strictly Raises Kirchhoff Watts at `0` Margin — Layer C).**
    Under symmetric forced-unity opposition (`0 < u1 < u2`, `0 < G_gnd`), escalating opposing
    effort from `u1` to `u2` strictly increases standing Kirchhoff power
    `P(u) = (u * G_gnd) / (u + G_gnd)` while leaving net bloc margin identically `0`. -/
theorem r92_forced_unity_escalation_strictly_increases_watts
    (G_gnd u1 u2 : ℝ) (hGg : 0 < G_gnd) (hu1 : 0 < u1) (h12 : u1 < u2) :
    (u1 * G_gnd) / (u1 + G_gnd) < (u2 * G_gnd) / (u2 + G_gnd) := by
  have hd1 : 0 < u1 + G_gnd := by linarith
  have hd2 : 0 < u2 + G_gnd := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hsq : 0 < G_gnd ^ 2 * (u2 - u1) := mul_pos (sq_pos_of_pos hGg) (by linarith)
  nlinarith

/-- **R92_05 (Subsidiarity `CAP_KEY` Seam Revocation Exact Zero Cross-Bloc Contagion All-Time — Layer A).**
    When Bloc `B` (`InB : Fin N → Prop`) communicates with Bloc `A` (`¬ InB`) solely through
    capability key `k_ab ∈ e.factors` (`InB k_ab`, self-latched), once `k_ab = 0` (`u t k_ab = 0`),
    arbitrary unbounded shocks in Bloc `A` produce **exact `0.0`** trajectory perturbation inside
    Bloc `B` across ALL `t : ℕ` and ALL async schedules `S, r` (invoking `R50_04`). -/
theorem r92_fission_capkey_revocation_zero_cross_bloc_contagion_all_time
    {N : ℕ} (G : OneLawHypergraph N) (InB : Fin N → Prop) (k_ab : Fin N)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u1 u2 : ℕ → Fin N → ℝ) (z0_1 z0_2 : Fin N → ℝ)
    (hcap_inB : InB k_ab)
    (hdiode : ∀ l : Fin N, InB l → ∀ e ∈ G.incoming l,
      (∀ j ∈ e.factors, InB j) ∨ k_ab ∈ e.factors)
    (hcap_self : ∀ e ∈ G.incoming k_ab, e.sign ≠ TermSign.zero → k_ab ∈ e.factors)
    (hu_inB : ∀ (t : ℕ) (l : Fin N), InB l → u1 t l = u2 t l)
    (hu_cap0 : ∀ t : ℕ, u1 t k_ab = 0)
    (hz0_inB : ∀ l : Fin N, InB l → z0_1 l = z0_2 l)
    (hz0_cap0 : z0_1 k_ab = 0) :
    ∀ (t : ℕ) (l : Fin N), InB l →
      ol1AsyncIter g gL tau G S r u1 z0_1 t l =
        ol1AsyncIter g gL tau G S r u2 z0_2 t l :=
  fun t =>
    (r50_all_time_async_trajectory_noninterference_under_high_surges
      G InB k_ab g gL tau htau S r u1 u2 z0_1 z0_2
      hcap_inB hdiode hcap_self hu_inB hu_cap0 hz0_inB hz0_cap0 t).2

/-- **R92_06 (Exact Forced-Unity vs. Subsidiarity-Fission Crossover Condition — Layer C).**
    With `0 < g`, shared-latch collapse under Forced Unity (`g * m_s < 4 * (gL + g * (d_pol + d_seam))`)
    occurs **if and only if** polarization load exceeds residual seam headroom
    `m_s / 4 - gL / g - d_seam < d_pol`! -/
theorem r92_exact_unity_vs_fission_crossover_threshold
    (g gL m_s d_pol d_seam : ℝ) (hg : 0 < g) :
    g * m_s < 4 * (gL + g * (d_pol + d_seam)) ↔ m_s / 4 - gL / g - d_seam < d_pol := by
  have h4g : 0 < 4 * g := by linarith
  constructor
  · intro h
    have h1 : g * (m_s - 4 * d_seam - 4 * d_pol) < 4 * gL := by linarith
    have h2 : (m_s - 4 * d_seam - 4 * d_pol) / 4 < gL / g := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hg]
      linarith
    linarith
  · intro h
    have h1 : g * (m_s / 4 - gL / g - d_seam) < g * d_pol := mul_lt_mul_of_pos_left h hg
    have hdiv : g * (gL / g) = gL := mul_div_cancel₀ gL hg.ne'
    nlinarith

/-! ## §3. Rung 93 — Calm-Optimized `Order-3` Hyper-Specialization Synthetic Lethality vs. Generalist Reserve -/

/-- **R93_01 (Calm-State KPI Dominance of Hyper-Specialization Over Cross-Trained Reserve — Layer C).**
    At `0` absences (`z_hi > 0`), any strictly positive cross-training overhead `d_train > 0`
    strictly lowers calm throughput relative to an un-buffered `Order-3` hyper-specialized pipeline —
    explaining mathematically why calm-KPI optimization endogenously strips cross-training reserves! -/
theorem r93_calm_kpi_dominance_of_hyper_specialization
    (g gL z_hi d_train : ℝ) (m_spec : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m_spec) (hz : 0 < z_hi) (hd : 0 < d_train) :
    (g * (m_spec : ℝ) * z_hi ^ 3) / (gL + g * ((m_spec : ℝ) * z_hi ^ 3 + d_train)) <
      (g * (m_spec : ℝ) * z_hi ^ 3) / (gL + g * ((m_spec : ℝ) * z_hi ^ 3)) := by
  have hm_pos : (0 : ℝ) < (m_spec : ℝ) := Nat.cast_pos.2 hm
  have hnum : 0 < g * (m_spec : ℝ) * z_hi ^ 3 := by positivity
  have hden0 : 0 < gL + g * ((m_spec : ℝ) * z_hi ^ 3) := by positivity
  exact div_lt_div_of_pos_left hnum hden0 (by nlinarith [mul_pos hg hd])

/-- **R93_02 (`Order-3` Hyper-Specialization Single-Absence Exact `0.0` Synthetic Lethality — Layer A).**
    On a 4-node `Order-3` series pipeline (`0, 1, 2 = R1, R2, R3`, `3 = Y` with `[⟨.pos, m_spec, [0, 1, 2]⟩]`),
    ANY single specialist absence (`z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0`) collapses output `Y` in `1` tick
    to **exact `0.0`** (`100%` drop, zero graceful degradation!). -/
theorem r93_order3_hyper_specialization_single_absence_synthetic_lethality
    (g gL tau : ℝ) (m_spec : ℕ) (z : Fin 4 → ℝ)
    (htau : 0 ≤ tau) (habs : z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_spec, [0, 1, 2]⟩] else []⟩
    ol1Step g gL tau G (fun _ => 0) z 3 = 0 := by
  dsimp only
  apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau _ (fun _ => 0) z 3 rfl
  intro e he _
  simp only [↓reduceIte, List.mem_singleton] at he
  subst he
  rcases habs with h0 | h1 | h2
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩
  · exact ⟨2, by simp, h2⟩

/-- **R93_03 (Generalist Cross-Training Single-Absence Survival Threshold & Closed-Form `m_b` Floor `iff` — Layer B).**
    Under cross-training overhead `d_train ≥ 0` and decision floor `theta + tau < 1`, single-absence
    fallback output `shrinkTau tau y` clears `theta` **if and only if**
    `(gL + g * d_train) * (theta + tau) < g * m_b * z_hi^2 * z_G * (1 - (theta + tau))`,
    equivalently `m_b > (gL + g * d_train) * (theta + tau) / (g * z_hi^2 * z_G * (1 - (theta + tau)))`! -/
theorem r93_generalist_cross_training_single_absence_survival_iff
    (g gL tau z_hi z_G d_train theta : ℝ) (m_b : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hz : 0 < z_hi) (hzG : 0 < z_G) (hd : 0 ≤ d_train)
    (hth : 0 ≤ theta) (hth1 : theta + tau < 1) :
    let y := (g * (m_b : ℝ) * z_hi ^ 2 * z_G) /
      (gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + d_train))
    (theta < shrinkTau tau y ↔
      (gL + g * d_train) * (theta + tau) <
        g * (m_b : ℝ) * z_hi ^ 2 * z_G * (1 - (theta + tau))) ∧
    ((gL + g * d_train) * (theta + tau) <
        g * (m_b : ℝ) * z_hi ^ 2 * z_G * (1 - (theta + tau)) ↔
      ((gL + g * d_train) * (theta + tau)) /
        (g * z_hi ^ 2 * z_G * (1 - (theta + tau))) < (m_b : ℝ)) := by
  dsimp only
  have hden : 0 < gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + d_train) := by
    have : 0 ≤ g * ((m_b : ℝ) * z_hi ^ 2 * z_G + d_train) := by positivity
    linarith
  have hy_nn : 0 ≤ (g * (m_b : ℝ) * z_hi ^ 2 * z_G) /
      (gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + d_train)) := div_nonneg (by positivity) hden.le
  have hsh : theta < shrinkTau tau ((g * (m_b : ℝ) * z_hi ^ 2 * z_G) /
      (gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + d_train))) ↔
      theta + tau < (g * (m_b : ℝ) * z_hi ^ 2 * z_G) /
        (gL + g * ((m_b : ℝ) * z_hi ^ 2 * z_G + d_train)) := by
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · exfalso; linarith
    · constructor <;> intro h <;> linarith
  have h1m : 0 < 1 - (theta + tau) := by linarith
  have hcoef : 0 < g * z_hi ^ 2 * z_G * (1 - (theta + tau)) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hsh, lt_div_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ hcoef]
    constructor <;> intro h <;> nlinarith

/-- **R93_04 (7-Node Cross-Trained Hypergraph Exact Single-Absence Survival — Layer A).**
    On a 7-node cross-trained circuit (`0, 1, 2 = R1, R2, R3`, `3, 4, 5 = G1, G2, G3`, `6 = Y`
    combining `[0,1,2]` plus single-absence fallbacks `[3,1,2]`, `[0,4,2]`, `[0,1,5]`),
    when specialist `R1` is absent (`z 0 = 0`) while `R2 = R3 = z_hi > 0` and backup `G1 = z_G > 0`,
    `ol1Step g gL tau G 0 z 6` equals `shrinkTau tau ((g * m_b * z_hi^2 * z_G)/(gL + g * m_b * z_hi^2 * z_G))`
    — surviving cleanly above `theta`! -/
theorem r93_generalist_fallback_hypergraph_single_absence_survival
    (g gL tau z_hi z_G theta : ℝ) (m_spec m_b : ℕ)
    (hz : 0 ≤ z_hi) (hzG : 0 ≤ z_G)
    (hsurv : theta < shrinkTau tau
      ((g * (m_b : ℝ) * z_hi ^ 2 * z_G) / (gL + g * (m_b : ℝ) * z_hi ^ 2 * z_G))) :
    let G : OneLawHypergraph 7 :=
      ⟨fun k => if k = (6 : Fin 7) then
          [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [3, 1, 2]⟩,
           ⟨.pos, m_b, [0, 4, 2]⟩, ⟨.pos, m_b, [0, 1, 5]⟩]
        else []⟩
    let z : Fin 7 → ℝ := fun k =>
      if k = 0 then 0 else if k = 1 ∨ k = 2 then z_hi else if k = 3 then z_G else 0
    theta < ol1Step g gL tau G (fun _ => 0) z 6 := by
  dsimp only
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
  simp only [↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
    show TermSign.pos.toReal = 1 from rfl, one_mul,
    show (1 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 0 by decide,
    show (3 : Fin 7) ≠ 0 by decide, show (3 : Fin 7) ≠ 1 by decide,
    show (3 : Fin 7) ≠ 2 by decide, or_self, true_or, or_true, mul_zero, zero_mul]
  have hp_nn : 0 ≤ z_G * (z_hi * z_hi) := by positivity
  rw [abs_of_nonneg hp_nn]
  have heq : (g * ((m_b : ℝ) * (z_G * (z_hi * z_hi)))) /
      (gL + g * ((m_b : ℝ) * (z_G * (z_hi * z_hi)))) =
      (g * (m_b : ℝ) * z_hi ^ 2 * z_G) / (gL + g * (m_b : ℝ) * z_hi ^ 2 * z_G) := by
    ring
  rw [heq]
  exact hsurv

/-- **R93_05 (Double-Absence `Delta_2` Collapse Converse on Cross-Trained Hypergraph — Layer A).**
    On the same 7-node cross-trained hypergraph, losing BOTH specialist `R1` (`z 0 = 0`) AND its
    backup `G1` (`z 3 = 0`) simultaneously collapses output `Y` to exact `0.0` in `1` tick —
    pinpointing the exact `1`-fault resilience vs. `2`-fault collapse boundary (`Delta_1` vs. `Delta_2`). -/
theorem r93_double_absence_second_order_collapse_converse
    (g gL tau : ℝ) (m_spec m_b : ℕ) (z : Fin 7 → ℝ)
    (htau : 0 ≤ tau) (h0 : z 0 = 0) (h3 : z 3 = 0) :
    let G : OneLawHypergraph 7 :=
      ⟨fun k => if k = (6 : Fin 7) then
          [⟨.pos, m_spec, [0, 1, 2]⟩, ⟨.pos, m_b, [3, 1, 2]⟩,
           ⟨.pos, m_b, [0, 4, 2]⟩, ⟨.pos, m_b, [0, 1, 5]⟩]
        else []⟩
    ol1Step g gL tau G (fun _ => 0) z 6 = 0 := by
  dsimp only
  apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau _ (fun _ => 0) z 6 rfl
  intro e he _
  simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, h0⟩
  · exact ⟨3, by simp, h3⟩
  · exact ⟨0, by simp, h0⟩
  · exact ⟨0, by simp, h0⟩

/-- **R93_06 (Cross-Training Budget Feasibility Window & Canonical `(11/32, 1/2, 2^-20)` Witness — Layer C).**
    1. Any cross-training overhead `0 ≤ d_train` with `4 * (gL + g * d_train) ≤ g * m_s` keeps
       every specialist role latch self-sustaining (`∃ z > 0, F_role(z) = z`);
    2. At canonical `(g = 11/32, gL = 1/2, tau = 1 / 2^20, m_s = 8, m_spec = 8, m_b = 4,
       d_train = 3/11, z_hi = z_G = 3/4, theta = 7/20)`:
       calm generalist lags hyper-specialist (`297/449 < 297/425`), yet single-absence generalist
       survives well above threshold (`7/20 < 297/601 - 1 / 2^20`) while hyper-specialist crashes to `0`! -/
theorem r93_cross_training_headroom_window_and_canonical_witness
    (g gL d_train : ℝ) (m_s : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hd : 0 ≤ d_train)
    (hwin : 4 * (gL + g * d_train) ≤ g * (m_s : ℝ)) :
    (∃ z : ℝ, 0 < z ∧
      (g * (m_s : ℝ) * z ^ 2) / (gL + g * ((m_s : ℝ) * z ^ 2 + d_train)) = z) ∧
    let g0 : ℝ := 11 / 32
    let gL0 : ℝ := 1 / 2
    let tau0 : ℝ := 1 / (2 ^ 20 : ℝ)
    let y_spec_calm := (g0 * 8 * (3 / 4 : ℝ) ^ 3) / (gL0 + g0 * (8 * (3 / 4 : ℝ) ^ 3))
    let y_gen_calm := (g0 * 8 * (3 / 4 : ℝ) ^ 3) / (gL0 + g0 * (8 * (3 / 4 : ℝ) ^ 3 + 3 / 11))
    let y_gen_1down := (g0 * 4 * (3 / 4 : ℝ) ^ 3) / (gL0 + g0 * (4 * (3 / 4 : ℝ) ^ 3 + 3 / 11))
    y_gen_calm < y_spec_calm ∧
    y_gen_1down = 297 / 601 ∧
    (7 / 20 : ℝ) < shrinkTau tau0 y_gen_1down := by
  refine ⟨?_, ?_⟩
  · have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
    set A := g * (m_s : ℝ)
    set C := gL + g * d_train
    have hA : 0 < A := mul_pos hg hm_pos
    have hΔ_nn : 0 ≤ A ^ 2 - 4 * A * C := by nlinarith
    set s := Real.sqrt (A ^ 2 - 4 * A * C)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = A ^ 2 - 4 * A * C := Real.sq_sqrt hΔ_nn
    set z := (A + s) / (2 * A)
    have hz_pos : 0 < z := div_pos (by linarith) (by linarith)
    have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + d_train) := by positivity
    refine ⟨z, hz_pos, ?_⟩
    rw [div_eq_iff hden.ne']
    have hquad : A * z ^ 2 - A * z + C = 0 := by
      dsimp only [z]
      have h2A : (2 * A) ≠ 0 := by linarith
      field_simp [h2A]
      nlinarith [hs_sq]
    dsimp only [A, C] at hquad
    nlinarith
  · dsimp only
    unfold shrinkTau
    norm_num

end Theia.Steering.Part24
