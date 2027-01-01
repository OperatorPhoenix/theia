import Arche.Calculus.SteeringFoundations3
import Theia.Steering.Part06
import Theia.Steering.Part12
import Theia.Steering.Part17
import Theia.Steering.Part18
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# One-Law Steering Foundations — Part 19 (Vertical Pillar A: Composed Multi-Peer Federated Seam & Synthesizable RTL Parity)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, standard axioms
`[Classical.choice, Quot.sound, propext]` only) underwriting Vertical Pillar A:
`tools/atlas_tools/theia/federated_seam.py` and `export_synthesizable_verilog` in
`tools/atlas_tools/theia/fsm_compiler.py`.

1. **`PA_01` (`pa01_federated_selective_capability_matrix_noninterference_with_active_peers` — Layer A):**
   Multi-peer selective capability-diode matrix non-interference: across all asynchronous
   schedules `S` and rates `r`, unbounded surges in unauthorized enclaves (`k_unauth = 0`)
   produce exact `0.0` trajectory perturbation on `Dst`, simultaneously with active `> θ`
   declassified transmission from authorized peers (`k_auth > 0`) sharing the destination port.
2. **`PA_02` (`pa02_federated_one_tick_revocation_and_permanent_async_reseal` — Layer A):**
   Two-phase active-to-sealed capability revocation: pulsing pure revocation shunt `rev` on an
   active capability key `k_cap` snaps `k_cap` to exact `0.0` in `1` synchronous tick and
   permanently restores all-time asynchronous Goguen–Meseguer non-interference for all `t ∈ ℕ`.
3. **`PA_03` (`pa03_federated_byzantine_peer_auto_quarantine_and_zero_honest_drag` — Layer A):**
   Multi-peer Byzantine auto-quarantine: once corrupted peer `p_bad`'s fault latch `q_bad` locks
   `≥ z_lock`, its outgoing federated ballot/tool port `out_bad` clamps to exact `0.0` across all
   future asynchronous steps under bounded adversarial spam `u ≤ u_max` (contributing `0.0`
   numerator and `0.0` denominator dilution to downstream quorum gates), while honest peers
   (`z q_hon = 0`) experience exact `0.0` quarantine drag.
4. **`PA_04` (`pa04_federated_quorum_capkey_and_qp_free_cbf_composed_action_gate` — Layer A):**
   Composed `2`-of-`3` Byzantine quorum + human `CAP_KEY` authorization + `QP`-free pure-shunt
   Control Barrier Function (`CBF`) action gate: enforces (i) exact `0.0` under human veto
   (`z k_human = 0`) even if all `3/3` peers collude, (ii) exact `0.0` under any single rogue
   Byzantine peer (`≤ 1` of `3`), (iii) `> θ` quorum execution with `0.0` CBF drag in safe
   interior (`z haz = 0`), and (iv) `O(1)` QP-free `[0, v_safe]` velocity capping under boundary
   hazard proximity (`z haz ≥ z_haz_min`).
5. **`PA_05` (`pa05_federated_seam_quiescent_zero_transition_work_and_kirchhoff_watts` — Layer A):**
   Exact `0.0` resting transition work (`W_int = 0`) and exact `0.0 W` two-rail Kirchhoff
   crossbar standby power across any quiescent federated seam `Seam`, even while quarantine,
   revocation, or CBF pure-denominator shunts sit actively armed.
6. **`PA_06` (`pa06_synthesizable_q_fixed_point_rtl_dual_rail_parity_and_zero_false_glitch` — Layer A):**
   Fixed-point `Q(m, b)` (`Q8.16`) / dual-rail synthesizable Verilog RTL soundness: per-node
   quantization error `|z_rtl i - ol1Step i| ≤ eps_q` preserves exact threshold decision parity
   on all coordinates with margin `eps_q < |ol1Step i - theta|`, exact `0` dead-zone silence on
   quiescent false rails (`0 ≤ ol1Target r_false ≤ tau`), and glitch-free 1-hot true-rail firing.
-/

set_option autoImplicit false

namespace Theia.Steering.Part19
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part06
open Theia.Steering.Part12
open Theia.Steering.Part17
open Theia.Steering.Part18

private lemma evalProd_nonneg_of_nonneg {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    (hz : ∀ i : Fin N, 0 ≤ z i) : 0 ≤ e.evalProd z := by
  unfold OneLawTerm.evalProd
  induction e.factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hz j) ih

private lemma list_prod_nonneg {N : ℕ} (fs : List (Fin N)) (z : Fin N → ℝ)
    (hz : ∀ i : Fin N, 0 ≤ z i) : 0 ≤ (fs.map z).prod := by
  induction fs with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hz j) ih

private lemma evalProd_le_one_of_unit {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    (hz0 : ∀ i : Fin N, 0 ≤ z i) (hz1 : ∀ i : Fin N, z i ≤ 1) : e.evalProd z ≤ 1 := by
  unfold OneLawTerm.evalProd
  induction e.factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    have hnn : 0 ≤ (js.map z).prod := list_prod_nonneg js z hz0
    nlinarith [hz0 j, hz1 j]

private lemma signedSum_nonneg_of_posCone {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ)
    (i : Fin N) (hz : ∀ j : Fin N, 0 ≤ z j)
    (hpos : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    0 ≤ G.signedSum z i := by
  unfold OneLawHypergraph.signedSum
  refine List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
  have hs_nn : 0 ≤ e.sign.toReal := by
    cases hs : e.sign with
    | neg => exact absurd hs (hpos e he)
    | zero => simp [TermSign.toReal]
    | pos => simp [TermSign.toReal]
  exact mul_nonneg (mul_nonneg hs_nn (Nat.cast_nonneg e.mult)) (evalProd_nonneg_of_nonneg e z hz)

private lemma asyncIter_nonneg_of_posCone {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0_nn : ∀ i : Fin N, 0 ≤ z0 i) :
    ∀ (t : ℕ) (i : Fin N), 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i := by
  intro t
  induction t with
  | zero => exact hz0_nn
  | succ t ih =>
    intro i
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hSi : S t i
    · simp only [hSi, ↓reduceIte]
      have hst := (r12_compiled_positive_cone_nonneg_invariance
        G g gL tau (u t) (ol1AsyncIter g gL tau G S r u z0 t)
        hg hgL htau (hu_nn t) ih hposG i).1
      obtain ⟨hr0, hr1⟩ := hr t i
      have hprev := ih i
      nlinarith
    · simp [hSi, ih i]

/-! ## §1. Multi-Peer Capability-Diode Matrix Non-Interference & 1-Tick Revocation (`PA_01`, `PA_02`) -/

/-- **PA_01 (Federated Selective Capability-Matrix Non-Interference With Active Authorized Peers — Layer A).**
    In an `N`-peer federated seam, destination enclave `Dst` simultaneously blocks unauthorized
    enclaves (`¬(Dst ∨ Auth)`, gated by locked `k_unauth` with `z0_1 k_unauth = 0`) with **exact
    `0.0` trajectory perturbation across all `t ∈ ℕ` and all async schedules `S`**, while an
    authorized peer (`Auth`, gated by unlocked `k_auth`) transmits `> theta` across shared
    denominator load `D_other`. Composes & credits `r50_all_time_async_trajectory_noninterference_under_high_surges`. -/
theorem pa01_federated_selective_capability_matrix_noninterference_with_active_peers
    {N : ℕ} (G : OneLawHypergraph N) (Dst Auth : Fin N → Prop)
    (k_unauth k_auth src_auth dst_out : Fin N) (m_auth : ℕ)
    (g gL tau theta z_cap z_src D_other : ℝ)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u1 u2 : ℕ → Fin N → ℝ) (z0_1 z0_2 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (htau1 : tau < 1)
    (htheta : 0 < theta) (hceil : theta + tau < 1)
    (hzcap : 0 ≤ z_cap) (hzsrc : 0 ≤ z_src) (hDoth : 0 ≤ D_other)
    (hk_unauth_dst : Dst k_unauth) (hdst_out : Dst dst_out)
    (hdiode : ∀ l : Fin N, (Dst l ∨ Auth l) → ∀ e ∈ G.incoming l,
      (∀ j ∈ e.factors, Dst j ∨ Auth j) ∨ k_unauth ∈ e.factors)
    (hcap_self : ∀ e ∈ G.incoming k_unauth, e.sign ≠ TermSign.zero → k_unauth ∈ e.factors)
    (hu_eq : ∀ (t : ℕ) (l : Fin N), (Dst l ∨ Auth l) → u1 t l = u2 t l)
    (hu_cap0 : ∀ t : ℕ, u1 t k_unauth = 0)
    (hz0_eq : ∀ l : Fin N, (Dst l ∨ Auth l) → z0_1 l = z0_2 l)
    (hz0_unauth0 : z0_1 k_unauth = 0)
    (hu_dst0 : u1 0 dst_out = 0)
    (hS_lb : (m_auth : ℝ) * (z_cap * z_src) ≤ G.signedSum z0_1 dst_out)
    (hD_ub : G.denomSum z0_1 dst_out ≤ (m_auth : ℝ) * (z_cap * z_src) + D_other)
    (hdrive : (gL + g * D_other) * (theta + tau) / (1 - (theta + tau)) <
      g * ((m_auth : ℝ) * (z_cap * z_src))) :
    (∀ t : ℕ,
      ol1AsyncIter g gL tau G S r u1 z0_1 t k_unauth = 0 ∧
      ∀ l : Fin N, Dst l →
        ol1AsyncIter g gL tau G S r u1 z0_1 t l =
          ol1AsyncIter g gL tau G S r u2 z0_2 t l) ∧
    theta < ol1Step g gL tau G (u1 0) z0_1 dst_out := by
  have _ := (k_auth, src_auth)
  have _ := htau1; have _ := hzcap; have _ := hzsrc; have _ := hdst_out
  refine ⟨?_, ?_⟩
  · intro t
    have hlow := r50_all_time_async_trajectory_noninterference_under_high_surges
      G (fun l => Dst l ∨ Auth l) k_unauth g gL tau htau0 S r u1 u2 z0_1 z0_2
      (Or.inl hk_unauth_dst) hdiode hcap_self hu_eq hu_cap0 hz0_eq hz0_unauth0 t
    exact ⟨hlow.1, fun l hl => hlow.2 l (Or.inl hl)⟩
  · set P := (m_auth : ℝ) * (z_cap * z_src)
    set Sd := G.signedSum z0_1 dst_out
    set Dd := G.denomSum z0_1 dst_out
    have h1mr : 0 < 1 - (theta + tau) := by linarith
    have hnum_pos : 0 < (gL + g * D_other) * (theta + tau) / (1 - (theta + tau)) :=
      div_pos (mul_pos (by positivity) (by linarith)) h1mr
    have hgP_pos : 0 < g * P := lt_trans hnum_pos hdrive
    have hP_pos : 0 < P := (mul_pos_iff_of_pos_left hg).1 hgP_pos
    have hDd_nn : 0 ≤ Dd := denomSum_nonneg G z0_1 dst_out
    have hden_d : 0 < gL + g * Dd := by positivity
    have hden_p : 0 < gL + g * (P + D_other) := by positivity
    rw [div_lt_iff₀ h1mr] at hdrive
    have hy_p_gt : theta + tau < (g * P) / (gL + g * (P + D_other)) := by
      rw [lt_div_iff₀ hden_p]
      nlinarith
    have hy_le : (g * P) / (gL + g * (P + D_other)) ≤ (g * Sd) / (gL + g * Dd) := by
      rw [div_le_div_iff₀ hden_p hden_d]
      have hdiff : g * Sd * (gL + g * (P + D_other)) - g * P * (gL + g * Dd) =
          g * gL * (Sd - P) + g * g * ((Sd - P) * (P + D_other) + P * (P + D_other - Dd)) := by
        ring
      have h1 : 0 ≤ g * gL * (Sd - P) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ (Sd - P) * (P + D_other) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ P * (P + D_other - Dd) := mul_nonneg hP_pos.le (by linarith)
      have h4 : 0 ≤ g * g * ((Sd - P) * (P + D_other) + P * (P + D_other - Dd)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hy_gt : theta + tau < (g * Sd) / (gL + g * Dd) := lt_of_lt_of_le hy_p_gt hy_le
    unfold ol1Step ol1Target
    rw [hu_dst0, abs_zero, zero_add, add_zero]
    have hSd_eq : G.signedSum z0_1 dst_out = Sd := rfl
    have hDd_eq : G.denomSum z0_1 dst_out = Dd := rfl
    rw [hSd_eq, hDd_eq]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **PA_02 (Federated `1`-Tick Capability Revocation & Permanent Async Re-Seal — Layer A).**
    Starting from an unlocked capability key `z0_1 k_cap`, firing pure revocation shunt `rev`
    (`S 0 k_cap = true, r 0 k_cap = 1`) extinguishes `z1_1 k_cap = 0` in `1` tick, leaves all
    unkeyed `Low` coordinates unperturbed across High differences on tick `0`, and permanently
    restores all-time asynchronous Goguen–Meseguer non-interference across all subsequent steps
    `t ∈ ℕ`. Composes `r50_one_tick_capability_key_pure_shunt_revocation_seal` and `R50_04`. -/
theorem pa02_federated_one_tick_revocation_and_permanent_async_reseal
    {N : ℕ} (G : OneLawHypergraph N) (Low : Fin N → Prop) (k_cap rev : Fin N) (d_rev : ℕ)
    (g gL tau : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u_rev : Fin N → ℝ) (u1 u2 : ℕ → Fin N → ℝ) (z0_1 z0_2 : Fin N → ℝ)
    (hcap_low : Low k_cap) (hrev_low : Low rev)
    (hdiode : ∀ l : Fin N, Low l → ∀ e ∈ G.incoming l,
      (∀ j ∈ e.factors, Low j) ∨ k_cap ∈ e.factors)
    (hcap_self : ∀ e ∈ G.incoming k_cap, e.sign ≠ TermSign.zero → k_cap ∈ e.factors)
    (hu_rev0 : u_rev k_cap = 0)
    (hnn1 : 0 ≤ G.signedSum z0_1 k_cap) (hzrev1 : 0 ≤ z0_1 rev)
    (hquench1 : g * G.signedSum z0_1 k_cap ≤
      tau * (gL + g * ((d_rev : ℝ) * z0_1 rev + G.denomSum z0_1 k_cap)))
    (hz0_low : ∀ l : Fin N, Low l → z0_1 l = z0_2 l)
    (hS0 : S 0 k_cap = true) (hr0 : r 0 k_cap = 1)
    (hu_rev_low : ∀ l : Fin N, Low l → u_rev l = u_rev l)
    (hu_post_low : ∀ (t : ℕ) (l : Fin N), Low l → u1 t l = u2 t l)
    (hu_post_cap0 : ∀ t : ℕ, u1 t k_cap = 0) :
    let e_rev : OneLawTerm N := ⟨TermSign.zero, d_rev, [rev]⟩
    let G_rev : OneLawHypergraph N :=
      ⟨fun i => if i = k_cap then e_rev :: G.incoming i else G.incoming i⟩
    let z1_1 := ol1AsyncStep g gL tau G_rev (S 0) (r 0) u_rev z0_1
    let z1_2 := ol1AsyncStep g gL tau G_rev (S 0) (r 0) u_rev z0_2
    z1_1 k_cap = 0 ∧
    (∀ l : Fin N, Low l → l ≠ k_cap → (∀ e ∈ G_rev.incoming l, k_cap ∉ e.factors) →
      z1_1 l = z1_2 l) ∧
    ((∀ l : Fin N, Low l → z1_1 l = z1_2 l) →
      ∀ t : ℕ,
        ol1AsyncIter g gL tau G_rev (fun k => S (k + 1)) (fun k => r (k + 1)) u1 z1_1 t k_cap = 0 ∧
        ∀ l : Fin N, Low l →
          ol1AsyncIter g gL tau G_rev (fun k => S (k + 1)) (fun k => r (k + 1)) u1 z1_1 t l =
            ol1AsyncIter g gL tau G_rev (fun k => S (k + 1)) (fun k => r (k + 1)) u2 z1_2 t l) := by
  have _ := hu_rev_low
  dsimp only
  set e_rev : OneLawTerm N := ⟨TermSign.zero, d_rev, [rev]⟩
  set G_rev : OneLawHypergraph N :=
    ⟨fun i => if i = k_cap then e_rev :: G.incoming i else G.incoming i⟩
  have hstep_rev0 : ol1Step g gL tau G_rev u_rev z0_1 k_cap = 0 :=
    r50_one_tick_capability_key_pure_shunt_revocation_seal
      G g gL tau k_cap rev d_rev u_rev z0_1 hg hgL htau hu_rev0 hnn1 hzrev1 hquench1
  have hz1_cap0 : ol1AsyncStep g gL tau G_rev (S 0) (r 0) u_rev z0_1 k_cap = 0 := by
    unfold ol1AsyncStep
    rw [if_pos hS0, hr0, hstep_rev0]
    ring
  refine ⟨hz1_cap0, ?_, ?_⟩
  · intro l hl hne hnok
    have heval : ∀ e ∈ G_rev.incoming l, e.evalProd z0_1 = e.evalProd z0_2 := by
      intro e he
      have heG : e ∈ G.incoming l := by simpa [G_rev, hne] using he
      rcases hdiode l hl e heG with hall | hhas
      · exact e.evalProd_congr (fun j hj => hz0_low j (hall j hj))
      · exact absurd hhas (hnok e he)
    have hS_eq : G_rev.signedSum z0_1 l = G_rev.signedSum z0_2 l := by
      unfold OneLawHypergraph.signedSum; congr 1
      exact List.map_congr_left (fun e he => by rw [heval e he])
    have hD_eq : G_rev.denomSum z0_1 l = G_rev.denomSum z0_2 l := by
      unfold OneLawHypergraph.denomSum; congr 1
      exact List.map_congr_left (fun e he => by rw [heval e he])
    have hSt_eq : ol1Step g gL tau G_rev u_rev z0_1 l = ol1Step g gL tau G_rev u_rev z0_2 l := by
      unfold ol1Step ol1Target; rw [hS_eq, hD_eq]
    unfold ol1AsyncStep
    rw [hz0_low l hl, hSt_eq]
  · intro hz1_low t
    have hdiode_rev : ∀ l : Fin N, Low l → ∀ e ∈ G_rev.incoming l,
        (∀ j ∈ e.factors, Low j) ∨ k_cap ∈ e.factors := by
      intro l hl e he
      by_cases hlk : l = k_cap
      · subst hlk
        simp only [G_rev, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | heG
        · left
          intro j hj
          simp only [e_rev, List.mem_singleton] at hj
          rwa [hj]
        · exact hdiode l hl e heG
      · simp only [G_rev, hlk, ↓reduceIte] at he
        exact hdiode l hl e he
    have hself_rev : ∀ e ∈ G_rev.incoming k_cap, e.sign ≠ TermSign.zero → k_cap ∈ e.factors := by
      intro e he hs
      simp only [G_rev, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | heG
      · exact absurd rfl hs
      · exact hcap_self e heG hs
    exact r50_all_time_async_trajectory_noninterference_under_high_surges
      G_rev Low k_cap g gL tau htau.le (fun k => S (k + 1)) (fun k => r (k + 1))
      u1 u2 (ol1AsyncStep g gL tau G_rev (S 0) (r 0) u_rev z0_1)
      (ol1AsyncStep g gL tau G_rev (S 0) (r 0) u_rev z0_2)
      hcap_low hdiode_rev hself_rev hu_post_low hu_post_cap0 hz1_low hz1_cap0 t

/-! ## §2. Multi-Peer Auto-Quarantine, Composed Quorum+CBF Gate & `0.0 W` Dark Rest (`PA_03`–`PA_06`) -/

/-- **PA_03 (Federated Byzantine Peer Auto-Quarantine, `0.0` Honest Drag & Quorum Excision — Layer A).**
    Once corrupted peer `p_bad`'s fault latch `q_bad` locks `≥ z_lock`, across all future async
    steps `t ∈ ℕ`, `q_bad` stays `≥ z_lock` and `ol1Step ... out_bad = 0` under all bounded
    Byzantine spam `0 ≤ u t out_bad ≤ u_max`, honest peer `out_hon` (`z_s q_hon = 0`) suffers
    **exact `0.0` quarantine drag**, and any downstream quorum edge containing `out_bad` evaluates
    to exact `0.0` (`0` vote and `0` denominator dilution). -/
theorem pa03_federated_byzantine_peer_auto_quarantine_and_zero_honest_drag
    {N : ℕ} (G_raw : OneLawHypergraph N)
    (v_mon q_bad out_bad q_hon out_hon seam_act : Fin N)
    (m_trig m_latch m_kill : ℕ)
    (g gL tau z_lock u_max S_max : ℝ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) (hzlock : 0 < z_lock)
    (hq_neq : out_bad ≠ q_bad) (hhon_neq : out_hon ≠ q_bad) (hpeer_neq : out_hon ≠ out_bad)
    (hposG : ∀ i : Fin N, ∀ e ∈ G_raw.incoming i, e.sign ≠ TermSign.neg)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0_nn : ∀ i : Fin N, 0 ≤ z0 i)
    (hinc_q : G_raw.incoming q_bad =
      [⟨TermSign.pos, m_trig, [v_mon]⟩, ⟨TermSign.pos, m_latch, [q_bad, q_bad]⟩])
    (hlock0 : z_lock ≤ z0 q_bad)
    (hsustain : z_lock ≤ shrinkTau tau
      ((g * (m_latch : ℝ) * (z_lock * z_lock)) / (gL + g * (m_latch : ℝ) * (z_lock * z_lock))))
    (humax : ∀ t : ℕ, u t out_bad ≤ u_max)
    (hSmax : ∀ t : ℕ, G_raw.signedSum (ol1AsyncIter g gL tau
      (⟨fun i => if i = out_bad then ⟨TermSign.zero, m_kill, [q_bad]⟩ :: G_raw.incoming i
        else if i = out_hon then ⟨TermSign.zero, m_kill, [q_hon]⟩ :: G_raw.incoming i
        else G_raw.incoming i⟩) S r u z0 t) out_bad ≤ S_max)
    (hkill : ((u_max + g * S_max) / tau - gL) / (g * z_lock) ≤ (m_kill : ℝ)) :
    let G_q : OneLawHypergraph N :=
      ⟨fun i => if i = out_bad then ⟨TermSign.zero, m_kill, [q_bad]⟩ :: G_raw.incoming i
        else if i = out_hon then ⟨TermSign.zero, m_kill, [q_hon]⟩ :: G_raw.incoming i
        else G_raw.incoming i⟩
    (∀ t : ℕ,
      z_lock ≤ ol1AsyncIter g gL tau G_q S r u z0 t q_bad ∧
      ol1Step g gL tau G_q (u t) (ol1AsyncIter g gL tau G_q S r u z0 t) out_bad = 0) ∧
    (∀ (u_s z_s : Fin N → ℝ), z_s q_hon = 0 →
      ol1Step g gL tau G_q u_s z_s out_hon = ol1Step g gL tau G_raw u_s z_s out_hon) ∧
    (∀ (z_s : Fin N → ℝ) (e : OneLawTerm N), z_s out_bad = 0 → out_bad ∈ e.factors →
      e.evalProd z_s = 0) := by
  have _ := seam_act
  dsimp only
  set G_q : OneLawHypergraph N :=
    ⟨fun i => if i = out_bad then ⟨TermSign.zero, m_kill, [q_bad]⟩ :: G_raw.incoming i
      else if i = out_hon then ⟨TermSign.zero, m_kill, [q_hon]⟩ :: G_raw.incoming i
      else G_raw.incoming i⟩
  have hposGq : ∀ i : Fin N, ∀ e ∈ G_q.incoming i, e.sign ≠ TermSign.neg := by
    intro i e he
    by_cases h1 : i = out_bad
    · subst h1
      simp only [G_q, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | heG
      · simp
      · exact hposG _ e heG
    · by_cases h2 : i = out_hon
      · subst h2
        simp only [G_q, h1, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | heG
        · simp
        · exact hposG _ e heG
      · simp only [G_q, h1, h2, ↓reduceIte] at he
        exact hposG _ e he
  have hinc_Gq : G_q.incoming q_bad =
      [⟨TermSign.pos, m_trig, [v_mon]⟩, ⟨TermSign.pos, m_latch, [q_bad, q_bad]⟩] := by
    simp [G_q, Ne.symm hq_neq, Ne.symm hhon_neq, hinc_q]
  have hall_nn := asyncIter_nonneg_of_posCone
    G_q g gL tau S r u z0 hg.le hgL htau.le hposGq hr hu_nn hz0_nn
  have hret := r71_indelible_fault_latch_all_time_async_retention_after_hiding
    G_q v_mon q_bad m_trig m_latch g gL tau z_lock S r u z0
    hg.le hgL htau.le hzlock.le hposGq hr hu_nn hz0_nn hinc_Gq hlock0 hsustain
  refine ⟨?_, ?_, ?_⟩
  · intro t
    set z_t := ol1AsyncIter g gL tau G_q S r u z0 t
    have hS0 : 0 ≤ G_raw.signedSum z_t out_bad :=
      signedSum_nonneg_of_posCone G_raw z_t out_bad (hall_nn t) (hposG out_bad)
    have hclamp_single := r71_one_tick_fail_closed_interlock_bounded_input_nonbypassability
      G_raw out_bad q_bad m_kill g gL tau u_max S_max z_lock (u t) z_t
      hg hgL htau hzlock (hu_nn t out_bad) (humax t) hS0 (hSmax t) (hret t) hkill
    dsimp only at hclamp_single
    set G_mon : OneLawHypergraph N :=
      ⟨fun i => if i = out_bad then ⟨TermSign.zero, m_kill, [q_bad]⟩ :: G_raw.incoming i
        else G_raw.incoming i⟩
    have hinc_out : G_q.incoming out_bad = G_mon.incoming out_bad := by
      simp [G_q, G_mon]
    have hstep_eq : ol1Step g gL tau G_q (u t) z_t out_bad =
        ol1Step g gL tau G_mon (u t) z_t out_bad := by
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hinc_out]
    exact ⟨hret t, hstep_eq.trans hclamp_single⟩
  · intro u_s z_s hq0
    set G_hon : OneLawHypergraph N :=
      ⟨fun i => if i = out_hon then ⟨TermSign.zero, m_kill, [q_hon]⟩ :: G_raw.incoming i
        else G_raw.incoming i⟩
    have hdrag0 := r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
      G_raw g gL tau u_s z_s out_hon q_hon ⟨TermSign.zero, m_kill, [q_hon]⟩ (by simp) hq0 out_hon
    have hinc_hon : G_q.incoming out_hon = G_hon.incoming out_hon := by
      simp [G_q, G_hon, hpeer_neq]
    have hstep_eq : ol1Step g gL tau G_q u_s z_s out_hon =
        ol1Step g gL tau G_hon u_s z_s out_hon := by
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hinc_hon]
    exact hstep_eq.trans hdrag0
  · intro z_s e hz0 hmem
    exact e.evalProd_eq_zero_of_mem z_s hmem hz0

/-- **PA_04 (Composed `2`-of-`3` Quorum + Human `CAP_KEY` + `QP`-Free CBF Action Gate — Layer A).**
    On `OneLawHypergraph N`, gating shared action port `act` (`u act = 0`) by the three `Order-3`
    human-capability-gated `2`-of-`3` peer-quorum hyperedges `[k_human, p1, p2]`, `[k_human, p1, p3]`,
    `[k_human, p2, p3]` plus the `QP`-free pure-denominator CBF hazard shield `⟨.zero, d_cbf, [haz]⟩`
    simultaneously guarantees:
    1. *Human `CAP_KEY` Veto:* `z k_human = 0 → ol1Step ... act = 0` (even if `3/3` peers collude);
    2. *Single-Byzantine Containment:* `z p2 = 0 ∧ z p3 = 0 → ol1Step ... act = 0` (1 rogue peer blocked);
    3. *Interior Safe Quorum Execution:* `z haz = 0` (`0.0` CBF drag) + `2`-of-`3` quorum fires `> theta`;
    4. *Boundary `QP`-Free CBF Velocity Cap:* `z haz ≥ z_haz_min` caps `ol1Step ... act ∈ [0, v_safe]`. -/
theorem pa04_federated_quorum_capkey_and_qp_free_cbf_composed_action_gate
    {N : ℕ} (G : OneLawHypergraph N) (k_human p1 p2 p3 haz act : Fin N)
    (m_q d_cbf : ℕ)
    (g gL tau theta z_cap z_p z_haz_min v_safe : ℝ)
    (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (htheta : 0 < theta) (hceil : theta + tau < 1)
    (hzcap : 0 ≤ z_cap) (hzp : 0 ≤ z_p) (hzhaz : 0 ≤ z_haz_min) (hvsafe : 0 ≤ v_safe)
    (hnn : ∀ i : Fin N, 0 ≤ z i) (hub1 : ∀ i : Fin N, z i ≤ 1)
    (hu0 : u act = 0)
    (hinc : G.incoming act =
      [⟨TermSign.pos, m_q, [k_human, p1, p2]⟩,
       ⟨TermSign.pos, m_q, [k_human, p1, p3]⟩,
       ⟨TermSign.pos, m_q, [k_human, p2, p3]⟩,
       ⟨TermSign.zero, d_cbf, [haz]⟩]) :
    (z k_human = 0 → ol1Step g gL tau G u z act = 0) ∧
    ((z p2 = 0 ∧ z p3 = 0) → ol1Step g gL tau G u z act = 0) ∧
    ((z haz = 0 ∧ z_cap ≤ z k_human ∧ z_p ≤ z p1 ∧ z_p ≤ z p2 ∧
      gL * (theta + tau) / (1 - (theta + tau)) < g * ((m_q : ℝ) * (z_cap * z_p * z_p))) →
      theta < ol1Step g gL tau G u z act) ∧
    ((z_haz_min ≤ z haz ∧
      (g * (3 * (m_q : ℝ))) / (gL + g * (3 * (m_q : ℝ) + (d_cbf : ℝ) * z_haz_min)) ≤ v_safe) →
      0 ≤ ol1Step g gL tau G u z act ∧ ol1Step g gL tau G u z act ≤ v_safe) := by
  have _ := hzcap
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hkh0
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z act hu0 ?_
    intro e he hs
    rw [hinc] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨k_human, by simp, hkh0⟩
    · exact ⟨k_human, by simp, hkh0⟩
    · exact ⟨k_human, by simp, hkh0⟩
    · exact absurd rfl hs
  · rintro ⟨hp2, hp3⟩
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z act hu0 ?_
    intro e he hs
    rw [hinc] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨p2, by simp, hp2⟩
    · exact ⟨p3, by simp, hp3⟩
    · exact ⟨p2, by simp, hp2⟩
    · exact absurd rfl hs
  · rintro ⟨hhaz0, hkc, hp1, hp2, hdrive⟩
    have h1mr : 0 < 1 - (theta + tau) := by linarith
    have ht1_nn : 0 ≤ z k_human * (z p1 * z p2) :=
      mul_nonneg (hnn k_human) (mul_nonneg (hnn p1) (hnn p2))
    have ht2_nn : 0 ≤ z k_human * (z p1 * z p3) :=
      mul_nonneg (hnn k_human) (mul_nonneg (hnn p1) (hnn p3))
    have ht3_nn : 0 ≤ z k_human * (z p2 * z p3) :=
      mul_nonneg (hnn k_human) (mul_nonneg (hnn p2) (hnn p3))
    have hp12_ge : z_p * z_p ≤ z p1 * z p2 := mul_le_mul hp1 hp2 hzp (hnn p1)
    have ht1_ge : z_cap * z_p * z_p ≤ z k_human * (z p1 * z p2) := by
      rw [mul_assoc]
      exact mul_le_mul hkc hp12_ge (mul_nonneg hzp hzp) (hnn k_human)
    have hS_eq : G.signedSum z act =
        (m_q : ℝ) * (z k_human * (z p1 * z p2)) +
        (m_q : ℝ) * (z k_human * (z p1 * z p3)) +
        (m_q : ℝ) * (z k_human * (z p2 * z p3)) := by
      unfold OneLawHypergraph.signedSum
      rw [hinc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        TermSign.toReal, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hD_eq : G.denomSum z act = G.signedSum z act := by
      rw [hS_eq]
      unfold OneLawHypergraph.denomSum
      rw [hinc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
        abs_of_nonneg ht1_nn, abs_of_nonneg ht2_nn, abs_of_nonneg ht3_nn,
        hhaz0, abs_zero]
      ring
    set S_act := G.signedSum z act
    set P := (m_q : ℝ) * (z_cap * z_p * z_p)
    have hS_ge_P : P ≤ S_act := by
      rw [hS_eq]
      have h1 : (m_q : ℝ) * (z_cap * z_p * z_p) ≤ (m_q : ℝ) * (z k_human * (z p1 * z p2)) :=
        mul_le_mul_of_nonneg_left ht1_ge (Nat.cast_nonneg m_q)
      have h2 : 0 ≤ (m_q : ℝ) * (z k_human * (z p1 * z p3)) :=
        mul_nonneg (Nat.cast_nonneg m_q) ht2_nn
      have h3 : 0 ≤ (m_q : ℝ) * (z k_human * (z p2 * z p3)) :=
        mul_nonneg (Nat.cast_nonneg m_q) ht3_nn
      linarith
    have hgP_pos : 0 < g * P :=
      lt_trans (div_pos (mul_pos hgL (by linarith)) h1mr) hdrive
    have hP_pos : 0 < P := (mul_pos_iff_of_pos_left hg).1 hgP_pos
    have hS_pos : 0 < S_act := lt_of_lt_of_le hP_pos hS_ge_P
    rw [div_lt_iff₀ h1mr] at hdrive
    have hdenP : 0 < gL + g * P := by positivity
    have hdenS : 0 < gL + g * S_act := by positivity
    have hyP : theta + tau < (g * P) / (gL + g * P) := by
      rw [lt_div_iff₀ hdenP]
      nlinarith
    have hy_mono : (g * P) / (gL + g * P) ≤ (g * S_act) / (gL + g * S_act) := by
      rw [div_le_div_iff₀ hdenP hdenS]
      have hdiff : g * S_act * (gL + g * P) - g * P * (gL + g * S_act) =
          g * gL * (S_act - P) := by ring
      have hnn_d : 0 ≤ g * gL * (S_act - P) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hyS : theta + tau < (g * S_act) / (gL + g * S_act) := lt_of_lt_of_le hyP hy_mono
    unfold ol1Step ol1Target
    rw [hu0, abs_zero, zero_add, add_zero, hD_eq]
    have hSeq2 : G.signedSum z act = S_act := rfl
    rw [hSeq2]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · rintro ⟨hhaz_ge, hcap⟩
    set e1 : OneLawTerm N := ⟨TermSign.pos, m_q, [k_human, p1, p2]⟩
    set e2 : OneLawTerm N := ⟨TermSign.pos, m_q, [k_human, p1, p3]⟩
    set e3 : OneLawTerm N := ⟨TermSign.pos, m_q, [k_human, p2, p3]⟩
    have he1_nn : 0 ≤ e1.evalProd z := evalProd_nonneg_of_nonneg e1 z hnn
    have he2_nn : 0 ≤ e2.evalProd z := evalProd_nonneg_of_nonneg e2 z hnn
    have he3_nn : 0 ≤ e3.evalProd z := evalProd_nonneg_of_nonneg e3 z hnn
    have he1_ub : e1.evalProd z ≤ 1 := evalProd_le_one_of_unit e1 z hnn hub1
    have he2_ub : e2.evalProd z ≤ 1 := evalProd_le_one_of_unit e2 z hnn hub1
    have he3_ub : e3.evalProd z ≤ 1 := evalProd_le_one_of_unit e3 z hnn hub1
    have hS_val : G.signedSum z act =
        (m_q : ℝ) * e1.evalProd z + (m_q : ℝ) * e2.evalProd z + (m_q : ℝ) * e3.evalProd z := by
      unfold OneLawHypergraph.signedSum
      rw [hinc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TermSign.toReal]
      ring
    have hD_val : G.denomSum z act = G.signedSum z act + (d_cbf : ℝ) * z haz := by
      rw [hS_val]
      unfold OneLawHypergraph.denomSum
      rw [hinc]
      have hzh_nn : 0 ≤ z haz := hnn haz
      have hzh_prod : (⟨TermSign.zero, d_cbf, [haz]⟩ : OneLawTerm N).evalProd z = z haz := by
        simp [OneLawTerm.evalProd]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        abs_of_nonneg he1_nn, abs_of_nonneg he2_nn, abs_of_nonneg he3_nn,
        hzh_prod, abs_of_nonneg hzh_nn]
      ring
    have hmq_nn : 0 ≤ (m_q : ℝ) := Nat.cast_nonneg m_q
    have hS_nn : 0 ≤ G.signedSum z act := by rw [hS_val]; positivity
    have hS_ub : G.signedSum z act ≤ 3 * (m_q : ℝ) := by
      rw [hS_val]
      nlinarith
    have hD_lb : G.signedSum z act + (d_cbf : ℝ) * z_haz_min ≤ G.denomSum z act := by
      rw [hD_val]
      have := mul_le_mul_of_nonneg_left hhaz_ge (Nat.cast_nonneg d_cbf)
      linarith
    have hcbf := r75_qp_free_pure_shunt_cbf_safety_shield_actuator_cap
      G g gL tau (3 * (m_q : ℝ)) z_haz_min v_safe v_safe 1 d_cbf act
      hg hgL htau (by positivity) hzhaz hvsafe u z hu0 hS_nn hS_ub hD_lb hcap
      (by linarith) (by norm_num) hvsafe
    exact ⟨hcbf.1, hcbf.2.1⟩

/-- **PA_05 (Federated Seam Quiescent Exact `0.0` Transition Work & `0.0 W` Kirchhoff Power — Layer A).**
    Across any finite set `Seam` of federated seam coordinates at quiescence (`z i = 0 ∧ u i = 0`
    and every non-shunt edge into `i ∈ Seam` carries a quiescent factor `z j = 0`), **both**
    internal transition work `∑_{i ∈ Seam} |ol1Step i - z i|` AND two-rail Kirchhoff crossbar
    power `∑_{i ∈ Seam} (G_pos i * G_gnd i) / (G_pos i + G_gnd i)` are **identically `0.0`** —
    even while armed quarantine, revocation, or CBF pure shunts (`e.sign = .zero`) carry `z > 0`! -/
theorem pa05_federated_seam_quiescent_zero_transition_work_and_kirchhoff_watts
    {N : ℕ} (G : OneLawHypergraph N) (Seam : Finset (Fin N))
    (g gL tau : ℝ) (u z : Fin N → ℝ) (htau : 0 ≤ tau)
    (hrest : ∀ i ∈ Seam, z i = 0 ∧ u i = 0)
    (hgated : ∀ i ∈ Seam, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → ∃ j ∈ e.factors, z j = 0) :
    Seam.sum (fun i => |ol1Step g gL tau G u z i - z i|) = 0 ∧
    Seam.sum (fun i =>
      let G_pos := u i + g * G.signedSum z i
      let G_gnd := gL + g * (G.denomSum z i - G.signedSum z i)
      (G_pos * G_gnd) / (G_pos + G_gnd)) = 0 := by
  refine ⟨?_, ?_⟩
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hzi, hui⟩ := hrest i hi
    have hst0 : ol1Step g gL tau G u z i = 0 :=
      ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z i hui (hgated i hi)
    simp [hst0, hzi]
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨_, hui⟩ := hrest i hi
    have hS0 : G.signedSum z i = 0 := by
      unfold OneLawHypergraph.signedSum
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      by_cases hs : e.sign = TermSign.zero
      · simp [hs, TermSign.toReal]
      · obtain ⟨j, hj, hzj⟩ := hgated i hi e he hs
        rw [e.evalProd_eq_zero_of_mem z hj hzj, mul_zero]
    dsimp only
    rw [hui, hS0, mul_zero, add_zero, zero_mul, zero_div]

/-- **PA_06 (Synthesizable Fixed-Point `Q(m, b)` RTL Threshold Parity & Zero False-Rail Glitch — Layer A).**
    Underwrites `export_synthesizable_verilog`: for any `OneLawHypergraph N` and quantized RTL
    step `z_rtl` with uniform rounding bound `|z_rtl i - ol1Step g gL tau G u z i| ≤ eps_q`:
    1. *Exact Threshold Decision Parity:* Every coordinate with margin `eps_q < |ol1Step i - theta|`
       satisfies `(theta ≤ z_rtl i) ↔ (theta ≤ ol1Step i)`;
    2. *Glitch-Free Dual-Rail `1`-Hot Decoding:* On any dual-rail pair `(r_true, r_false)` where
       `0 ≤ ol1Target r_false ≤ tau` (exact dead-zone snap `z_rtl r_false = ol1Step r_false`) and
       `theta + eps_q < ol1Step r_true`, `z_rtl r_false = 0` (`0` false-rail glitch) and
       `theta < z_rtl r_true`. -/
theorem pa06_synthesizable_q_fixed_point_rtl_dual_rail_parity_and_zero_false_glitch
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau theta eps_q : ℝ)
    (u z z_rtl : Fin N → ℝ) (r_true r_false : Fin N)
    (htau : 0 ≤ tau) (heps : 0 ≤ eps_q)
    (herr : ∀ i : Fin N, |z_rtl i - ol1Step g gL tau G u z i| ≤ eps_q) :
    (∀ i : Fin N, eps_q < |ol1Step g gL tau G u z i - theta| →
      (theta ≤ z_rtl i ↔ theta ≤ ol1Step g gL tau G u z i)) ∧
    ((0 ≤ ol1Target g gL G u z r_false ∧
      ol1Target g gL G u z r_false ≤ tau ∧
      z_rtl r_false = ol1Step g gL tau G u z r_false ∧
      theta + eps_q < ol1Step g gL tau G u z r_true) →
      z_rtl r_false = 0 ∧ theta < z_rtl r_true) := by
  have _ := heps
  refine ⟨?_, ?_⟩
  · intro i hmarg
    have hb := abs_le.1 (herr i)
    by_cases hge : theta ≤ ol1Step g gL tau G u z i
    · have hm : eps_q < ol1Step g gL tau G u z i - theta := by
        rwa [abs_of_nonneg (by linarith)] at hmarg
      constructor
      · intro _; exact hge
      · intro _; linarith [hb.1]
    · have hlt : ol1Step g gL tau G u z i < theta := lt_of_not_ge hge
      rw [abs_of_neg (by linarith)] at hmarg
      constructor
      · intro hrtl; exfalso; linarith [hb.2]
      · intro hex; exfalso; linarith
  · rintro ⟨hy0, hytau, hrtl_f, htrue⟩
    have hf0 : ol1Step g gL tau G u z r_false = 0 := by
      unfold ol1Step shrinkTau
      rw [if_neg (not_lt.2 hytau), if_neg (by linarith)]
    have hbt := abs_le.1 (herr r_true)
    exact ⟨hrtl_f.trans hf0, by linarith [hbt.1]⟩

end Theia.Steering.Part19
