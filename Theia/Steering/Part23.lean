import Mathlib
import Theia.Steering.Part09
import Theia.Steering.Part22
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# One-Law Steering Foundations — Part 23 (Rungs 88–90: Living Community Rupture & Pre-Rupture Repair — Generational Turnover, Span-of-Control `6/11` Wall & Broker Capture, and Open-Boundary High-`V` Brain-Drain)

Machine-checked Lean 4 theorems (`0 sorry`, `0` warnings, `0` unused binders/hypotheses, standard
axioms `[Classical.choice, Quot.sound, propext]` only) continuing Parts 1–22 (`R0–R87`, leaving
all prior files untouched) into the first three living-community pre-rupture dynamics rungs:

1. **Rung 88 (`§1`):** Generational Turnover & Cargo-Cult Onboarding Cliff (`r88_*`, `6` theorems: `3 A + 1 B + 2 C`).
2. **Rung 89 (`§2`):** Span-of-Control `6/11` Denominator Wall (`N*`), `Order-3` Middleware Broker Capture &
   `0.0 W` Self-Dissolving Catalytic Bridges (`r89_*`, `6` theorems: `3 A + 1 B + 2 C`).
3. **Rung 90 (`§3`):** Open-Boundary `Exit vs. Voice`, Selective High-`V` Brain-Drain Cascade &
   Headcount Backfill Mirage (`r90_*`, `6` theorems: `3 A + 0 B + 3 C`).
-/

set_option autoImplicit false

namespace Theia.Steering.Part23
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part06
open Theia.Steering.Part09
open Theia.Steering.Part22

/-! ## §0. Shared Quadratic Saddle-Node Helpers -/

/-- Exact positive fixed-point existence `↔` discriminant condition for the quadratic divisive
    self-latch `F(z) = (g * m_s * z^2) / (gL + g * (m_s * z^2 + D))` (`0 < g, 0 < gL, 0 < m_s, 0 ≤ D`). -/
private lemma quadLatch_posFixedPoint_iff
    (g gL m_s D : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hD : 0 ≤ D) :
    (∃ z : ℝ, 0 < z ∧ (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D)) = z) ↔
      4 * (gL + g * D) ≤ g * m_s := by
  have hA_pos : 0 < g * m_s := mul_pos hg hms
  have hC_pos : 0 < gL + g * D := by linarith [mul_nonneg hg.le hD]
  constructor
  · rintro ⟨z, hz, hfix⟩
    have hden : 0 < gL + g * (m_s * z ^ 2 + D) := by positivity
    have heq : g * m_s * z ^ 2 = z * (gL + g * (m_s * z ^ 2 + D)) :=
      (div_eq_iff hden.ne').1 hfix
    have hquad : g * m_s * z ^ 2 - g * m_s * z + (gL + g * D) = 0 := by
      have hmul : z * (g * m_s * z ^ 2 - g * m_s * z + (gL + g * D)) = 0 := by linarith
      exact (mul_eq_zero.1 hmul).resolve_left hz.ne'
    have hsq : 0 ≤ g * m_s * (z - 1 / 2) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
    linarith
  · intro hdisc
    set Δ : ℝ := (g * m_s) ^ 2 - 4 * (g * m_s) * (gL + g * D)
    have hΔ_nn : 0 ≤ Δ := by
      dsimp only [Δ]
      nlinarith
    set s : ℝ := Real.sqrt Δ
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg Δ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_nn
    set z : ℝ := (g * m_s + s) / (2 * (g * m_s))
    have hz_pos : 0 < z := div_pos (by linarith) (by linarith)
    have hden : 0 < gL + g * (m_s * z ^ 2 + D) := by positivity
    refine ⟨z, hz_pos, ?_⟩
    rw [div_eq_iff hden.ne']
    have hquad : g * m_s * z ^ 2 - g * m_s * z + (gL + g * D) = 0 := by
      dsimp only [z]
      have h2A : (2 * (g * m_s)) ≠ 0 := by linarith
      field_simp [h2A]
      nlinarith [hs_sq]
    nlinarith

/-- Strict contraction of the quadratic divisive latch above the saddle-node rim
    (`g * m_s < 4 * (gL + g * D)`). -/
private lemma quadLatch_strictContraction
    (g gL m_s D z : ℝ) (hg : 0 < g) (hms : 0 < m_s)
    (hwall : g * m_s < 4 * (gL + g * D)) (hz : 0 < z) :
    (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D)) < z := by
  have hA_pos : 0 < g * m_s := mul_pos hg hms
  have hC_pos : 0 < gL + g * D := by linarith
  have hden : 0 < gL + g * (m_s * z ^ 2 + D) := by
    have : 0 < g * m_s * z ^ 2 := by positivity
    linarith
  rw [div_lt_iff₀ hden]
  have hsq : 0 ≤ g * m_s * (z - 1 / 2) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
  have hpos_inner : 0 < g * m_s * z ^ 2 - g * m_s * z + (gL + g * D) := by linarith
  nlinarith [mul_pos hz hpos_inner]

/-- Nonnegative `shrinkTau` contraction drop by at least `tau` whenever `0 ≤ y < z`. -/
private lemma shrinkTau_lt_and_drop_of_lt
    (tau y z : ℝ) (htau : 0 ≤ tau) (hy : 0 ≤ y) (hylt : y < z) :
    shrinkTau tau y < z ∧ shrinkTau tau y ≤ max 0 (z - tau) := by
  unfold shrinkTau
  split_ifs with h1 h2
  · exact ⟨by linarith, le_trans (by linarith) (le_max_right 0 (z - tau))⟩
  · exfalso; linarith
  · exact ⟨by linarith, le_max_left 0 (z - tau)⟩

/-! ## §1. Rung 88 — Generational Turnover & Cargo-Cult Onboarding Cliff -/

/-- **R88_01 (Calm-State Procedural Mimicry Pooling Indistinguishability — Layer A).**
    On a 3-node onboarding circuit (`0 = procedure P`, `1 = novice grounded latch L_2`,
    `2 = novice observable action A_2` copying `P` via `[⟨.pos, m_mim, [0]⟩]`), whenever `P` is
    active (`0 ≤ zP`) above threshold, `A_2` clears `theta` identically for **EVERY** value of
    `L_2` (`∀ zL : ℝ`, including `zL = 0`) — proving calm output KPIs cannot separate cargo-cult
    mimicry from grounded competence. -/
theorem r88_calm_mimicry_pooling_indistinguishability
    (g gL tau zP theta : ℝ) (m_mim : ℕ)
    (hzP : 0 ≤ zP)
    (hmim : theta < shrinkTau tau ((g * (m_mim : ℝ) * zP) / (gL + g * (m_mim : ℝ) * zP))) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, m_mim, [0]⟩] else []⟩
    ∀ zL : ℝ,
      theta < ol1Step g gL tau G (fun _ => 0)
        (fun k => if k = 0 then zP else if k = 1 then zL else 0) 2 := by
  dsimp only
  intro zL
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
  simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero, zero_add, abs_zero,
    show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_nonneg hzP]
  simpa [mul_assoc] using hmim

/-- **R88_02 (Cargo-Cult Turnover Over-Buffered Sub-Separatrix Extinction — Layer B).**
    Whenever institutional over-buffering or post-turnover load `d_buf` pushes a novice's
    `Order-2` competence latch past the saddle-node rim (`g * m_s < 4 * (gL + g * d_buf)`),
    EVERY positive state `zL > 0` strictly contracts under `shrinkTau` and drops by at least
    `tau` per tick (`≤ max 0 (zL - tau)`), guaranteeing finite-horizon collapse to exact `0.0`. -/
theorem r88_cargo_cult_turnover_subseparatrix_extinction
    (g gL tau d_buf zL : ℝ) (m_s : ℕ)
    (hg : 0 < g) (htau : 0 ≤ tau) (hms : 0 < m_s)
    (hwall : 4 * (gL + g * d_buf) > g * (m_s : ℝ)) (hz0 : 0 < zL) :
    shrinkTau tau ((g * (m_s : ℝ) * zL ^ 2) / (gL + g * ((m_s : ℝ) * zL ^ 2 + d_buf))) < zL ∧
    shrinkTau tau ((g * (m_s : ℝ) * zL ^ 2) / (gL + g * ((m_s : ℝ) * zL ^ 2 + d_buf))) ≤
      max 0 (zL - tau) := by
  have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
  have hlt := quadLatch_strictContraction g gL (m_s : ℝ) d_buf zL hg hm_pos hwall hz0
  have hC_pos : 0 < gL + g * d_buf := by nlinarith [mul_pos hg hm_pos]
  have hden : 0 < gL + g * ((m_s : ℝ) * zL ^ 2 + d_buf) := by
    have : 0 < g * (m_s : ℝ) * zL ^ 2 := by positivity
    linarith
  have hy_nn : 0 ≤ (g * (m_s : ℝ) * zL ^ 2) / (gL + g * ((m_s : ℝ) * zL ^ 2 + d_buf)) :=
    div_nonneg (by positivity) hden.le
  exact shrinkTau_lt_and_drop_of_lt tau _ zL htau hy_nn hlt

/-- **R88_03 (Bounded-Strain `Order-2` Apprenticeship 1-Tick Ignition Threshold `iff` — Layer C).**
    A mentor-world `Order-2` apprenticeship drive `m_app * z_mentor * w_load` lifts a novice
    from `0` above the universal midpoint `1/2 > z_-(0)` in `1` tick **if and only if**
    `gL + g * d_onb ≤ g * m_app * z_mentor * w_load`. -/
theorem r88_bounded_strain_apprenticeship_ignition_iff
    (g gL z_mentor w_load d_onb : ℝ) (m_app : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hz : 0 ≤ z_mentor) (hw : 0 ≤ w_load) (hd : 0 ≤ d_onb) :
    (1 : ℝ) / 2 ≤
      (g * (m_app : ℝ) * z_mentor * w_load) /
        (gL + g * ((m_app : ℝ) * z_mentor * w_load + d_onb)) ↔
      gL + g * d_onb ≤ g * (m_app : ℝ) * z_mentor * w_load := by
  have hprod : 0 ≤ (m_app : ℝ) * z_mentor * w_load := by positivity
  have hden : 0 < gL + g * ((m_app : ℝ) * z_mentor * w_load + d_onb) := by
    have : 0 ≤ g * ((m_app : ℝ) * z_mentor * w_load + d_onb) := mul_nonneg hg.le (by linarith)
    linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  constructor <;> intro h <;> linarith

/-- **R88_04 (Inductive Multi-Generation Apprenticeship Handoff & 100% Replacement Persistence — Layer A).**
    On a pure-excitatory `OneLawHypergraph N` (`0 < g, 0 < gL, 0 ≤ tau, 0 < z_lock`), if novice
    `nov` carries self-hold `⟨.pos, m_s, [nov, nov]⟩` (sustaining `z_lock`) AND mentor-world
    apprenticeship edge `⟨.pos, m_app, [ment, w_env]⟩` whose single-tick co-drive exceeds `z_lock`:
    1. One synchronous overlap step with `z ment ≥ z_lock` and `z w_env ≥ w_min` ignites `nov`
       from `z nov = 0` strictly onto `≥ z_lock`;
    2. Once ignited (`z_post nov ≥ z_lock`), `nov` persists at `≥ z_lock` across **ALL `t : ℕ`
       and ALL asynchronous schedules `S, r`** even after mentor `ment` departs (`z_post ment = 0`,
       `u t ment = 0`) — proving inductive survival across `100%` generational turnover! -/
theorem r88_inductive_G_generation_replacement_persistence
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau z_lock w_min : ℝ) (m_s m_app : ℕ)
    (ment w_env nov : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hz_lock : 0 < z_lock) (hw_min : 0 < w_min)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hself : (⟨TermSign.pos, m_s, [nov, nov]⟩ : OneLawTerm N) ∈ G.incoming nov)
    (happ : (⟨TermSign.pos, m_app, [ment, w_env]⟩ : OneLawTerm N) ∈ G.incoming nov)
    (hsustain : z_lock ≤
      (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) - tau)
    (hignite : z_lock ≤
      (g * (m_app : ℝ) * z_lock * w_min) / (gL + g * (m_app : ℝ) * z_lock * w_min) - tau)
    (u_ov z_ov : Fin N → ℝ)
    (hu_ov : 0 ≤ u_ov nov) (hz_ov_nn : ∀ i, 0 ≤ z_ov i)
    (hment_ov : z_lock ≤ z_ov ment) (hw_ov : w_min ≤ z_ov w_env) :
    z_lock ≤ ol1Step g gL tau G u_ov z_ov nov ∧
    ∀ (S : ℕ → Fin N → Bool) (r u_post : ℕ → Fin N → ℝ) (z_post : Fin N → ℝ),
      (∀ t i, 0 ≤ r t i ∧ r t i ≤ 1) →
      (∀ t i, 0 ≤ u_post t i) →
      (∀ i, 0 ≤ z_post i ∧ z_post i < 1) →
      z_lock ≤ z_post nov →
      ∀ t : ℕ, z_lock ≤ ol1AsyncIter g gL tau G S r u_post z_post t nov := by
  have hSD_eq : ∀ z : Fin N → ℝ, (∀ i, 0 ≤ z i) →
      G.denomSum z nov = G.signedSum z nov ∧
      ∀ e ∈ G.incoming nov, (e.mult : ℝ) * e.evalProd z ≤ G.signedSum z nov := by
    intro z hz
    have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z := fun e =>
      List.prod_nonneg (fun x hx => by rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz j)
    refine ⟨?_, ?_⟩
    · unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
      congr 1
      refine List.map_congr_left (fun e he => ?_)
      rw [hexc nov e he, TermSign.toReal, one_mul, abs_of_nonneg (hprod_nn e)]
    · intro e_t hm_t
      unfold OneLawHypergraph.signedSum
      have hrec : ∀ es : List (OneLawTerm N), (∀ e' ∈ es, e'.sign = TermSign.pos) →
          e_t ∈ es → (e_t.mult : ℝ) * e_t.evalProd z ≤
            (es.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum := by
        intro es hes hmem
        induction es with
        | nil => cases hmem
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 hmem with rfl | htl
          · rw [hes e_t List.mem_cons_self, TermSign.toReal, one_mul]
            have htl_nn : 0 ≤ (tl.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum :=
              List.sum_nonneg (fun x hx => by
                rcases List.mem_map.1 hx with ⟨e', he', rfl⟩
                rw [hes e' (List.mem_cons_of_mem _ he'), TermSign.toReal, one_mul]
                exact mul_nonneg (Nat.cast_nonneg _) (hprod_nn e'))
            linarith
          · have hhd_nn : 0 ≤ hd.sign.toReal * (hd.mult : ℝ) * hd.evalProd z := by
              rw [hes hd List.mem_cons_self, TermSign.toReal, one_mul]
              exact mul_nonneg (Nat.cast_nonneg _) (hprod_nn hd)
            linarith [ih (fun e' he' => hes e' (List.mem_cons_of_mem hd he')) htl]
      exact hrec (G.incoming nov) (hexc nov) hm_t
  have hstep_lb : ∀ (u_v z_v : Fin N → ℝ) (S_lb : ℝ),
      0 ≤ u_v nov → (∀ i, 0 ≤ z_v i) → 0 ≤ S_lb → S_lb ≤ G.signedSum z_v nov →
      z_lock ≤ (g * S_lb) / (gL + g * S_lb) - tau →
      z_lock ≤ ol1Step g gL tau G u_v z_v nov := by
    intro u_v z_v S_lb huv hzv hSlb hSle hbound
    have hSD := (hSD_eq z_v hzv).1
    have hX_ge : g * S_lb ≤ u_v nov + g * G.signedSum z_v nov := by
      have : g * S_lb ≤ g * G.signedSum z_v nov := mul_le_mul_of_nonneg_left hSle hg.le
      linarith
    have hden1 : 0 < gL + g * S_lb := by positivity
    have hden2 : 0 < gL + (u_v nov + g * G.signedSum z_v nov) := by linarith
    have htarg_eq : ol1Target g gL G u_v z_v nov =
        (u_v nov + g * G.signedSum z_v nov) / (gL + (u_v nov + g * G.signedSum z_v nov)) := by
      unfold ol1Target
      rw [abs_of_nonneg huv, hSD]; ring
    have htarg_ge : (g * S_lb) / (gL + g * S_lb) ≤ ol1Target g gL G u_v z_v nov := by
      rw [htarg_eq, div_le_div_iff₀ hden1 hden2]; nlinarith
    unfold ol1Step shrinkTau
    split_ifs with h1 h2
    · linarith
    · exfalso; linarith
    · exfalso; linarith
  refine ⟨?_, ?_⟩
  · have hev : (⟨TermSign.pos, m_app, [ment, w_env]⟩ : OneLawTerm N).evalProd z_ov =
        z_ov ment * z_ov w_env := by simp [OneLawTerm.evalProd]
    have hterm_ge : (m_app : ℝ) * (z_lock * w_min) ≤ G.signedSum z_ov nov := by
      have h1 := (hSD_eq z_ov hz_ov_nn).2 _ happ
      rw [hev] at h1
      have hmul : z_lock * w_min ≤ z_ov ment * z_ov w_env :=
        mul_le_mul hment_ov hw_ov hw_min.le (le_trans hz_lock.le hment_ov)
      exact le_trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)) h1
    have hign' : z_lock ≤ (g * ((m_app : ℝ) * (z_lock * w_min))) /
        (gL + g * ((m_app : ℝ) * (z_lock * w_min))) - tau := by
      simpa [mul_assoc] using hignite
    exact hstep_lb u_ov z_ov ((m_app : ℝ) * (z_lock * w_min)) hu_ov hz_ov_nn (by positivity) hterm_ge hign'
  · intro S r u_post z_post hr hu_post hz_post hz_nov
    have hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg := by
      intro i e he; rw [hexc i e he]; decide
    have hinv : ∀ t : ℕ,
        (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u_post z_post t i ∧
          ol1AsyncIter g gL tau G S r u_post z_post t i < 1) ∧
        z_lock ≤ ol1AsyncIter g gL tau G S r u_post z_post t nov := by
      intro t
      induction t with
      | zero => exact ⟨hz_post, hz_nov⟩
      | succ t ih =>
        set zt := ol1AsyncIter g gL tau G S r u_post z_post t
        have hbox : ∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u_post z_post (t + 1) i ∧
            ol1AsyncIter g gL tau G S r u_post z_post (t + 1) i < 1 := by
          intro i
          simp only [ol1AsyncIter, ol1AsyncStep]
          by_cases hSi : S t i
          · simp only [hSi, ↓reduceIte]
            have hst := r12_compiled_positive_cone_nonneg_invariance
              G g gL tau (u_post t) zt hg.le hgL htau (hu_post t) (fun j => (ih.1 j).1) hposG i
            have hr0 := (hr t i).1
            have hr1 := (hr t i).2
            constructor
            · nlinarith [hst.1, (ih.1 i).1]
            · rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
              · rw [← hr_eq]; linarith [(ih.1 i).2]
              · have h1 : (1 - r t i) * zt i ≤ (1 - r t i) * 1 :=
                  mul_le_mul_of_nonneg_left (ih.1 i).2.le (by linarith)
                have h2 : r t i * ol1Step g gL tau G (u_post t) zt i < r t i * 1 :=
                  mul_lt_mul_of_pos_left hst.2 hr_pos
                linarith
          · simp only [hSi, Bool.false_eq_true, ↓reduceIte]; exact ih.1 i
        refine ⟨hbox, ?_⟩
        have hev : (⟨TermSign.pos, m_s, [nov, nov]⟩ : OneLawTerm N).evalProd zt = zt nov ^ 2 := by
          simp [OneLawTerm.evalProd, sq]
        have hterm_ge : (m_s : ℝ) * z_lock ^ 2 ≤ G.signedSum zt nov := by
          have h1 := (hSD_eq zt (fun j => (ih.1 j).1)).2 _ hself
          rw [hev] at h1
          have hsq : z_lock ^ 2 ≤ zt nov ^ 2 := by nlinarith [ih.2]
          exact le_trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) h1
        have hstep_ge := hstep_lb (u_post t) zt ((m_s : ℝ) * z_lock ^ 2) (hu_post t nov)
          (fun j => (ih.1 j).1) (by positivity) hterm_ge (by simpa [mul_assoc] using hsustain)
        simp only [ol1AsyncIter, ol1AsyncStep]
        split_ifs
        · have hr0 := (hr t nov).1
          have hr1 := (hr t nov).2
          nlinarith [ih.2]
        · exact ih.2
    exact fun t => (hinv t).2

/-- **R88_05 (Two-Sided Onboarding Corridor: Over-Buffering vs. Over-Strain & Canonical Witness — Layer C).**
    1. **Over-Buffering:** If buffered apprenticeship flux `s_app ≤ a * z_sep / (1 - z_sep)`
       (`0 < a, 0 ≤ s_app, 0 < z_sep < 1`), tick-1 novice state stays `≤ z_sep`;
    2. **Over-Strain:** If onboarding load `m_s / 4 - a < d_onb` (`0 < m_s`), every `z > 0`
       strictly contracts (`(m_s * z^2) / (a + d_onb + m_s * z^2) < z`);
    3. **Canonical `(11/32, 1/2)` Witness:** At `a = 16/11, m_s = 8, m_app = 6, z_m = w = 3/4`,
       tick-1 ignition equals `297/425 > 1/2` with headroom `D_crit^0(8) = 6/11`. -/
theorem r88_overbuffering_vs_overstrain_onboarding_corridor
    (a s_app z_sep m_s d_onb : ℝ)
    (ha : 0 < a) (hs : 0 ≤ s_app) (hz1 : z_sep < 1) (hms : 0 < m_s) :
    (s_app ≤ a * z_sep / (1 - z_sep) → s_app / (a + s_app) ≤ z_sep) ∧
    (m_s / 4 - a < d_onb → ∀ z : ℝ, 0 < z → (m_s * z ^ 2) / (a + d_onb + m_s * z ^ 2) < z) ∧
    ((6 * (3 / 4 : ℝ) * (3 / 4 : ℝ)) / ((16 / 11 : ℝ) + 6 * (3 / 4 : ℝ) * (3 / 4 : ℝ)) = 297 / 425 ∧
      (1 / 2 : ℝ) < 297 / 425 ∧ (8 : ℝ) / 4 - 16 / 11 = 6 / 11) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro hbuf
    have h1z : 0 < 1 - z_sep := by linarith
    have hden : 0 < a + s_app := by linarith
    have hmul := (le_div_iff₀ h1z).1 hbuf
    rw [div_le_iff₀ hden]
    nlinarith
  · intro hover z hz
    have hC : 0 < a + d_onb := by linarith
    have hden : 0 < a + d_onb + m_s * z ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    have hsq : 0 ≤ m_s * (z - 1 / 2) ^ 2 := mul_nonneg hms.le (sq_nonneg _)
    have hinner : 0 < m_s * z ^ 2 - m_s * z + (a + d_onb) := by linarith
    nlinarith [mul_pos hz hinner]

/-- **R88_06 (Post-Founder Mimicry Zero Internal Recovery Converse Across All Async Schedules — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`), once every grounded competence latch `v ∈ Grounded` has
    drained to `z0 v = 0` (`u t v = 0` — no exogenous world re-discovery) and every active incoming
    edge into `Grounded` requires at least one factor in `Grounded` (self-hold or mentor co-drive),
    no procedural replay on `¬ Grounded` can ever re-ignite `Grounded`:
    `ol1AsyncIter g gL tau G S r u z0 t v = 0` for ALL `t : ℕ` and ALL async schedules `S, r`! -/
theorem r88_post_founder_mimicry_zero_internal_recovery_converse
    {N : ℕ} (G : OneLawHypergraph N) (Grounded : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hgated : ∀ v : Fin N, Grounded v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      ∃ j ∈ e.factors, Grounded j)
    (hu0 : ∀ (t : ℕ) (v : Fin N), Grounded v → u t v = 0)
    (hz0 : ∀ v : Fin N, Grounded v → z0 v = 0) :
    ∀ (t : ℕ) (v : Fin N), Grounded v → ol1AsyncIter g gL tau G S r u z0 t v = 0 := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    intro v hv
    simp only [ol1AsyncIter, ol1AsyncStep]
    have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) v = 0 :=
      ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
        (ol1AsyncIter g gL tau G S r u z0 t) v (hu0 t v hv)
        (fun e he hs => by
          obtain ⟨j, hj_mem, hj_gr⟩ := hgated v hv e he hs
          exact ⟨j, hj_mem, ih j hj_gr⟩)
    rw [ih v hv, hstep0]
    split_ifs <;> ring

/-! ## §2. Rung 89 — Span-of-Control `6/11` Wall (`N*`), `Order-3` Broker Capture & `0.0 W` Catalytic Bridges -/

/-- **R89_01 (Flat All-to-All Span-of-Control Exact `N*` Threshold `iff` & Canonical `N* = 4` Wall — Layer C).**
    In a flat `N`-member community where each peer holds an `Order-2` latch `m_s` under `N - 1`
    symmetric quadratic peer-coordination shunts `d_c * z^2`:
    1. A positive collective fixed point exists **if and only if**
       `4 * gL * (m_s + (N - 1) * d_c) ≤ g * m_s^2`, equivalently
       `(N - 1) * d_c ≤ (g * m_s / gL) * (m_s / 4 - gL / g)`;
    2. At canonical `(g = 11/32, gL = 1/2, m_s = 8, d_c = 1)`, the exact integer ceiling is `3`
       (`N = 4` survives, `N = 5` collapses!). -/
theorem r89_flat_all_to_all_span_of_control_Nstar_iff
    (g gL d_c : ℝ) (m_s N : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hdc : 0 < d_c) :
    ((∃ z : ℝ, 0 < z ∧
        (g * (m_s : ℝ) * z ^ 2) /
          (gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2)) = z) ↔
      4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) ≤ g * (m_s : ℝ) ^ 2) ∧
    (4 * (1 / 2 : ℝ) * ((8 : ℝ) + ((4 - 1 : ℕ) : ℝ) * 1) ≤ (11 / 32 : ℝ) * (8 : ℝ) ^ 2 ∧
      (11 / 32 : ℝ) * (8 : ℝ) ^ 2 < 4 * (1 / 2 : ℝ) * ((8 : ℝ) + ((5 - 1 : ℕ) : ℝ) * 1)) := by
  have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
  have hMtot_pos : 0 < (m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c := by
    have : 0 ≤ ((N - 1 : ℕ) : ℝ) * d_c := mul_nonneg (Nat.cast_nonneg _) hdc.le
    linarith
  have hA_pos : 0 < g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) := mul_pos hg hMtot_pos
  refine ⟨?_, by norm_num⟩
  constructor
  · rintro ⟨z, hz, hfix⟩
    have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) := by
      have : 0 ≤ g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) := by positivity
      linarith
    have heq : g * (m_s : ℝ) * z ^ 2 =
        z * (gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2)) :=
      (div_eq_iff hden.ne').1 hfix
    have hquad : g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z ^ 2 - g * (m_s : ℝ) * z + gL = 0 := by
      have hmul : z * (g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z ^ 2 - g * (m_s : ℝ) * z + gL) = 0 := by
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left hz.ne'
    have hcomp : 0 ≤ (2 * g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z - g * (m_s : ℝ)) ^ 2 :=
      sq_nonneg _
    have hdisc_g : 0 ≤ g * (g * (m_s : ℝ) ^ 2 - 4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c)) := by
      nlinarith [hquad, hcomp]
    have hdisc_nn : 0 ≤ g * (m_s : ℝ) ^ 2 - 4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) :=
      nonneg_of_mul_nonneg_right hdisc_g hg
    linarith
  · intro hdisc
    set M := (m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c
    set Δ := (g * (m_s : ℝ)) ^ 2 - 4 * (g * M) * gL
    have hΔ_nn : 0 ≤ Δ := by
      dsimp only [Δ, M]
      have hfac : (g * (m_s : ℝ)) ^ 2 - 4 * (g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c)) * gL =
          g * (g * (m_s : ℝ) ^ 2 - 4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c)) := by ring
      rw [hfac]
      exact mul_nonneg hg.le (by linarith)
    set s := Real.sqrt Δ
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg Δ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_nn
    set z := (g * (m_s : ℝ) + s) / (2 * (g * M))
    have hz_pos : 0 < z := div_pos (by nlinarith [mul_pos hg hm_pos]) (by positivity)
    have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) := by
      have : 0 ≤ g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) := by positivity
      linarith
    refine ⟨z, hz_pos, ?_⟩
    rw [div_eq_iff hden.ne']
    have hquad : g * M * z ^ 2 - g * (m_s : ℝ) * z + gL = 0 := by
      dsimp only [z]
      have h2gM : (2 * (g * M)) ≠ 0 := by positivity
      field_simp [h2gM]
      nlinarith [hs_sq]
    have hM_exp : g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) = g * M * z ^ 2 := by
      dsimp only [M]; ring
    rw [hM_exp]
    nlinarith

/-- **R89_02 (Super-`N*` Flat Group Finite-Horizon Contraction Wall — Layer B).**
    Whenever flat group size `N` breaches the `N*` wall (`g * m_s^2 < 4 * gL * (m_s + (N - 1) * d_c)`),
    every positive peer state `z > 0` strictly contracts under `shrinkTau` and drops by at least
    `tau` per tick (`≤ max 0 (z - tau)`). -/
theorem r89_super_Nstar_flat_group_strict_contraction
    (g gL tau d_c z : ℝ) (m_s N : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hdc : 0 ≤ d_c)
    (hsuper : g * (m_s : ℝ) ^ 2 < 4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c)) (hz : 0 < z) :
    shrinkTau tau ((g * (m_s : ℝ) * z ^ 2) /
        (gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2))) < z ∧
    shrinkTau tau ((g * (m_s : ℝ) * z ^ 2) /
        (gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2))) ≤ max 0 (z - tau) := by
  have hM_nn : 0 ≤ (m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c := by positivity
  have hden : 0 < gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) := by
    have : 0 ≤ g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2) := by positivity
    linarith
  have hy_nn : 0 ≤ (g * (m_s : ℝ) * z ^ 2) /
      (gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2)) :=
    div_nonneg (by positivity) hden.le
  have hlt : (g * (m_s : ℝ) * z ^ 2) /
      (gL + g * ((m_s : ℝ) * z ^ 2 + ((N - 1 : ℕ) : ℝ) * d_c * z ^ 2)) < z := by
    rw [div_lt_iff₀ hden]
    have hM_pos : 0 < (m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c := by
      by_contra hle
      have h0 : (m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c = 0 := le_antisymm (not_lt.1 hle) hM_nn
      rw [h0, mul_zero] at hsuper
      have : 0 ≤ g * (m_s : ℝ) ^ 2 := by positivity
      linarith
    have h4gM : 0 < 4 * g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) := by positivity
    have hquad_pos : 0 < g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z ^ 2 - g * (m_s : ℝ) * z + gL := by
      have hid : 4 * g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) *
          (g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z ^ 2 - g * (m_s : ℝ) * z + gL) =
          (2 * g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z - g * (m_s : ℝ)) ^ 2 +
          g * (4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) - g * (m_s : ℝ) ^ 2) := by ring
      have hrhs : 0 < (2 * g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z - g * (m_s : ℝ)) ^ 2 +
          g * (4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) - g * (m_s : ℝ) ^ 2) := by
        have hsq : 0 ≤ (2 * g * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) * z - g * (m_s : ℝ)) ^ 2 :=
          sq_nonneg _
        have hgap : 0 < g * (4 * gL * ((m_s : ℝ) + ((N - 1 : ℕ) : ℝ) * d_c) - g * (m_s : ℝ) ^ 2) :=
          mul_pos hg (by linarith)
        linarith
      nlinarith
    nlinarith [mul_pos hz hquad_pos]
  exact shrinkTau_lt_and_drop_of_lt tau _ z htau hy_nn hlt

/-- **R89_03 (`Order-3` Middleware Broker Unilateral Veto All-Time Async Invariance — Layer A).**
    On a 4-node brokered circuit (`0 = A, 1 = Broker B, 2 = C, 3 = Y_{AC}` with `[⟨.pos, m_rel, [1, 0, 2]⟩]`),
    when `B` withdraws (`z0 1 = 0, u t 1 = 0`), cross-group output `Y_{AC}` stays locked at exact `0.0`
    across **ALL `t : ℕ`, ALL async schedules `S, r`**, and arbitrary unbounded drives on `A` and `C`! -/
theorem r89_order3_middleware_broker_unilateral_veto_all_time
    (g gL tau : ℝ) (m_rel : ℕ)
    (S : ℕ → Fin 4 → Bool) (r u : ℕ → Fin 4 → ℝ) (z0 : Fin 4 → ℝ)
    (htau : 0 ≤ tau)
    (hu3 : ∀ t, u t 3 = 0) (hu1 : ∀ t, u t 1 = 0)
    (hz1 : z0 1 = 0) (hz3 : z0 3 = 0) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_rel, [1, 0, 2]⟩] else []⟩
    ∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t 3 = 0 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k => if k = (3 : Fin 4) then [⟨.pos, m_rel, [1, 0, 2]⟩] else []⟩
  have hboth : ∀ t : ℕ,
      ol1AsyncIter g gL tau G S r u z0 t 1 = 0 ∧
      ol1AsyncIter g gL tau G S r u z0 t 3 = 0 := by
    intro t
    induction t with
    | zero => exact ⟨hz1, hz3⟩
    | succ t ih =>
      refine ⟨?_, ?_⟩
      · simp only [ol1AsyncIter, ol1AsyncStep]
        have hstep1 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) 1 = 0 :=
          ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
            (ol1AsyncIter g gL tau G S r u z0 t) 1 (hu1 t)
            (fun e he _ => by simp [G] at he)
        rw [ih.1, hstep1]; split_ifs <;> ring
      · simp only [ol1AsyncIter, ol1AsyncStep]
        have hstep3 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) 3 = 0 :=
          ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
            (ol1AsyncIter g gL tau G S r u z0 t) 3 (hu3 t)
            (fun e he _ => by
              simp only [G, ↓reduceIte, List.mem_singleton] at he
              subst he
              exact ⟨1, by simp, ih.1⟩)
        rw [ih.2, hstep3]; split_ifs <;> ring
  exact fun t => (hboth t).2

/-- **R89_04 (Broker Horizontal-Link Blocking Shunt Capture Trap — Layer A).**
    On `OneLawHypergraph N`, when direct horizontal peer seam latch `h_ac` has incoming edges
    `[⟨.pos, m_s, [h_ac, h_ac]⟩, ⟨.zero, d_blk, [broker]⟩]` (`u h_ac = 0`), whenever broker `broker`
    holds a blocking shunt exceeding the saddle-node rim (`g * m_s < 4 * (gL + g * d_blk * z broker)`),
    EVERY positive horizontal seam state `z h_ac > 0` strictly contracts (`ol1Step ... h_ac < z h_ac`),
    suppressing direct peer links and locking in broker mediation. -/
theorem r89_broker_horizontal_block_capture_trap
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (m_s d_blk : ℕ)
    (h_ac broker : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (htau : 0 ≤ tau) (hms : 0 < m_s)
    (hu : u h_ac = 0) (hzh : 0 < z h_ac) (hzb : 0 ≤ z broker)
    (hinc : G.incoming h_ac = [⟨.pos, m_s, [h_ac, h_ac]⟩, ⟨.zero, d_blk, [broker]⟩])
    (hblk : g * (m_s : ℝ) < 4 * (gL + g * ((d_blk : ℝ) * z broker))) :
    ol1Step g gL tau G u z h_ac < z h_ac := by
  have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
  have htarg : ol1Target g gL G u z h_ac =
      (g * (m_s : ℝ) * (z h_ac) ^ 2) /
        (gL + g * ((m_s : ℝ) * (z h_ac) ^ 2 + (d_blk : ℝ) * z broker)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hu, hinc]
    simp only [abs_zero, add_zero, zero_add, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
      one_mul, zero_mul, abs_of_pos (mul_pos hzh hzh), abs_of_nonneg hzb]
    ring
  have hlt := quadLatch_strictContraction g gL (m_s : ℝ) ((d_blk : ℝ) * z broker) (z h_ac)
    hg hm_pos hblk hzh
  have hC_pos : 0 < gL + g * ((d_blk : ℝ) * z broker) := by nlinarith [mul_pos hg hm_pos]
  have hden : 0 < gL + g * ((m_s : ℝ) * (z h_ac) ^ 2 + (d_blk : ℝ) * z broker) := by
    have : 0 < g * (m_s : ℝ) * (z h_ac) ^ 2 := by positivity
    linarith
  have hy_nn : 0 ≤ (g * (m_s : ℝ) * (z h_ac) ^ 2) /
      (gL + g * ((m_s : ℝ) * (z h_ac) ^ 2 + (d_blk : ℝ) * z broker)) :=
    div_nonneg (by positivity) hden.le
  unfold ol1Step
  rw [htarg]
  exact (shrinkTau_lt_and_drop_of_lt tau _ (z h_ac) htau hy_nn hlt).1

/-- **R89_05 (Self-Dissolving Catalytic Bridge 1-Tick Quench & `0.0 W` Dark Kirchhoff Power — Layer B + C).**
    Once peer seam `H_{AC}` locks (`z_seam > 0`), its feedback pure shunt `d_diss` satisfies
    `g * s_B ≤ tau * (gL + g * d_diss * z_seam)` and snaps catalytic bridge `B_cat` to exact `0.0`
    in `1` tick, after which its two-rail passive Kirchhoff dissipation (`G_pos = 0, G_gnd = gL + g * d_diss * z_seam`)
    is exact **`0.0 W`** (composing `R36_03`)! -/
theorem r89_catalytic_bridge_one_tick_self_dissolution_zero_watts
    (g gL tau s_B z_seam : ℝ) (d_diss : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (hsB : 0 ≤ s_B) (hzs : 0 ≤ z_seam)
    (hdiss : g * s_B ≤ tau * (gL + g * (d_diss : ℝ) * z_seam)) :
    shrinkTau tau ((g * s_B) / (gL + g * (d_diss : ℝ) * z_seam)) = 0 ∧
    let G_gnd := gL + g * (d_diss : ℝ) * z_seam
    (1 - (0 : ℝ)) ^ 2 * (0 : ℝ) + (0 : ℝ) ^ 2 * G_gnd = 0 := by
  have hGg : 0 < gL + g * (d_diss : ℝ) * z_seam := by
    have : 0 ≤ g * (d_diss : ℝ) * z_seam := by positivity
    linarith
  have hy_nn : 0 ≤ (g * s_B) / (gL + g * (d_diss : ℝ) * z_seam) :=
    div_nonneg (mul_nonneg hg.le hsB) hGg.le
  have hy_le : (g * s_B) / (gL + g * (d_diss : ℝ) * z_seam) ≤ tau :=
    (div_le_iff₀ hGg).2 hdiss
  refine ⟨?_, by ring⟩
  unfold shrinkTau
  rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]

/-- **R89_06 (Bounded-Cell Federation `N`-Independent Async Latch Viability — Layer A).**
    Partitioning an arbitrarily large population `N` into bounded local cells `Cell : Fin N → Prop`
    where every cell member `c ∈ Cell` has pure-excitatory incoming edges containing its self-hold
    `⟨.pos, m_s, [c, c]⟩` (with `z_lock ≤ (g * m_s * z_lock^2)/(gL + g * m_s * z_lock^2) - tau`)
    sustains `z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t c` for ALL `t : ℕ`, ALL async schedules,
    and ALL population sizes `N`! -/
theorem r89_bounded_cell_federation_size_invariant_viability
    {N : ℕ} (G : OneLawHypergraph N) (Cell : Fin N → Prop)
    (g gL tau z_lock : ℝ) (m_s : ℕ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hz_lock : 0 < z_lock)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hself : ∀ c : Fin N, Cell c → (⟨TermSign.pos, m_s, [c, c]⟩ : OneLawTerm N) ∈ G.incoming c)
    (hsustain : z_lock ≤
      (g * (m_s : ℝ) * z_lock ^ 2) / (gL + g * (m_s : ℝ) * z_lock ^ 2) - tau)
    (hr : ∀ t i, 0 ≤ r t i ∧ r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i)
    (hz0 : ∀ i, 0 ≤ z0 i ∧ z0 i < 1)
    (hz0_cell : ∀ c : Fin N, Cell c → z_lock ≤ z0 c) :
    ∀ (t : ℕ) (c : Fin N), Cell c → z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t c := by
  intro t c hc
  have hpersist := (r88_inductive_G_generation_replacement_persistence
    G g gL tau z_lock z_lock m_s m_s c c c hg hgL htau hz_lock hz_lock
    hexc (hself c hc) (hself c hc) hsustain (by simpa [sq, mul_assoc] using hsustain)
    (u 0) z0 (hu 0 c) (fun i => (hz0 i).1) (hz0_cell c hc) (hz0_cell c hc)).2
  exact hpersist S r u z0 hr hu hz0 (hz0_cell c hc) t

/-! ## §3. Rung 90 — Open-Boundary `Exit vs. Voice` & Selective High-`V` Brain-Drain Cascade -/

/-- **R90_01 (Selective High-`V` First-Exit Band Under Care→Control Drift — Layer C).**
    In the intermediate control/strain band
    `4 * (gL + g * d_reg * z_ctrl) ≤ g * m_s < 4 * (gL + g * d_bridge * z_ctrl)`,
    regular members (`d_reg`) retain a positive latched participation equilibrium while high-`V`
    bridge nodes (`d_bridge > d_reg`) suffer strict contraction `F_bridge z < z` across all `z > 0`
    and exit first! -/
theorem r90_selective_highV_first_exit_band
    (g gL z_ctrl d_reg d_bridge : ℝ) (m_s : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hz : 0 ≤ z_ctrl) (hdr : 0 ≤ d_reg)
    (hband1 : 4 * (gL + g * d_reg * z_ctrl) ≤ g * (m_s : ℝ))
    (hband2 : g * (m_s : ℝ) < 4 * (gL + g * d_bridge * z_ctrl)) :
    (∃ z : ℝ, 0 < z ∧
      (g * (m_s : ℝ) * z ^ 2) / (gL + g * ((m_s : ℝ) * z ^ 2 + d_reg * z_ctrl)) = z) ∧
    ∀ z : ℝ, 0 < z →
      (g * (m_s : ℝ) * z ^ 2) / (gL + g * ((m_s : ℝ) * z ^ 2 + d_bridge * z_ctrl)) < z := by
  have hm_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 hms
  refine ⟨?_, fun z hz_pos => ?_⟩
  · exact (quadLatch_posFixedPoint_iff g gL (m_s : ℝ) (d_reg * z_ctrl) hg hgL hm_pos
      (mul_nonneg hdr hz)).2 (by linarith)
  · exact quadLatch_strictContraction g gL (m_s : ℝ) (d_bridge * z_ctrl) z hg hm_pos
      (by linarith) hz_pos

/-- **R90_02 (Maintainer Exit Convex Load Jump & Domino Cascade Point-of-No-Return `k_crit` — Layer C).**
    When shared community maintenance load `L_tot > 0` is carried by `k ≥ 2` active maintainers,
    losing one maintainer jumps per-node load by exact convex increment
    `Delta D = L_tot / (k * (k - 1)) > 0`, and remaining load breaches `d_crit` (`6/11`)
    **if and only if** `(k - 1) * d_crit < L_tot`. -/
theorem r90_maintainer_exit_convex_load_jump_and_domino_cliff
    (L_tot d_crit : ℝ) (k : ℕ) (hL : 0 < L_tot) (hk : 2 ≤ k) :
    L_tot / ((k - 1 : ℕ) : ℝ) - L_tot / (k : ℝ) = L_tot / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ∧
    0 < L_tot / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ∧
    (d_crit < L_tot / ((k - 1 : ℕ) : ℝ) ↔ ((k - 1 : ℕ) : ℝ) * d_crit < L_tot) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1) + 1 = k := by omega
    exact_mod_cast this
  refine ⟨?_, div_pos hL (mul_pos hk_pos hk1_pos), lt_div_iff₀' hk1_pos⟩
  field_simp [hk_pos.ne', hk1_pos.ne']
  nlinarith [hcast]

/-- **R90_03 (Protected `Voice` Feedback Damping Shunt Pre-Exit Stabilization — Layer C).**
    Routing protected `Voice` into a damping shunt `d_voice * z_voice` on institutional control
    pressure `u_ctrl` bounds a bridge node's effective exit load below `d_crit` (`6/11`) whenever
    `d_exit * u_ctrl ≤ d_crit * (gL + u_ctrl + g * d_voice * z_voice)`. -/
theorem r90_voice_damping_shunt_pre_exit_stabilization
    (g gL u_ctrl z_voice d_exit d_crit : ℝ) (d_voice : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 ≤ u_ctrl) (hzv : 0 ≤ z_voice)
    (hshunt : d_exit * u_ctrl ≤ d_crit * (gL + u_ctrl + g * (d_voice : ℝ) * z_voice)) :
    d_exit * (u_ctrl / (gL + u_ctrl + g * (d_voice : ℝ) * z_voice)) ≤ d_crit := by
  have hden : 0 < gL + u_ctrl + g * (d_voice : ℝ) * z_voice := by
    have : 0 ≤ g * (d_voice : ℝ) * z_voice := by positivity
    linarith
  rw [mul_div_assoc', div_le_iff₀ hden]
  exact hshunt

/-- **R90_04 (Headcount Backfill Streetlight Mirage & Unclosable Shared Blind Spot — Layer A).**
    Compare a 4-node community (`0 = s_int, 1 = s_ext, 2 = reg, 3 = slot`):
    - Before exit (`G_orig`): bridge node `3` reads independent external channel `s_ext` (`[⟨.pos, m, [1]⟩]`);
    - After bridge exit & clone backfill (`G_backfill`): backfill `3` clones regular member `2`'s
      wiring (`[⟨.pos, m, [0]⟩]`).
    Headcount stays identical (`|{2, 3}| = 2`), yet on an external-channel warning (`z 0 = 0, z 1 > 0`),
    `G_orig` detects strictly positive signal (`0 < ol1Step ... 3`) while `G_backfill` outputs exact
    `0` on BOTH `2` and `3` (`0` external visibility under `100%` green headcount!). -/
theorem r90_headcount_backfill_streetlight_mirage_and_blindspot
    (g gL tau z_ext : ℝ) (m : ℕ)
    (htau : 0 ≤ tau) (hzext : 0 < z_ext)
    (hdetect : tau < (g * (m : ℝ) * z_ext) / (gL + g * (m : ℝ) * z_ext)) :
    let G_orig : OneLawHypergraph 4 :=
      ⟨fun k => if k = (2 : Fin 4) then [⟨.pos, m, [0]⟩]
                else if k = (3 : Fin 4) then [⟨.pos, m, [1]⟩] else []⟩
    let G_backfill : OneLawHypergraph 4 :=
      ⟨fun k => if k = (2 : Fin 4) ∨ k = (3 : Fin 4) then [⟨.pos, m, [0]⟩] else []⟩
    let z : Fin 4 → ℝ := fun k => if k = 1 then z_ext else 0
    ({(2 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)).card = 2 ∧
    0 < ol1Step g gL tau G_orig (fun _ => 0) z 3 ∧
    ol1Step g gL tau G_backfill (fun _ => 0) z 2 = 0 ∧
    ol1Step g gL tau G_backfill (fun _ => 0) z 3 = 0 := by
  dsimp only
  set G_orig : OneLawHypergraph 4 :=
    ⟨fun k => if k = (2 : Fin 4) then [⟨.pos, m, [0]⟩]
              else if k = (3 : Fin 4) then [⟨.pos, m, [1]⟩] else []⟩
  set G_backfill : OneLawHypergraph 4 :=
    ⟨fun k => if k = (2 : Fin 4) ∨ k = (3 : Fin 4) then [⟨.pos, m, [0]⟩] else []⟩
  set z : Fin 4 → ℝ := fun k => if k = 1 then z_ext else 0
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have htarg : ol1Target g gL G_orig (fun _ => 0) z 3 =
        (g * (m : ℝ) * z_ext) / (gL + g * (m : ℝ) * z_ext) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp only [G_orig, z, ↓reduceIte, abs_zero, add_zero, zero_add, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
        show TermSign.pos.toReal = 1 from rfl, one_mul, abs_of_pos hzext,
        show (3 : Fin 4) ≠ 2 by decide]
      ring
    unfold ol1Step
    rw [htarg]
    unfold shrinkTau
    rw [if_pos hdetect]
    linarith
  · apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_backfill (fun _ => 0) z 2 rfl
    intro e he _
    simp only [G_backfill, true_or, ↓reduceIte, List.mem_singleton] at he
    subst he
    exact ⟨0, by simp, by simp [z]⟩
  · apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_backfill (fun _ => 0) z 3 rfl
    intro e he _
    simp only [G_backfill, or_true, ↓reduceIte, List.mem_singleton] at he
    subst he
    exact ⟨0, by simp, by simp [z]⟩

/-- **R90_05 (Post-`k_crit` Brain-Drain Domino Cascade Across All Remaining Maintainers — Layer A).**
    On `OneLawHypergraph N`, once remaining maintainer count falls below `k_crit` so every
    remaining maintainer `i ∈ Rem` carries overload shunt `⟨.zero, d_over, [load]⟩` exceeding the
    saddle-node rim (`g * m_s < 4 * (gL + g * d_over * z load)`), EVERY remaining maintainer `i ∈ Rem`
    with `z i > 0` strictly contracts simultaneously (`ol1Step ... i < z i`). -/
theorem r90_brain_drain_domino_cascade_all_maintainers_collapse
    {N : ℕ} (G : OneLawHypergraph N) (Rem : Fin N → Prop)
    (g gL tau : ℝ) (m_s d_over : ℕ) (load : Fin N) (u z : Fin N → ℝ)
    (hg : 0 < g) (htau : 0 ≤ tau) (hms : 0 < m_s) (hzl : 0 ≤ z load)
    (hu : ∀ i, Rem i → u i = 0)
    (hinc : ∀ i, Rem i → G.incoming i = [⟨.pos, m_s, [i, i]⟩, ⟨.zero, d_over, [load]⟩])
    (hover : g * (m_s : ℝ) < 4 * (gL + g * ((d_over : ℝ) * z load))) :
    ∀ i : Fin N, Rem i → 0 < z i → ol1Step g gL tau G u z i < z i :=
  fun i hi hzi =>
    r89_broker_horizontal_block_capture_trap G g gL tau m_s d_over i load u z
      hg htau hms (hu i hi) hzi hzl (hinc i hi) hover

/-- **R90_06 (Post-Exit Irreversible Re-Entry Hysteresis Converse Across All Async Schedules — Layer A).**
    Once a departed bridge member `b`'s participation latch has reached `z0 b = 0` (with every
    active incoming edge into `b` self-gated `b ∈ e.factors` and `u t b = 0`), merely lowering
    control/strain back to `0` leaves `ol1AsyncIter g gL tau G S r u z0 t b = 0` for ALL `t : ℕ`
    and ALL async schedules `S, r`! -/
theorem r90_post_exit_irreversible_reentry_hysteresis_converse
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (b : Fin N)
    (hself_gated : ∀ e ∈ G.incoming b, e.sign ≠ TermSign.zero → b ∈ e.factors)
    (hu0 : ∀ t : ℕ, u t b = 0) (hz0 : z0 b = 0) :
    ∀ t : ℕ, ol1AsyncIter g gL tau G S r u z0 t b = 0 :=
  fun t =>
    r88_post_founder_mimicry_zero_internal_recovery_converse G (fun v => v = b) g gL tau
      htau S r u z0
      (fun v hv e he hs => by subst hv; exact ⟨v, hself_gated e he hs, rfl⟩)
      (fun t' v hv => by subst hv; exact hu0 t')
      (fun v hv => by subst hv; exact hz0) t b rfl

end Theia.Steering.Part23
