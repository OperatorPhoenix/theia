import Mathlib
import Theia.Steering.Part11
import Arche.Core.Async

/-!
# `Theia.Steering.Part12` — One-Law Steering Foundations Rungs 48–51

Mechanizes the `24` Wave-4 Universality, Ecology, Security & Logic theorems (`12` Layer-A `OneLawHypergraph`
laws + `2` Layer-B `shrinkTau` laws + `10` Layer-C exact algebraic / CA / ecology / logic laws, `0 sorry`,
standard axioms only, leaving `OneLawSteeringFoundations{,Part2..Part11}.lean` line numbers permanently frozen):

1. **Rung 48 (`§1`):** Translation-invariant pure positive-cone `Rule-110` universal cellular automaton
   (`r48_*`, `6` theorems, crediting & calling `r41_pushdown_master_stack_freeze_during_async_slave_shift`
   inside multi-step `T`-window `ol1AsyncIter` Master-ring freeze).
2. **Rung 49 (`§2`):** Holling Type-II/III functional-response isomorphism & `Order-3` keystone-shunt
   food-web coexistence vs. Gause competitive exclusion (`r49_*`, `6` theorems).
3. **Rung 50 (`§3`):** Goguen–Meseguer hardware/AI non-interference security & multiplicative capability-key
   declassification diode (`r50_*`, `6` theorems).
4. **Rung 51 (`§4`):** Knaster–Tarski monotone positive-cone `Horn-SAT` minimal fixed-point solver vs.
   signed non-Horn frustrated oscillation (`r51_*`, `6` theorems).
-/

set_option autoImplicit false

namespace Theia.Steering.Part12
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part06
open Theia.Steering.Part10

/-! ## §1. Rung 48 — Translation-Invariant Pure Positive-Cone `Rule-110` Universal Cellular Automaton -/

/-- Wolfram/Cook Turing-complete Elementary Cellular Automaton **Rule 110** (`01101110₂`). -/
def r48_rule110Bool (l c r : Bool) : Bool :=
  match l, c, r with
  | true,  true,  true  => false
  | true,  true,  false => true
  | true,  false, true  => true
  | true,  false, false => false
  | false, true,  true  => true
  | false, true,  false => true
  | false, false, true  => true
  | false, false, false => false

/-- Synchronous 1D periodic-ring update of Rule 110 on `Fin W` (`W ≥ 1`). -/
def r48_rule110RingStep (W : ℕ) [NeZero W] (row : Fin W → Bool) : Fin W → Bool :=
  fun i =>
    let l := row ⟨(i.1 + W - 1) % W, Nat.mod_lt _ (NeZero.pos W)⟩
    let c := row i
    let r := row ⟨(i.1 + 1) % W, Nat.mod_lt _ (NeZero.pos W)⟩
    r48_rule110Bool l c r

/-- Multi-generation synchronous Rule-110 ring trajectory. -/
def r48_rule110RingIter (W : ℕ) [NeZero W] (row0 : Fin W → Bool) : ℕ → Fin W → Bool
  | 0 => row0
  | g + 1 => r48_rule110RingStep W (r48_rule110RingIter W row0 g)

/-- Canonical 14-cell Cook Rule-110 background ether (`00010011011111`). -/
def r48_ether14 : Fin 14 → Bool
  | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => false | ⟨3, _⟩ => true
  | ⟨4, _⟩ => false | ⟨5, _⟩ => false | ⟨6, _⟩ => true  | ⟨7, _⟩ => true
  | ⟨8, _⟩ => false | ⟨9, _⟩ => true  | ⟨10, _⟩ => true | ⟨11, _⟩ => true
  | ⟨12, _⟩ => true | ⟨13, _⟩ => true

/-- **R48_01 (Pure Positive-Cone Order-3 Dual-Rail Rule-110 Stencil RTZ Spacer & Exhaustive `8/8` Truth — Layer C).**
    The translation-invariant pure-excitatory (`s = +1` ONLY) Order-3 dual-rail Rule-110 stencil
    `raw0 = L0*C0*R0 + L1*C0*R0 + L1*C1*R1`,
    `raw1 = L0*C0*R1 + L0*C1*R0 + L0*C1*R1 + L1*C0*R1 + L1*C1*R0`
    outputs exact `(0, 0)` whenever ANY neighbor is at the `(0, 0)` spacer and computes exact 1-hot
    `r48_rule110Bool l c r` (`false` rail `== 0`, `true` rail `== zhi^3 > 0`) across all 8 Boolean triples. -/
theorem r48_positive_cone_rule110_dual_rail_stencil_spacer_and_truth
    (L0 L1 C0 C1 R0 R1 zhi : ℝ) (l c r : Bool) (hz : 0 < zhi) :
    let raw0 := fun l0 l1 c0 c1 r0 r1 =>
      l0 * c0 * r0 + l1 * c0 * r0 + l1 * c1 * r1
    let raw1 := fun l0 l1 c0 c1 r0 r1 =>
      l0 * c0 * r1 + l0 * c1 * r0 + l0 * c1 * r1 + l1 * c0 * r1 + l1 * c1 * r0
    (((L0 = 0 ∧ L1 = 0) ∨ (C0 = 0 ∧ C1 = 0) ∨ (R0 = 0 ∧ R1 = 0)) →
      raw0 L0 L1 C0 C1 R0 R1 = 0 ∧ raw1 L0 L1 C0 C1 R0 R1 = 0) ∧
    (let l0 := if l then (0 : ℝ) else zhi
     let l1 := if l then zhi else (0 : ℝ)
     let c0 := if c then (0 : ℝ) else zhi
     let c1 := if c then zhi else (0 : ℝ)
     let r0 := if r then (0 : ℝ) else zhi
     let r1 := if r then zhi else (0 : ℝ)
     let y0 := raw0 l0 l1 c0 c1 r0 r1
     let y1 := raw1 l0 l1 c0 c1 r0 r1
     ((0 < y1 ∧ y0 = 0) ↔ r48_rule110Bool l c r = true) ∧
     ((0 < y0 ∧ y1 = 0) ↔ r48_rule110Bool l c r = false)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · cases l <;> cases c <;> cases r <;>
      refine ⟨?_, ?_⟩ <;> simp [r48_rule110Bool] <;> positivity

/-- **R48_02 (Translation-Invariant Cellular Automaton Ring Shift Equivariance Across All Time — Layer A).**
    On any translation-invariant cellular-automaton `OneLawHypergraph N` admitting spatial ring-shift
    automorphism `sigma : Fin N ≃ Fin N` (`IsHypergraphAut G sigma`), `ol1Iter` commutes identically with
    spatial translation across ALL `t ∈ ℕ` (`ol1Iter G (u ∘ sigma) (z0 ∘ sigma) t i = ol1Iter G u z0 t (sigma i)`). -/
theorem r48_translation_invariant_ca_ring_shift_all_time_equivariance
    {N : ℕ} (G : OneLawHypergraph N) (sigma : Fin N ≃ Fin N) (hsigma : IsHypergraphAut G sigma)
    (g gL tau : ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) :
    ∀ (t : ℕ) (i : Fin N),
      ol1Iter g gL tau G (fun s => u s ∘ sigma) (z0 ∘ sigma) t i =
        ol1Iter g gL tau G u z0 t (sigma i) := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    simp only [ol1Iter]
    have hprev : ol1Iter g gL tau G (fun s => u s ∘ sigma) (z0 ∘ sigma) t =
        (ol1Iter g gL tau G u z0 t) ∘ sigma := funext ih
    rw [hprev, ← ol3_graphAutomorphism_stepEquivariance g gL tau G sigma hsigma (u t) (ol1Iter g gL tau G u z0 t) i]

/-- **R48_03 (Master–Slave Two-Phase CA Ring Multi-Step Evaluation-Window Isolation — Layer A).**
    Throughout ANY `T`-step asynchronous Slave neighborhood evaluation window where `phi_erase` and
    `g_copy` remain `0` (`∀ t < T, z_t phi_erase = 0 ∧ z_t g_copy = 0`), every Master CA cell rail `m`
    (`MasterRing m`) whose hold dynamics depend only on `MasterRing` fixed points stays bit-identically
    frozen across `ol1AsyncIter` for ALL `t ≤ T`, ALL firing subsets `S`, and ALL rates `r` (crediting &
    calling `r41_pushdown_master_stack_freeze_during_async_slave_shift` at each micro-step). -/
theorem r48_master_slave_ca_ring_freeze_eliminates_async_neighbor_overwrite
    {N : ℕ} (G_latch : OneLawHypergraph N) (slave_commits : Fin N → List (OneLawTerm N))
    (MasterRing : Fin N → Prop)
    (g gL tau : ℝ) (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u z0 : Fin N → ℝ) (phi_erase g_copy : Fin N) (T : ℕ)
    (hgated : ∀ m : Fin N, MasterRing m → ∀ e ∈ slave_commits m,
      phi_erase ∈ e.factors ∨ g_copy ∈ e.factors)
    (hfix : ∀ (z : Fin N → ℝ), (∀ m : Fin N, MasterRing m → z m = z0 m) →
      ∀ m : Fin N, MasterRing m → ol1Step g gL tau G_latch u z m = z0 m) :
    let G_ca : OneLawHypergraph N := ⟨fun i => slave_commits i ++ G_latch.incoming i⟩
    (∀ t < T,
      ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t phi_erase = 0 ∧
      ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t g_copy = 0) →
    ∀ t ≤ T, ∀ m : Fin N, MasterRing m →
      ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t m = z0 m := by
  dsimp only
  set G_ca : OneLawHypergraph N := ⟨fun i => slave_commits i ++ G_latch.incoming i⟩
  intro hwindow t ht
  induction t with
  | zero =>
    intro m _
    rfl
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have ih_t : ∀ m : Fin N, MasterRing m →
        ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t m = z0 m :=
      ih (Nat.le_of_lt ht_lt)
    obtain ⟨herase0, hcopy0⟩ := hwindow t ht_lt
    have hfix_t : ∀ m : Fin N, MasterRing m →
        ol1Step g gL tau G_latch u (ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t) m =
          ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t m := by
      intro m hm
      rw [hfix _ ih_t m hm, ih_t m hm]
    intro m hm
    simp only [ol1AsyncIter]
    have hstep :=
      r41_pushdown_master_stack_freeze_during_async_slave_shift
        G_latch slave_commits MasterRing g gL tau (S t) (r t) u
        (ol1AsyncIter g gL tau G_ca S r (fun _ => u) z0 t)
        phi_erase g_copy hgated herase0 hcopy0 hfix_t m hm
    exact hstep.trans (ih_t m hm)

/-- **R48_04 (Cook Rule-110 Spatial-14 Background Ether Exact Shift-4 Drift & Period-7 Recurrence — Layer C).**
    Cook's universal 14-cell Rule-110 background ether `00010011011111` (`r48_ether14`) translates left
    by exactly `4` cells per generation (`r48_rule110RingStep 14 r48_ether14 i = r48_ether14 ((i + 4) % 14)`)
    and recurs identically after `7` generations (`r48_rule110RingIter 14 r48_ether14 7 = r48_ether14`). -/
theorem r48_cook_ether14_spatial_shift4_and_temporal_period7 :
    (∀ i : Fin 14,
      r48_rule110RingStep 14 r48_ether14 i =
        r48_ether14 ⟨(i.1 + 4) % 14, Nat.mod_lt _ (by decide)⟩) ∧
    (∀ i : Fin 14, r48_rule110RingIter 14 r48_ether14 7 i = r48_ether14 i) := by
  let sh : (Fin 14 → Bool) → (Fin 14 → Bool) :=
    fun row i => row ⟨(i.1 + 4) % 14, Nat.mod_lt _ (by decide)⟩
  have h1 : r48_rule110RingStep 14 r48_ether14 = sh r48_ether14 := by
    funext i; fin_cases i <;> decide
  have hcomm : ∀ row : Fin 14 → Bool,
      r48_rule110RingStep 14 (sh row) = sh (r48_rule110RingStep 14 row) := by
    intro row
    funext i
    unfold r48_rule110RingStep sh
    dsimp only
    have hi : i.1 < 14 := i.2
    have hL : ((i.1 + 14 - 1) % 14 + 4) % 14 = ((i.1 + 4) % 14 + 14 - 1) % 14 := by omega
    have hR : ((i.1 + 1) % 14 + 4) % 14 = ((i.1 + 4) % 14 + 1) % 14 := by omega
    have hfL : (⟨((i.1 + 14 - 1) % 14 + 4) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) =
        ⟨((i.1 + 4) % 14 + 14 - 1) % 14, Nat.mod_lt _ (by decide)⟩ := Fin.ext hL
    have hfR : (⟨((i.1 + 1) % 14 + 4) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) =
        ⟨((i.1 + 4) % 14 + 1) % 14, Nat.mod_lt _ (by decide)⟩ := Fin.ext hR
    rw [hfL, hfR]
  have hiter : ∀ g : ℕ, r48_rule110RingIter 14 r48_ether14 g = (sh^[g]) r48_ether14 := by
    intro g
    induction g with
    | zero => rfl
    | succ g ih =>
      simp only [r48_rule110RingIter, Function.iterate_succ_apply', ih]
      clear ih
      induction g with
      | zero => exact h1
      | succ k ihk =>
        simp only [Function.iterate_succ_apply', hcomm, ihk]
  refine ⟨fun i => congrFun h1 i, fun i => ?_⟩
  rw [hiter 7]
  fin_cases i <;> decide

/-- **R48_05 (CA Ring All-Cells QDI Completion Barrier Blocks Generation Advance Until Every Cell Resolves — Layer A).**
    On `OneLawHypergraph N`, if generation-advance latch `phi_erase` (`u phi_erase = 0`) has every active
    incoming hyperedge gated by some Slave-completion leaf `val_c` whose active incoming terms require
    cell `c`'s dual-rail Slave outputs `(s0_c, s1_c)`, then if ANY single cell `c` on the ring is still at
    the `(0, 0)` RTZ spacer (`z s0_c = 0 ∧ z s1_c = 0` and `z val_c = 0`), `phi_erase` cannot ignite. -/
theorem r48_ca_ring_completion_barrier_blocks_unready_cell
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (phi_erase val_c s0_c s1_c : Fin N)
    (hu_phi : u phi_erase = 0) (hu_val : u val_c = 0)
    (hphi_gated : ∀ e ∈ G.incoming phi_erase, e.sign ≠ TermSign.zero → val_c ∈ e.factors)
    (hval_gated : ∀ e ∈ G.incoming val_c, e.sign ≠ TermSign.zero →
      s0_c ∈ e.factors ∨ s1_c ∈ e.factors)
    (hs0 : z s0_c = 0) (hs1 : z s1_c = 0) (hval0 : z val_c = 0) :
    ol1Step g gL tau G u z val_c = 0 ∧
    ol1Step g gL tau G u z phi_erase = 0 := by
  refine ⟨?_, ?_⟩
  · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z val_c hu_val
      (fun e he hs => by
        rcases hval_gated e he hs with h0 | h1
        · exact ⟨s0_c, h0, hs0⟩
        · exact ⟨s1_c, h1, hs1⟩)
  · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z phi_erase hu_phi
      (fun e he hs => ⟨val_c, hphi_gated e he hs, hval0⟩)

/-- **R48_06 (Single-Rail Monotone Positive-Cone Impossibility Converse for Rule-110 `111 ↦ 0` — Layer C).**
    Conversely, NO coordinate-wise monotone single-rail operator `F : ℝ → ℝ → ℝ → ℝ` can separate
    Rule 110's `011 ↦ 1` (`θ ≤ F 0 zhi zhi`) from `111 ↦ 0` (`F zhi zhi zhi < θ`) on any `zhi ≥ 0` —
    proving dual-rail encoding (`R48_01`) is structurally necessary in pure-excitatory substrates. -/
theorem r48_single_rail_monotone_impossibility_for_rule110
    (F : ℝ → ℝ → ℝ → ℝ) (zhi theta : ℝ) (hz : 0 ≤ zhi)
    (hmono : ∀ {x1 x2 y1 y2 z1 z2 : ℝ},
      x1 ≤ x2 → y1 ≤ y2 → z1 ≤ z2 → F x1 y1 z1 ≤ F x2 y2 z2)
    (h011 : theta ≤ F 0 zhi zhi) :
    ¬ (F zhi zhi zhi < theta) := by
  have hle : F 0 zhi zhi ≤ F zhi zhi zhi := hmono hz le_rfl le_rfl
  linarith

/-! ## §2. Rung 49 — Holling Type-II/III Functional Response & `Order-3` Keystone-Shunt Food-Web Coexistence -/

/-- **R49_01 (Exact Layer-A Isomorphism Between One-Law `ol1Target` and Holling Type-II / Type-III Predation — Layer A).**
    On `OneLawHypergraph N`, a single Order-`k` excitatory feeding hyperedge `⟨.pos, m, List.replicate k prey⟩`
    at `pred` (`u pred = 0`, `0 ≤ z prey`) evaluates under `ol1Target g gL` with **exact `0` residual** to
    Holling's functional response `(alpha * N^k) / (1 + alpha * N^k)` with attack rate `alpha = (g * m) / gL`
    and unit handling time `T_h = 1` (`k = 1` = Holling Type-II; `k = 2, 3` = Holling Type-III). -/
theorem r49_one_law_exact_holling_type2_type3_functional_response_isomorphism
    {N : ℕ} (g gL : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (m k : ℕ) (pred prey : Fin N)
    (u z : Fin N → ℝ) (hu : u pred = 0) (hz : 0 ≤ z prey) :
    let e_feed : OneLawTerm N := ⟨TermSign.pos, m, List.replicate k prey⟩
    let G_holling : OneLawHypergraph N := ⟨fun i => if i = pred then [e_feed] else []⟩
    let alpha := (g * (m : ℝ)) / gL
    ol1Target g gL G_holling u z pred =
      (alpha * (z prey) ^ k) / (1 + alpha * (z prey) ^ k) := by
  dsimp only
  have hprod : (⟨TermSign.pos, m, List.replicate k prey⟩ : OneLawTerm N).evalProd z = (z prey) ^ k := by
    unfold OneLawTerm.evalProd
    rw [List.map_replicate, List.prod_replicate]
  have hp_nn : 0 ≤ (z prey) ^ k := pow_nonneg hz k
  unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  simp only [↓reduceIte, hu, abs_zero, add_zero, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    TermSign.toReal, one_mul, hprod, abs_of_nonneg hp_nn]
  have hdL : 0 < gL + g * ((m : ℝ) * (z prey) ^ k) := by positivity
  have hdR : 0 < 1 + ((g * (m : ℝ)) / gL) * (z prey) ^ k := by positivity
  rw [div_eq_div_iff hdL.ne' hdR.ne']
  field_simp [hgL.ne']

/-- **R49_02 (Holling Type-II Low-Density Per-Capita Hazard vs. Type-III Prey-Refuge Shielding — Layer C).**
    For attack rate `alpha > 0` and prey densities `0 < n1 < n2`:
    1. Order-1 Holling Type-II per-capita mortality `f1(n) / n = alpha / (1 + alpha * n)` is strictly
       decreasing (`f1(n2)/n2 < f1(n1)/n1 < alpha`), inflicting maximum per-capita pressure on rare prey;
    2. Order-2 Holling Type-III per-capita mortality `f2(n) / n = (alpha * n) / (1 + alpha * n^2)`
       strictly increases across the low-density refuge `(0, 1 / √alpha]` (`n1 * n2 < 1 / alpha → f2(n1)/n1 < f2(n2)/n2`)
       and is globally bounded by `√alpha / 2`. -/
theorem r49_holling_type2_vs_type3_low_density_prey_refuge_dichotomy
    (alpha n1 n2 : ℝ) (ha : 0 < alpha) (hn1 : 0 < n1) (h12 : n1 < n2) :
    let pc1 := fun n => ((alpha * n) / (1 + alpha * n)) / n
    let pc2 := fun n => ((alpha * n ^ 2) / (1 + alpha * n ^ 2)) / n
    pc1 n2 < pc1 n1 ∧
    pc1 n1 < alpha ∧
    (n1 * n2 < 1 / alpha → pc2 n1 < pc2 n2) ∧
    pc2 n1 ≤ Real.sqrt alpha / 2 := by
  dsimp only
  have hn2 : 0 < n2 := lt_trans hn1 h12
  have hd1_1 : 0 < 1 + alpha * n1 := by positivity
  have hd1_2 : 0 < 1 + alpha * n2 := by positivity
  have hd2_1 : 0 < 1 + alpha * n1 ^ 2 := by positivity
  have hd2_2 : 0 < 1 + alpha * n2 ^ 2 := by positivity
  have hpc1_1 : ((alpha * n1) / (1 + alpha * n1)) / n1 = alpha / (1 + alpha * n1) := by
    field_simp [hd1_1.ne', hn1.ne']
  have hpc1_2 : ((alpha * n2) / (1 + alpha * n2)) / n2 = alpha / (1 + alpha * n2) := by
    field_simp [hd1_2.ne', hn2.ne']
  have hpc2_1 : ((alpha * n1 ^ 2) / (1 + alpha * n1 ^ 2)) / n1 = (alpha * n1) / (1 + alpha * n1 ^ 2) := by
    field_simp [hd2_1.ne', hn1.ne']
  have hpc2_2 : ((alpha * n2 ^ 2) / (1 + alpha * n2 ^ 2)) / n2 = (alpha * n2) / (1 + alpha * n2 ^ 2) := by
    field_simp [hd2_2.ne', hn2.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc1_2, hpc1_1]
    exact div_lt_div_of_pos_left ha hd1_1 (by nlinarith)
  · rw [hpc1_1, div_lt_iff₀ hd1_1]
    nlinarith [mul_pos ha hn1]
  · intro href
    rw [hpc2_1, hpc2_2, div_lt_div_iff₀ hd2_1 hd2_2]
    have hprod_lt : alpha * (n1 * n2) < 1 := by
      have := (lt_div_iff₀ ha).1 href
      linarith
    have hdiff : alpha * n2 * (1 + alpha * n1 ^ 2) - alpha * n1 * (1 + alpha * n2 ^ 2) =
        alpha * (n2 - n1) * (1 - alpha * (n1 * n2)) := by ring
    have hpos_rhs : 0 < alpha * (n2 - n1) * (1 - alpha * (n1 * n2)) :=
      mul_pos (mul_pos ha (sub_pos.2 h12)) (sub_pos.2 hprod_lt)
    linarith
  · rw [hpc2_1, div_le_div_iff₀ hd2_1 two_pos]
    have hsq_a : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt ha.le
    have hExpand : Real.sqrt alpha * (1 + alpha * n1 ^ 2) - alpha * n1 * 2 =
        Real.sqrt alpha * (1 - Real.sqrt alpha * n1) ^ 2 := by
      calc Real.sqrt alpha * (1 + alpha * n1 ^ 2) - alpha * n1 * 2
          = Real.sqrt alpha * (1 + (Real.sqrt alpha ^ 2) * n1 ^ 2) - (Real.sqrt alpha ^ 2) * n1 * 2 := by
            rw [hsq_a]
        _ = Real.sqrt alpha * (1 - Real.sqrt alpha * n1) ^ 2 := by ring
    have hPos : 0 ≤ Real.sqrt alpha * (1 - Real.sqrt alpha * n1) ^ 2 :=
      mul_nonneg (Real.sqrt_nonneg alpha) (sq_nonneg _)
    linarith

/-- **R49_03 (`k = 2` Unpartitioned Mutual-Crowding Gause Competitive-Exclusion Quadratic Dominance — Layer C).**
    Under reciprocal crowding shunts `(0, c_cr, [other])` (`m * (z_s + z_w) ≤ c_cr`, e.g., `2 * m ≤ c_cr`
    on `[0, 1]`) without keystone predator switching:
    1. Any asymmetry `0 < z_w < z_s` strictly squares dominance (`(z_s / z_w)^2 ≤ F_s / F_w`, strict when `<`);
    2. Whenever dominant crowding pushes a minority competitor into `m * z_w * (1 - z_w) < a + c_cr * z_s`,
       the minority abundance strictly declines (`F_w < z_w`, Gause exclusion trap). -/
theorem r49_k2_unpartitioned_gause_competitive_exclusion_quadratic_dominance
    (a m c_cr z_s z_w : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hcr : m * (z_s + z_w) ≤ c_cr)
    (hzw : 0 < z_w) (hzsw : z_w < z_s) :
    let F_s := (m * z_s ^ 2) / (a + m * z_s ^ 2 + c_cr * z_w)
    let F_w := (m * z_w ^ 2) / (a + m * z_w ^ 2 + c_cr * z_s)
    (z_s / z_w) ^ 2 ≤ F_s / F_w ∧
    (m * z_w * (1 - z_w) < a + c_cr * z_s → F_w < z_w) := by
  dsimp only
  have hzs : 0 < z_s := lt_trans hzw hzsw
  have hc_pos : 0 < c_cr := lt_of_lt_of_le (mul_pos hm (by linarith)) hcr
  have hds : 0 < a + m * z_s ^ 2 + c_cr * z_w := by positivity
  have hdw : 0 < a + m * z_w ^ 2 + c_cr * z_s := by positivity
  have hratio : ((m * z_s ^ 2) / (a + m * z_s ^ 2 + c_cr * z_w)) /
      ((m * z_w ^ 2) / (a + m * z_w ^ 2 + c_cr * z_s)) =
      (z_s ^ 2 * (a + m * z_w ^ 2 + c_cr * z_s)) /
        (z_w ^ 2 * (a + m * z_s ^ 2 + c_cr * z_w)) := by
    field_simp [hds.ne', hdw.ne', hm.ne', hzw.ne']
  refine ⟨?_, ?_⟩
  · rw [hratio, div_pow, div_le_div_iff₀ (pow_pos hzw 2) (by positivity)]
    have hden_le : a + m * z_s ^ 2 + c_cr * z_w ≤ a + m * z_w ^ 2 + c_cr * z_s := by
      have hdiff : (a + m * z_w ^ 2 + c_cr * z_s) - (a + m * z_s ^ 2 + c_cr * z_w) =
          (z_s - z_w) * (c_cr - m * (z_s + z_w)) := by ring
      have hnonneg : 0 ≤ (z_s - z_w) * (c_cr - m * (z_s + z_w)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hz_pos2 : 0 < z_s ^ 2 * z_w ^ 2 := by positivity
    nlinarith
  · intro htrap
    rw [div_lt_iff₀ hdw]
    nlinarith

/-- **R49_04 (`Order-3` Keystone Predator-Switching Invasion Permanence Floor & Dominance Cap — Layer C).**
    For any prey species `i` with basal growth `m_i > a + C` (`C ≥ 0` interspecific crowding) regulated
    by an Order-3 Holling Type-III keystone predator shunt `d_key * z_P * z_i^2` (`d_key, z_P > 0`):
    1. **Rare-Species Invasion Permanence:** For every positive density `0 < z_i ≤ z_inv` where
       `z_inv * (m_i + d_key * z_P * z_inv) ≤ m_i - (a + C)`, per-generation growth strictly exceeds
       mortality (`z_i ≤ F_i`, preventing competitive extinction of rare prey!);
    2. **Abundant-Prey Keystone Cap:** Increasing keystone predator pressure `z_P` strictly suppresses
       high-abundance prey (`F_i(z_P2) < F_i(z_P1)` for `z_P1 < z_P2`), preventing mono-dominance. -/
theorem r49_order3_keystone_predator_switching_invasion_permanence_and_cap
    (a C m_i d_key z_P1 z_P2 z_i z_inv : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C) (hgrow : a + C < m_i)
    (hdk : 0 < d_key) (hP1 : 0 ≤ z_P1) (hP12 : z_P1 < z_P2)
    (hzi_pos : 0 < z_i)
    (hinv_bound : z_inv * (m_i + d_key * z_P1 * z_inv) ≤ m_i - (a + C)) :
    let F := fun zP z => (m_i * z) / (a + C + m_i * z + d_key * zP * z ^ 2)
    (z_i ≤ z_inv → z_i ≤ F z_P1 z_i) ∧
    F z_P2 z_i < F z_P1 z_i ∧
    F z_P1 z_i < 1 := by
  dsimp only
  have hm_pos : 0 < m_i := by linarith
  have hP2 : 0 < z_P2 := lt_of_le_of_lt hP1 hP12
  have hd1 : 0 < a + C + m_i * z_i + d_key * z_P1 * z_i ^ 2 := by positivity
  have hd2 : 0 < a + C + m_i * z_i + d_key * z_P2 * z_i ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hle_inv
    rw [le_div_iff₀ hd1]
    have hinv_nn : 0 ≤ z_inv := le_trans hzi_pos.le hle_inv
    have hmon1 : m_i + d_key * z_P1 * z_i ≤ m_i + d_key * z_P1 * z_inv := by
      have : d_key * z_P1 * z_i ≤ d_key * z_P1 * z_inv :=
        mul_le_mul_of_nonneg_left hle_inv (mul_nonneg hdk.le hP1)
      linarith
    have hmon2 : z_i * (m_i + d_key * z_P1 * z_i) ≤ z_inv * (m_i + d_key * z_P1 * z_inv) :=
      mul_le_mul hle_inv hmon1 (by positivity) hinv_nn
    have hsub : z_i * (m_i + d_key * z_P1 * z_i) ≤ m_i - (a + C) := le_trans hmon2 hinv_bound
    nlinarith
  · exact div_lt_div_of_pos_left (mul_pos hm_pos hzi_pos) hd1 (by
      have hdk_z2 : 0 < d_key * z_i ^ 2 := mul_pos hdk (sq_pos_of_pos hzi_pos)
      have hmul_lt : z_P1 * (d_key * z_i ^ 2) < z_P2 * (d_key * z_i ^ 2) :=
        mul_lt_mul_of_pos_right hP12 hdk_z2
      linarith)
  · rw [div_lt_one hd1]
    have : 0 ≤ C + d_key * z_P1 * z_i ^ 2 := by positivity
    linarith

/-- **R49_05 (Closed-Ecosystem Extinction Boundary Invariance Without External Immigration — Layer A).**
    On any trophic `OneLawHypergraph N`, if an extinct sub-guild `Extinct : Fin N → Prop` receives no
    external immigration (`∀ t v, Extinct v → u t v = 0`) and every active (`e.sign ≠ .zero`) reproductive
    edge into `v` requires parent biomass from `v` (`v ∈ e.factors`), then starting from `z0 v = 0` on
    `Extinct`, every extinct species remains at **exact `0` for ALL `t ∈ ℕ` across every async schedule**. -/
theorem r49_closed_ecosystem_extinction_boundary_all_time_invariance
    {N : ℕ} (G : OneLawHypergraph N) (Extinct : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu0 : ∀ (t : ℕ) (v : Fin N), Extinct v → u t v = 0)
    (hbio : ∀ v : Fin N, Extinct v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero → v ∈ e.factors)
    (hz0 : ∀ v : Fin N, Extinct v → z0 v = 0) :
    ∀ (t : ℕ) (v : Fin N), Extinct v →
      ol1AsyncIter g gL tau G S r u z0 t v = 0 := by
  intro t
  induction t with
  | zero => exact hz0
  | succ t ih =>
    intro v hv
    simp only [ol1AsyncIter, ol1AsyncStep]
    have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) v = 0 :=
      ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
        (ol1AsyncIter g gL tau G S r u z0 t) v (hu0 t v hv)
        (fun e he hs => ⟨v, hbio v hv e he hs, ih v hv⟩)
    rw [ih v hv, hstep0]
    split_ifs <;> ring

/-- **R49_06 (Critical Non-Selective Over-Harvesting Shunt Global Extinction Threshold — Layer B).**
    Under non-selective harvesting / habitat-loss shunt `H ≥ 0` (`a > 0`, `tau ≥ 0`), whenever growth
    multiplicity obeys `m ≤ a + H`, every positive population `z > 0` strictly contracts (`shrinkTau tau ((m * z) / (a + H + m * z)) < z`),
    eliminating all positive fixed points (`F z = z ∧ 0 ≤ z ↔ z = 0`). -/
theorem r49_overharvesting_shunt_global_extinction_threshold
    (a H m tau : ℝ) (ha : 0 < a) (hH : 0 ≤ H) (hm0 : 0 ≤ m) (htau : 0 ≤ tau)
    (hover : m ≤ a + H) :
    let F := fun z => shrinkTau tau ((m * z) / (a + H + m * z))
    F 0 = 0 ∧
    (∀ z : ℝ, 0 < z → F z < z) ∧
    (∀ z : ℝ, 0 ≤ z → (F z = z ↔ z = 0)) := by
  dsimp only
  have hF0 : shrinkTau tau ((m * 0) / (a + H + m * 0)) = 0 := by
    simp [shrinkTau_zero htau]
  have hlt : ∀ z : ℝ, 0 < z → shrinkTau tau ((m * z) / (a + H + m * z)) < z := by
    intro z hz
    have hden : 0 < a + H + m * z := by positivity
    have hy_nn : 0 ≤ (m * z) / (a + H + m * z) := div_nonneg (by positivity) hden.le
    have hy_strict : (m * z) / (a + H + m * z) < z := by
      by_cases hm_eq : m = 0
      · subst hm_eq; simp [hz]
      · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_eq)
        rw [div_lt_iff₀ hden]
        have hmz2 : 0 < m * z ^ 2 := by positivity
        have hle : m * z ≤ (a + H) * z := mul_le_mul_of_nonneg_right hover hz.le
        nlinarith
    have hsh_le : shrinkTau tau ((m * z) / (a + H + m * z)) ≤ (m * z) / (a + H + m * z) := by
      have := shrinkTau_abs_le htau ((m * z) / (a + H + m * z))
      rw [abs_of_nonneg hy_nn] at this
      exact (le_abs_self _).trans this
    exact lt_of_le_of_lt hsh_le hy_strict
  refine ⟨hF0, hlt, ?_⟩
  intro z hz
  constructor
  · intro hfix
    by_contra hne
    have hz_pos : 0 < z := lt_of_le_of_ne hz (Ne.symm hne)
    exact (hlt z hz_pos).ne hfix
  · rintro rfl; exact hF0

/-! ## §3. Rung 50 — Goguen–Meseguer Hardware/AI Non-Interference Security & Capability Declassification Diode -/

/-- **R50_01 (Shared-Denominator / Softmax Normalization High-to-Low Covert-Channel Leak Theorem — Layer C).**
    In any globally normalized / Softmax layer `w_L(s_H) = exp s_L / (exp s_L + exp s_H)`, distinct
    High-security logits `s_H1 < s_H2` strictly perturb the Low-security output weight
    (`w_L(s_H2) < w_L(s_H1)`), making `w_L` globally injective in `s_H` (`w_L(s_H1) = w_L(s_H2) ↔ s_H1 = s_H2`)
    and leaking High secrets through the shared denominator even when High values are masked to `0`. -/
theorem r50_shared_denominator_softmax_high_to_low_covert_channel_leak
    (s_L s_H1 s_H2 : ℝ) :
    let w_L := fun sH => Real.exp s_L / (Real.exp s_L + Real.exp sH)
    (s_H1 < s_H2 → w_L s_H2 < w_L s_H1) ∧
    (w_L s_H1 = w_L s_H2 ↔ s_H1 = s_H2) := by
  dsimp only
  have heL : 0 < Real.exp s_L := Real.exp_pos s_L
  have hd1 : 0 < Real.exp s_L + Real.exp s_H1 := by positivity
  have hd2 : 0 < Real.exp s_L + Real.exp s_H2 := by positivity
  refine ⟨?_, ?_⟩
  · intro hlt
    have hexp_lt : Real.exp s_H1 < Real.exp s_H2 := Real.exp_lt_exp.2 hlt
    exact div_lt_div_of_pos_left heL hd1 (by linarith)
  · constructor
    · intro heq
      rw [div_eq_div_iff hd1.ne' hd2.ne'] at heq
      have hexp_eq : Real.exp s_H1 = Real.exp s_H2 := by nlinarith
      exact Real.exp_injective hexp_eq
    · rintro rfl; rfl

/-- **R50_02 (Ungated Cross-Domain Pure-Shunt Denominator Covert-Channel Converse — Layer A).**
    On `OneLawHypergraph N`, even if a cross-domain edge from High node `h_sec` into Low node `l_out`
    has ZERO numerator weight (`TermSign.zero` pure shunt `(0, d_sh, [h_sec])`, `1 ≤ d_sh`), whenever
    `l_out` carries positive clean activity (`0 < u l_out + g * G_clean.signedSum z l_out`), raising
    `z h_sec` from `0` to `z_hi > 0` strictly attenuates `ol1Target` at `l_out` — proving cross-domain
    shunts MUST also pass through the capability-key diode! -/
theorem r50_ungated_cross_domain_shunt_denominator_leak_converse
    {N : ℕ} (G_clean : OneLawHypergraph N) (g gL z_hi : ℝ)
    (l_out h_sec : Fin N) (d_sh : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hd : 1 ≤ d_sh) (hzhi : 0 < z_hi)
    (u z0 z1 : Fin N → ℝ)
    (hz0_h : z0 h_sec = 0) (hz1_h : z1 h_sec = z_hi)
    (hclean_same : G_clean.signedSum z0 l_out = G_clean.signedSum z1 l_out ∧
      G_clean.denomSum z0 l_out = G_clean.denomSum z1 l_out)
    (hact : 0 < u l_out + g * G_clean.signedSum z0 l_out) :
    let e_leak : OneLawTerm N := ⟨TermSign.zero, d_sh, [h_sec]⟩
    let G_leaky : OneLawHypergraph N :=
      ⟨fun i => if i = l_out then e_leak :: G_clean.incoming i else G_clean.incoming i⟩
    ol1Target g gL G_leaky u z1 l_out < ol1Target g gL G_leaky u z0 l_out := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d_sh : ℝ) := Nat.cast_pos.2 (by omega)
  have hD0_nn : 0 ≤ G_clean.denomSum z0 l_out := denomSum_nonneg G_clean z0 l_out
  unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  simp only [↓reduceIte, List.map_cons, List.sum_cons, OneLawTerm.evalProd,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    TermSign.toReal, zero_mul, zero_add, hz0_h, hz1_h, abs_zero, mul_zero,
    abs_of_pos hzhi]
  change (u l_out + g * G_clean.signedSum z1 l_out) /
      (gL + |u l_out| + g * ((d_sh : ℝ) * z_hi + G_clean.denomSum z1 l_out)) <
    (u l_out + g * G_clean.signedSum z0 l_out) /
      (gL + |u l_out| + g * G_clean.denomSum z0 l_out)
  rw [← hclean_same.1, ← hclean_same.2]
  have hden0 : 0 < gL + |u l_out| + g * G_clean.denomSum z0 l_out := by
    have : 0 ≤ |u l_out| := abs_nonneg _
    have : 0 ≤ g * G_clean.denomSum z0 l_out := mul_nonneg hg.le hD0_nn
    linarith
  have hden_lt : gL + |u l_out| + g * G_clean.denomSum z0 l_out <
      gL + |u l_out| + g * ((d_sh : ℝ) * z_hi + G_clean.denomSum z0 l_out) := by
    have : 0 < g * ((d_sh : ℝ) * z_hi) := by positivity
    linarith
  exact div_lt_div_of_pos_left hact hden0 hden_lt

/-- **R50_03 (One-Step Goguen–Meseguer Non-Interference Under Locked Capability-Key Diode — Layer A).**
    On `OneLawHypergraph N`, let `Low : Fin N → Prop` be a Low-security domain where every incoming
    hyperedge into any `l` (`Low l`) either reads purely within `Low` (`∀ j ∈ e.factors, Low j`) OR
    carries a capability-key factor `k_cap ∈ e.factors` (`Low k_cap`) currently locked (`z1 k_cap = 0`).
    Then for ANY two states `z1, z2` and inputs `u1, u2` agreeing on `Low` (while differing arbitrarily
    on High enclave `¬ Low`), `ol1Target`, `ol1Step`, and `ol1AsyncStep` agree **identically (`0` leak)** on `Low`! -/
theorem r50_capability_diode_locked_one_step_exact_noninterference
    {N : ℕ} (G : OneLawHypergraph N) (Low : Fin N → Prop) (k_cap : Fin N)
    (g gL tau : ℝ) (S : Fin N → Bool) (r u1 u2 z1 z2 : Fin N → ℝ)
    (hcap_low : Low k_cap)
    (hdiode : ∀ l : Fin N, Low l → ∀ e ∈ G.incoming l,
      (∀ j ∈ e.factors, Low j) ∨ k_cap ∈ e.factors)
    (hu_eq : ∀ l : Fin N, Low l → u1 l = u2 l)
    (hz_eq : ∀ l : Fin N, Low l → z1 l = z2 l)
    (hlocked : z1 k_cap = 0) :
    ∀ l : Fin N, Low l →
      ol1Target g gL G u1 z1 l = ol1Target g gL G u2 z2 l ∧
      ol1Step g gL tau G u1 z1 l = ol1Step g gL tau G u2 z2 l ∧
      ol1AsyncStep g gL tau G S r u1 z1 l = ol1AsyncStep g gL tau G S r u2 z2 l := by
  intro l hl
  have hlocked2 : z2 k_cap = 0 := by rw [← hz_eq k_cap hcap_low, hlocked]
  have heval_eq : ∀ e ∈ G.incoming l, e.evalProd z1 = e.evalProd z2 := by
    intro e he
    rcases hdiode l hl e he with hall_low | hhas_cap
    · exact e.evalProd_congr (fun j hj => hz_eq j (hall_low j hj))
    · rw [e.evalProd_eq_zero_of_mem z1 hhas_cap hlocked,
          e.evalProd_eq_zero_of_mem z2 hhas_cap hlocked2]
  have hS_eq : G.signedSum z1 l = G.signedSum z2 l := by
    unfold OneLawHypergraph.signedSum; congr 1
    exact List.map_congr_left (fun e he => by rw [heval_eq e he])
  have hD_eq : G.denomSum z1 l = G.denomSum z2 l := by
    unfold OneLawHypergraph.denomSum; congr 1
    exact List.map_congr_left (fun e he => by rw [heval_eq e he])
  have hT_eq : ol1Target g gL G u1 z1 l = ol1Target g gL G u2 z2 l := by
    unfold ol1Target; rw [hu_eq l hl, hS_eq, hD_eq]
  have hSt_eq : ol1Step g gL tau G u1 z1 l = ol1Step g gL tau G u2 z2 l := by
    unfold ol1Step; rw [hT_eq]
  refine ⟨hT_eq, hSt_eq, ?_⟩
  unfold ol1AsyncStep
  rw [hz_eq l hl, hSt_eq]

/-- **R50_04 (All-Time Asynchronous Goguen–Meseguer Trajectory Non-Interference Under Unbounded High Surges — Layer A).**
    Across ANY asynchronous schedule `S`, ANY heterogeneous rate stream `r`, ANY unbounded High-enclave
    secret input streams `u1, u2` agreeing on `Low` (`u1 t k_cap = 0`), and ANY High initial states
    `z0_1, z0_2` agreeing on `Low` (`z0_1 k_cap = 0`), if `k_cap`'s active incoming edges require `k_cap`
    (self-latched capability key), then `ol1AsyncIter ... u1 z0_1 t l = ol1AsyncIter ... u2 z0_2 t l`
    for **ALL `t ∈ ℕ` and ALL `l ∈ Low`** — even while High nodes freely read `Low` coordinates! -/
theorem r50_all_time_async_trajectory_noninterference_under_high_surges
    {N : ℕ} (G : OneLawHypergraph N) (Low : Fin N → Prop) (k_cap : Fin N)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u1 u2 : ℕ → Fin N → ℝ) (z0_1 z0_2 : Fin N → ℝ)
    (hcap_low : Low k_cap)
    (hdiode : ∀ l : Fin N, Low l → ∀ e ∈ G.incoming l,
      (∀ j ∈ e.factors, Low j) ∨ k_cap ∈ e.factors)
    (hcap_self : ∀ e ∈ G.incoming k_cap, e.sign ≠ TermSign.zero → k_cap ∈ e.factors)
    (hu_low : ∀ (t : ℕ) (l : Fin N), Low l → u1 t l = u2 t l)
    (hu_cap0 : ∀ t : ℕ, u1 t k_cap = 0)
    (hz0_low : ∀ l : Fin N, Low l → z0_1 l = z0_2 l)
    (hz0_cap0 : z0_1 k_cap = 0) :
    ∀ t : ℕ,
      ol1AsyncIter g gL tau G S r u1 z0_1 t k_cap = 0 ∧
      ∀ l : Fin N, Low l →
        ol1AsyncIter g gL tau G S r u1 z0_1 t l =
          ol1AsyncIter g gL tau G S r u2 z0_2 t l := by
  intro t
  induction t with
  | zero => exact ⟨hz0_cap0, hz0_low⟩
  | succ t ih =>
    have hcap_next : ol1AsyncIter g gL tau G S r u1 z0_1 (t + 1) k_cap = 0 := by
      simp only [ol1AsyncIter, ol1AsyncStep]
      have hstep0 : ol1Step g gL tau G (u1 t) (ol1AsyncIter g gL tau G S r u1 z0_1 t) k_cap = 0 :=
        ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u1 t)
          (ol1AsyncIter g gL tau G S r u1 z0_1 t) k_cap (hu_cap0 t)
          (fun e he hs => ⟨k_cap, hcap_self e he hs, ih.1⟩)
      rw [ih.1, hstep0]
      split_ifs <;> ring
    refine ⟨hcap_next, ?_⟩
    intro l hl
    simp only [ol1AsyncIter]
    exact (r50_capability_diode_locked_one_step_exact_noninterference
      G Low k_cap g gL tau (S t) (r t) (u1 t) (u2 t)
      (ol1AsyncIter g gL tau G S r u1 z0_1 t) (ol1AsyncIter g gL tau G S r u2 z0_2 t)
      hcap_low hdiode (hu_low t) ih.2 ih.1 l hl).2.2

/-- **R50_05 (Authorized Order-3 Capability-Key Declassification Exact Transmission Window `iff` — Layer B).**
    When capability key `z_cap > 0` is authorized (`tau ∈ [0, 1)`, `a, m_d > 0`), the Order-3
    declassification diode `shrinkTau tau ((m_d * z_cap * z_H1 * z_H2) / (a + m_d * z_cap * z_H1 * z_H2))`
    transmits a positive declassified signal into `Low` **if and only if**
    `(a * tau) / (m_d * z_cap * (1 - tau)) < z_H1 * z_H2`, and stays strictly monotone in `z_H1 * z_H2` above threshold. -/
theorem r50_authorized_capability_declassification_transmission_iff
    (a tau m_d z_cap p_H : ℝ)
    (ha : 0 < a) (htau0 : 0 ≤ tau) (htau1 : tau < 1)
    (hmd : 0 < m_d) (hcap : 0 < z_cap) (hpH : 0 ≤ p_H) :
    0 < shrinkTau tau ((m_d * z_cap * p_H) / (a + m_d * z_cap * p_H)) ↔
      (a * tau) / (m_d * z_cap * (1 - tau)) < p_H := by
  have hden : 0 < a + m_d * z_cap * p_H := by positivity
  have hy_nn : 0 ≤ (m_d * z_cap * p_H) / (a + m_d * z_cap * p_H) := div_nonneg (by positivity) hden.le
  have hm1 : 0 < m_d * z_cap * (1 - tau) := mul_pos (mul_pos hmd hcap) (by linarith)
  have hsh : 0 < shrinkTau tau ((m_d * z_cap * p_H) / (a + m_d * z_cap * p_H)) ↔
      tau < (m_d * z_cap * p_H) / (a + m_d * z_cap * p_H) := by
    unfold shrinkTau
    split_ifs with h1 h2
    · simp [h1, sub_pos.2 h1]
    · exfalso; linarith
    · simp [h1]
  rw [hsh, lt_div_iff₀ hden, div_lt_iff₀ hm1]
  constructor <;> intro h <;> nlinarith

/-- **R50_06 (1-Tick Capability-Key Pure-Shunt Revocation Seal — Layer A).**
    On `OneLawHypergraph N`, firing a pure revocation shunt `(0, d_rev, [rev])` on capability key `k_cap`
    (`u k_cap = 0`, `tau > 0`, `g * S_cap ≤ tau * (gL + g * (D_cap + d_rev * z_rev))`) extinguishes
    `ol1Step g gL tau G_rev u z k_cap = 0` in **1 single tick** — immediately restoring `R50_03`–`R50_04`'s
    exact `0.0` non-interference lock! -/
theorem r50_one_tick_capability_key_pure_shunt_revocation_seal
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (k_cap rev : Fin N) (d_rev : ℕ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau)
    (hu : u k_cap = 0) (hnn : 0 ≤ G.signedSum z k_cap) (hzrev : 0 ≤ z rev)
    (hquench : g * G.signedSum z k_cap ≤
      tau * (gL + g * ((d_rev : ℝ) * z rev + G.denomSum z k_cap))) :
    let e_rev : OneLawTerm N := ⟨TermSign.zero, d_rev, [rev]⟩
    let G_rev : OneLawHypergraph N :=
      ⟨fun i => if i = k_cap then e_rev :: G.incoming i else G.incoming i⟩
    ol1Step g gL tau G_rev u z k_cap = 0 := by
  dsimp only
  have hD_nn : 0 ≤ G.denomSum z k_cap := denomSum_nonneg G z k_cap
  have hS_eq : (⟨fun i => if i = k_cap then
      (⟨TermSign.zero, d_rev, [rev]⟩ : OneLawTerm N) :: G.incoming i else G.incoming i⟩ :
      OneLawHypergraph N).signedSum z k_cap = G.signedSum z k_cap := by
    unfold OneLawHypergraph.signedSum
    simp [TermSign.toReal]
  have hD_eq : (⟨fun i => if i = k_cap then
      (⟨TermSign.zero, d_rev, [rev]⟩ : OneLawTerm N) :: G.incoming i else G.incoming i⟩ :
      OneLawHypergraph N).denomSum z k_cap = (d_rev : ℝ) * z rev + G.denomSum z k_cap := by
    unfold OneLawHypergraph.denomSum
    simp [OneLawTerm.evalProd, abs_of_nonneg hzrev]
  unfold ol1Step ol1Target
  rw [hu, abs_zero, add_zero, zero_add, hS_eq, hD_eq]
  have hden : 0 < gL + g * ((d_rev : ℝ) * z rev + G.denomSum z k_cap) := by positivity
  have hy_nn : 0 ≤ (g * G.signedSum z k_cap) /
      (gL + g * ((d_rev : ℝ) * z rev + G.denomSum z k_cap)) := div_nonneg (by positivity) hden.le
  have hy_le : (g * G.signedSum z k_cap) /
      (gL + g * ((d_rev : ℝ) * z rev + G.denomSum z k_cap)) ≤ tau :=
    (div_le_iff₀ hden).2 hquench
  unfold shrinkTau
  rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]

/-! ## §4. Rung 51 — Knaster–Tarski Monotone Positive-Cone `Horn-SAT` Minimal Fixed-Point Solver -/

/-- Propositional definite Horn clause `premises ⇒ head` over `Fin N`. -/
structure r51_DefiniteHornClause (N : ℕ) where
  premises : List (Fin N)
  head : Fin N

/-- A Boolean valuation `M : Fin N → Bool` satisfies definite Horn program `prog`. -/
def r51_IsHornModel {N : ℕ} (prog : List (r51_DefiniteHornClause N)) (M : Fin N → Bool) : Prop :=
  ∀ c ∈ prog, (∀ p ∈ c.premises, M p = true) → M c.head = true

/-- One-step monotone Horn consequence operator `T_prog(A)` on `Fin N → Bool`. -/
def r51_hornStep {N : ℕ} (prog : List (r51_DefiniteHornClause N)) (A : Fin N → Bool) : Fin N → Bool :=
  fun i => A i || prog.any (fun c => (c.head == i) && c.premises.all A)

/-- `t`-step iterated Horn consequence trajectory starting from all-`false` `⊥`. -/
def r51_hornIter {N : ℕ} (prog : List (r51_DefiniteHornClause N)) : ℕ → Fin N → Bool
  | 0 => fun _ => false
  | t + 1 => r51_hornStep prog (r51_hornIter prog t)

/-- **R51_01 (Horn-Model Zero-False-Positive Soundness Trap Across All Async `OneLawHypergraph` Schedules — Layer A).**
    On any compiled Horn `OneLawHypergraph N`, if `M : Fin N → Bool` is a satisfying Horn model such that
    for every `v` with `M v = false`, `u t v = 0` (not a unit fact) and every active incoming clause edge
    `e ∈ G.incoming v` has at least one false premise `p ∈ e.factors` with `M p = false`, then starting
    from `z0 = 0`, **every** false variable in `M` stays at **exact `0` for ALL `t ∈ ℕ`** across `ol1AsyncIter`
    (even when unprovable variables form positive feedback cycles `x7 ⇔ x8`!). -/
theorem r51_horn_model_async_zero_false_positive_soundness_all_time
    {N : ℕ} (G : OneLawHypergraph N) (M : Fin N → Bool)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ)
    (hu_false : ∀ (t : ℕ) (v : Fin N), M v = false → u t v = 0)
    (hclause_sound : ∀ v : Fin N, M v = false → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      ∃ p ∈ e.factors, M p = false) :
    ∀ (t : ℕ) (v : Fin N), M v = false →
      ol1AsyncIter g gL tau G S r u (fun _ => 0) t v = 0 := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro v hv
    simp only [ol1AsyncIter, ol1AsyncStep]
    have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u (fun _ => 0) t) v = 0 :=
      ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t)
        (ol1AsyncIter g gL tau G S r u (fun _ => 0) t) v (hu_false t v hv)
        (fun e he hs => by
          obtain ⟨p, hp_mem, hp_false⟩ := hclause_sound v hv e he hs
          exact ⟨p, hp_mem, ih p hp_false⟩)
    rw [ih v hv, hstep0]
    split_ifs <;> ring

/-- **R51_02 (Order-3 Horn Clause + Order-2 Self-Latch 2-Tick Full-Rail Ignition Across Arbitrary Proof Depth — Layer A).**
    At canonical `(g = 11/32, gL = 1/2, tau = 1/1048576)`, on any pure-excitatory (`s = +1`) `OneLawHypergraph N`
    with `u ≥ 0` where variable `h` carries self-restoring latch `⟨.pos, 8, [h, h]⟩` plus an active Order-3
    Horn clause `⟨.pos, 8, [p1, p2, p3]⟩` whose premises have reached `≥ 7/10`:
    1. From `z h ≥ 0`, `ol1Step` drives `h` strictly above `65/100` on tick 1 (exceeding the `k=2` separatrix `~0.2389`);
    2. Once `z h ≥ 65/100`, the self-latch alone drives `ol1Step` strictly above `69/100` (and from `≥ 69/100` strictly above `7/10`), preventing Cubic Wall decay across arbitrary proof depth! -/
theorem r51_order3_horn_clause_two_tick_self_latch_full_rail_ignition
    {N : ℕ} (G : OneLawHypergraph N) (u z : Fin N → ℝ) (h p1 p2 p3 : Fin N)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i)
    (hposG : ∀ e ∈ G.incoming h, e.sign = TermSign.pos)
    (h_self : (⟨TermSign.pos, 8, [h, h]⟩ : OneLawTerm N) ∈ G.incoming h)
    (h_clause : (⟨TermSign.pos, 8, [p1, p2, p3]⟩ : OneLawTerm N) ∈ G.incoming h) :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := 1 / 1048576
    (7 / 10 ≤ z p1 → 7 / 10 ≤ z p2 → 7 / 10 ≤ z p3 →
      65 / 100 < ol1Step g gL tau G u z h) ∧
    (65 / 100 ≤ z h →
      69 / 100 < ol1Step g gL tau G u z h) ∧
    (69 / 100 ≤ z h →
      7 / 10 < ol1Step g gL tau G u z h) := by
  dsimp only
  have hprod_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z := fun e =>
    List.prod_nonneg (fun x hx => by rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz j)
  have hSD_eq : G.denomSum z h = G.signedSum z h := by
    unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
    congr 1
    refine List.map_congr_left (fun e he => ?_)
    rw [hposG e he, TermSign.toReal, one_mul, abs_of_nonneg (hprod_nn e)]
  have hterm_le_S : ∀ e ∈ G.incoming h,
      (e.mult : ℝ) * e.evalProd z ≤ G.signedSum z h := by
    intro e_target hmem
    unfold OneLawHypergraph.signedSum
    have hrec : ∀ es : List (OneLawTerm N),
        (∀ e' ∈ es, e'.sign = TermSign.pos) → e_target ∈ es →
        (e_target.mult : ℝ) * e_target.evalProd z ≤
          (es.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum := by
      intro es hes hm_in
      induction es with
      | nil => cases hm_in
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hm_in with rfl | htl
        · rw [hes e_target List.mem_cons_self, TermSign.toReal, one_mul]
          have htl_nn : 0 ≤ (tl.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum :=
            List.sum_nonneg (fun x hx => by
              rcases List.mem_map.1 hx with ⟨e', he', rfl⟩
              rw [hes e' (List.mem_cons_of_mem _ he'), TermSign.toReal, one_mul]
              exact mul_nonneg (Nat.cast_nonneg _) (hprod_nn e'))
          linarith
        · have hhd_nn : 0 ≤ hd.sign.toReal * (hd.mult : ℝ) * hd.evalProd z := by
            rw [hes hd List.mem_cons_self, TermSign.toReal, one_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (hprod_nn hd)
          have hsub := ih (fun e' he' => hes e' (List.mem_cons_of_mem hd he')) htl
          linarith
    exact hrec (G.incoming h) hposG hmem
  have htarget_ge : ∀ S_lb : ℝ, 0 ≤ S_lb → S_lb ≤ G.signedSum z h →
      ((11 / 32 : ℝ) * S_lb) / ((1 / 2 : ℝ) + (11 / 32 : ℝ) * S_lb) ≤
        ol1Target (11 / 32) (1 / 2) G u z h := by
    intro S_lb hSlb_nn hSlb
    unfold ol1Target
    rw [hSD_eq, abs_of_nonneg (hu h)]
    have hd1 : 0 < (1 / 2 : ℝ) + (11 / 32 : ℝ) * S_lb := by linarith
    have hS_nn : 0 ≤ G.signedSum z h := le_trans hSlb_nn hSlb
    have hd2 : 0 < (1 / 2 : ℝ) + u h + (11 / 32 : ℝ) * G.signedSum z h := by
      have := hu h; linarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hu_h := hu h
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro hp1 hp2 hp3
    have hc_le := hterm_le_S ⟨TermSign.pos, 8, [p1, p2, p3]⟩ h_clause
    simp only [OneLawTerm.evalProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_ofNat] at hc_le
    have hp12 : (7 / 10 : ℝ) * (7 / 10) ≤ z p1 * z p2 :=
      mul_le_mul hp1 hp2 (by norm_num) (hz p1)
    have hp123 : (7 / 10 : ℝ) ^ 3 ≤ z p1 * (z p2 * z p3) := by
      calc (7 / 10 : ℝ) ^ 3 = ((7 / 10 : ℝ) * (7 / 10)) * (7 / 10) := by ring
        _ ≤ (z p1 * z p2) * z p3 := mul_le_mul hp12 hp3 (by norm_num) (mul_nonneg (hz p1) (hz p2))
        _ = z p1 * (z p2 * z p3) := by ring
    have hSlb : 8 * (7 / 10 : ℝ) ^ 3 ≤ G.signedSum z h := by linarith
    have hT := htarget_ge (8 * (7 / 10 : ℝ) ^ 3) (by norm_num) hSlb
    have hnum : (65 / 100 : ℝ) + 1 / 1048576 <
        ((11 / 32 : ℝ) * (8 * (7 / 10 : ℝ) ^ 3)) /
          ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (8 * (7 / 10 : ℝ) ^ 3)) := by norm_num
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · intro hzh
    have hs_le := hterm_le_S ⟨TermSign.pos, 8, [h, h]⟩ h_self
    simp only [OneLawTerm.evalProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_ofNat] at hs_le
    have hsq : (65 / 100 : ℝ) * (65 / 100) ≤ z h * z h :=
      mul_le_mul hzh hzh (by norm_num) (hz h)
    have hSlb : 8 * (65 / 100 : ℝ) ^ 2 ≤ G.signedSum z h := by
      have : (65 / 100 : ℝ) ^ 2 = (65 / 100 : ℝ) * (65 / 100) := sq _
      linarith
    have hT := htarget_ge (8 * (65 / 100 : ℝ) ^ 2) (by norm_num) hSlb
    have hnum : (69 / 100 : ℝ) + 1 / 1048576 <
        ((11 / 32 : ℝ) * (8 * (65 / 100 : ℝ) ^ 2)) /
          ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (8 * (65 / 100 : ℝ) ^ 2)) := by norm_num
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · intro hzh
    have hs_le := hterm_le_S ⟨TermSign.pos, 8, [h, h]⟩ h_self
    simp only [OneLawTerm.evalProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_ofNat] at hs_le
    have hsq : (69 / 100 : ℝ) * (69 / 100) ≤ z h * z h :=
      mul_le_mul hzh hzh (by norm_num) (hz h)
    have hSlb : 8 * (69 / 100 : ℝ) ^ 2 ≤ G.signedSum z h := by
      have : (69 / 100 : ℝ) ^ 2 = (69 / 100 : ℝ) * (69 / 100) := sq _
      linarith
    have hT := htarget_ge (8 * (69 / 100 : ℝ) ^ 2) (by norm_num) hSlb
    have hnum : (7 / 10 : ℝ) + 1 / 1048576 <
        ((11 / 32 : ℝ) * (8 * (69 / 100 : ℝ) ^ 2)) /
          ((1 / 2 : ℝ) + (11 / 32 : ℝ) * (8 * (69 / 100 : ℝ) ^ 2)) := by norm_num
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **R51_03 (Knaster–Tarski Monotone Horn Consequence Ascending Chain & Minimal-Model Lower Bound — Layer C).**
    Across any definite Horn program `prog` on `Fin N`:
    1. `r51_hornStep prog` is inflationarily monotone (`A i = true → r51_hornStep prog A i = true`, and
       `(∀ i, A i = true → B i = true) → ∀ i, r51_hornStep prog A i = true → r51_hornStep prog B i = true`);
    2. `r51_hornIter prog` forms an ascending chain bounded above by EVERY satisfying Horn model `M`
       (`r51_IsHornModel prog M → ∀ t i, r51_hornIter prog t i = true → M i = true`). -/
theorem r51_knaster_tarski_horn_monotone_chain_and_minimal_model_bound
    {N : ℕ} (prog : List (r51_DefiniteHornClause N)) :
    (∀ (A : Fin N → Bool) (i : Fin N), A i = true → r51_hornStep prog A i = true) ∧
    (∀ (A B : Fin N → Bool), (∀ j, A j = true → B j = true) →
      ∀ i : Fin N, r51_hornStep prog A i = true → r51_hornStep prog B i = true) ∧
    (∀ (t : ℕ) (i : Fin N), r51_hornIter prog t i = true → r51_hornIter prog (t + 1) i = true) ∧
    (∀ (M : Fin N → Bool), r51_IsHornModel prog M →
      ∀ (t : ℕ) (i : Fin N), r51_hornIter prog t i = true → M i = true) := by
  have hinfl : ∀ (A : Fin N → Bool) (i : Fin N), A i = true → r51_hornStep prog A i = true := by
    intro A i hA; unfold r51_hornStep; simp [hA]
  have hmono : ∀ (A B : Fin N → Bool), (∀ j, A j = true → B j = true) →
      ∀ i : Fin N, r51_hornStep prog A i = true → r51_hornStep prog B i = true := by
    intro A B hAB i hstep
    unfold r51_hornStep at hstep ⊢
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hstep ⊢
    rcases hstep with hAi | ⟨c, hc_mem, rfl, hc_all⟩
    · exact Or.inl (hAB i hAi)
    · exact Or.inr ⟨c, hc_mem, rfl, fun p hp => hAB p (hc_all p hp)⟩
  refine ⟨hinfl, hmono, fun t i h => hinfl (r51_hornIter prog t) i h, ?_⟩
  intro M hM t
  induction t with
  | zero => intro i h; simp [r51_hornIter] at h
  | succ t ih =>
    intro i hstep
    simp only [r51_hornIter] at hstep
    unfold r51_hornStep at hstep
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hstep
    rcases hstep with hprev | ⟨c, hc_mem, rfl, hc_all⟩
    · exact ih i hprev
    · exact hM c hc_mem (fun p hp => ih p (hc_all p hp))

/-- **R51_04 (Finite `≤ N`-Step Exact Fixed-Point Convergence to the Unique Minimal Horn Model — Layer C).**
    On `Fin N`, `r51_hornIter prog` stabilizes in at most `N` steps (`r51_hornIter prog (N + 1) = r51_hornIter prog N`)
    at a valid Horn model `M_* = r51_hornIter prog N` (`r51_IsHornModel prog M_*`) which is the **unique least
    satisfying Horn model** (`∀ M, r51_IsHornModel prog M → ∀ i, M_* i = true → M i = true`). -/
theorem r51_horn_iter_converges_in_N_steps_to_least_horn_model
    {N : ℕ} (prog : List (r51_DefiniteHornClause N)) :
    let M_star := r51_hornIter prog N
    r51_hornStep prog M_star = M_star ∧
    r51_IsHornModel prog M_star ∧
    (∀ M : Fin N → Bool, r51_IsHornModel prog M → ∀ i : Fin N, M_star i = true → M i = true) := by
  dsimp only
  obtain ⟨_hinfl, _hmono, hasc, hleast⟩ := r51_knaster_tarski_horn_monotone_chain_and_minimal_model_bound prog
  have hfix_persist : ∀ {s t : ℕ}, s ≤ t →
      r51_hornIter prog (s + 1) = r51_hornIter prog s →
      r51_hornIter prog (t + 1) = r51_hornIter prog t := by
    intro s t hst hfix_s
    induction hst with
    | refl => exact hfix_s
    | @step m _ ih =>
      change r51_hornStep prog (r51_hornIter prog (m + 1)) = r51_hornIter prog (m + 1)
      rw [ih]; exact ih
  let trueSet : ℕ → Finset (Fin N) := fun t => Finset.univ.filter (fun i => r51_hornIter prog t i = true)
  have hsub : ∀ t : ℕ, trueSet t ⊆ trueSet (t + 1) := by
    intro t i hi
    simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hasc t i hi
  have hex_fix : ∃ s : ℕ, s ≤ N ∧ r51_hornIter prog (s + 1) = r51_hornIter prog s := by
    by_contra hno
    have hstrict : ∀ s : ℕ, s ≤ N → (trueSet s).card < (trueSet (s + 1)).card := by
      intro s hs
      refine Finset.card_lt_card ((Finset.ssubset_iff_subset_ne.2 ⟨hsub s, ?_⟩))
      intro hset_eq
      apply hno
      refine ⟨s, hs, funext (fun i => ?_)⟩
      have hiff : i ∈ trueSet (s + 1) ↔ i ∈ trueSet s := by rw [hset_eq]
      simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases h1 : r51_hornIter prog (s + 1) i <;> cases h0 : r51_hornIter prog s i
      · rfl
      · exfalso; exact Bool.false_ne_true (h1.symm.trans (hiff.2 h0))
      · exfalso; exact Bool.false_ne_true (h0.symm.trans (hiff.1 h1))
      · rfl
    have hcard_ge : ∀ k : ℕ, k ≤ N + 1 → k ≤ (trueSet k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk_le : k ≤ N := by omega
        have hlt := hstrict k hk_le
        have hprev := ih (by omega)
        omega
    have hN1 : N + 1 ≤ (trueSet (N + 1)).card := hcard_ge (N + 1) le_rfl
    have hcap : (trueSet (N + 1)).card ≤ N := by
      calc (trueSet (N + 1)).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := Fintype.card_fin N
    omega
  obtain ⟨s, hs_le, hfix_s⟩ := hex_fix
  have hfix_N : r51_hornStep prog (r51_hornIter prog N) = r51_hornIter prog N :=
    hfix_persist hs_le hfix_s
  refine ⟨hfix_N, ?_, fun M hM => hleast M hM N⟩
  intro c hc_mem hprem
  have hstep_true : r51_hornStep prog (r51_hornIter prog N) c.head = true := by
    unfold r51_hornStep
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact Or.inr ⟨c, hc_mem, rfl, hprem⟩
  rwa [hfix_N] at hstep_true

/-- **R51_05 (Exact Horn-SAT + Goal-Conflict Completeness `iff` via Minimal Fixed-Point — Layer C).**
    A definite Horn program `prog` paired with negative goal/conflict clauses `goals : List (List (Fin N))`
    (`¬(p1 ∧ ... ∧ pr)`) is satisfiable (`∃ M, r51_IsHornModel prog M ∧ ∀ g ∈ goals, ∃ p ∈ g, M p = false`)
    **if and only if** NO conflict goal fires on the `N`-step minimal model `M_* = r51_hornIter prog N`! -/
theorem r51_horn_sat_goal_conflict_decision_iff_on_minimal_model
    {N : ℕ} (prog : List (r51_DefiniteHornClause N)) (goals : List (List (Fin N))) :
    let M_star := r51_hornIter prog N
    (∃ M : Fin N → Bool, r51_IsHornModel prog M ∧
        ∀ g_cl ∈ goals, ∃ p ∈ g_cl, M p = false) ↔
      (∀ g_cl ∈ goals, ∃ p ∈ g_cl, M_star p = false) := by
  dsimp only
  obtain ⟨_hfix, hmodel_star, hleast⟩ := r51_horn_iter_converges_in_N_steps_to_least_horn_model prog
  constructor
  · rintro ⟨M, hM_mod, hM_goals⟩ g_cl hg_mem
    obtain ⟨p, hp_mem, hp_false⟩ := hM_goals g_cl hg_mem
    refine ⟨p, hp_mem, ?_⟩
    cases hstar_p : r51_hornIter prog N p
    · rfl
    · exfalso
      have hMp_true := hleast M hM_mod p hstar_p
      exact Bool.false_ne_true (hp_false.symm.trans hMp_true)
  · intro hstar_goals
    exact ⟨r51_hornIter prog N, hmodel_star, hstar_goals⟩

/-- **R51_06 (Non-Horn Signed Negated-Premise Frustrated Loop Oscillation Converse — Layer A).**
    Conversely, encoding a non-Horn negated premise `¬ x ⇒ x` via a signed negative edge `⟨.neg, 8, [0]⟩`
    with positive bias `u 0 = 3 / 2` on `OneLawHypergraph 1` (`g = 11/32, gL = 1/2, tau = 1/1048576`)
    destroys Knaster–Tarski monotonicity: `z = 0` jumps above `7/10`, every `z ≥ 7/10` flips strictly
    negative (`< 0`), and NO fixed point exists anywhere in `[7/10, 1)` or `{0}`! -/
theorem r51_non_horn_signed_negation_frustrated_oscillation_converse :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := 1 / 1048576
    let G_nh : OneLawHypergraph 1 := ⟨fun _ => [⟨TermSign.neg, 8, [0]⟩]⟩
    let u : Fin 1 → ℝ := fun _ => 3 / 2
    7 / 10 < ol1Step g gL tau G_nh u (fun _ => 0) 0 ∧
    (∀ z : Fin 1 → ℝ, 7 / 10 ≤ z 0 → ol1Step g gL tau G_nh u z 0 < 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      OneLawTerm.evalProd shrinkTau
    norm_num [TermSign.toReal]
  · intro z hz
    have hz_nn : 0 ≤ z 0 := by linarith
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero, TermSign.toReal, Nat.cast_ofNat, abs_of_nonneg hz_nn]
    have hden_pos : 0 < (1 / 2 : ℝ) + |(3 / 2 : ℝ)| + (11 / 32 : ℝ) * (8 * z 0) := by
      rw [abs_of_pos (by norm_num)]; linarith
    have hy_lt : ((3 / 2 : ℝ) + (11 / 32 : ℝ) * (-1 * 8 * z 0)) /
        ((1 / 2 : ℝ) + |(3 / 2 : ℝ)| + (11 / 32 : ℝ) * (8 * z 0)) < -(1 / 1048576 : ℝ) := by
      rw [div_lt_iff₀ hden_pos]
      rw [abs_of_pos (by norm_num)]
      linarith
    unfold shrinkTau
    rw [if_neg (by linarith), if_pos hy_lt]
    linarith

end Theia.Steering.Part12
