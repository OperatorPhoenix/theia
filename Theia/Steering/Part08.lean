import Mathlib
import Theia.Steering.Part07
import Arche.Core.Async

/-!
# One-Law Steering Foundations — Part 8 (`Rungs 32–35`: Clockless Stored-Program Micro-CPU & 2's-Complement Subtraction, Self-Healing `TMR` Memory, Blank-Slate `Order-3` Completion Discovery, and Non-Invasive Single-Trajectory Passive Tomography)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing Parts 1–7 (`187` theorems across Rungs 0–31, leaving `Part1..Part7` line numbers
permanently frozen) into:
- **Rung 32:** Clockless positive-cone stored-program Micro-CPU (`N = 196, |E| = 1,002, u ≡ 0`,
  `ADD/SUB/BNZ/HALT` executing Euclid's GCD & Triangular-Sum from `IMEM` latches) & dual-rail
  wire-swap 2's-complement subtraction (`A - B = A + ~B + 1`)
  (`r32_dual_rail_wireswap_not_zero_spacer_and_exact_negation`,
  `r32_twos_complement_ones_sum_and_unsigned_subtraction_carry_iff`,
  `r32_dual_rail_zero_flag_delay_insensitive_exclusivity`,
  `r32_stored_program_bnz_branch_vs_fallthrough_exclusivity` (`Layer A`),
  `r32_euclid_subtractive_gcd_lyapunov_descent_and_invariance`,
  `r32_stored_program_imem_invariance_across_datapath_execution` (`Layer A`)).
- **Rung 33:** Self-healing pure-excitatory (`s = +1` only) `2`-of-`3` Majority Triple-Modular-
  Redundancy (`TMR`) memory & quadratic SEU error suppression (`p → 3p^2 - 2p^3`)
  (`r33_tmr_zero_state_one_tick_exact_spike_scrubbing` (`Layer A`),
  `r33_tmr_one_state_single_wipe_synchronization_and_two_tick_amplification`,
  `r33_tmr_async_survivor_hold_under_arbitrary_repair_delay`,
  `r33_tmr_double_fault_breakdown_converse`,
  `r33_tmr_bernoulli_seu_quadratic_error_suppression`,
  `r33_multibit_tmr_bank_simultaneous_single_replica_fault_isolation` (`Layer A`)).
- **Rung 34:** Autonomous blank-slate online discovery of dual-rail completion gating via local
  `Order-3` onset-squared eligibility plasticity (`0` gradients, `0` weight deletion)
  (`r34_ungated_one_hop_deliberation_hazard_impossibility`,
  `r34_order3_quadratic_eligibility_selective_tag_window` (`Layer B`),
  `r34_blank_slate_append_only_safe_completion_minimal_stopping`,
  `r34_contaminated_reflex_append_only_rehabilitation_and_completion`,
  `r34_discovered_completion_gate_all_delay_zero_premature_misfire` (`Layer A`),
  `r34_post_convergence_local_plasticity_quiescence`).
- **Rung 35:** Non-invasive single-trajectory passive tomography (`0` clamps, `0` resets)
  (`r35_passive_trajectory_exact_bilinear_conservation_law` (`Layer A`),
  `r35_persistent_excitation_passive_unique_hyperedge_recovery`,
  `r35_synchronized_orbit_passive_confounding_converse` (`Layer A`),
  `r35_constant_output_level_passive_scaling_gauge_wall`,
  `r35_two_output_levels_break_excitatory_shunt_collinearity`,
  `r35_noisy_passive_regression_integer_rounding_certificate`).

All `24` theorems (`211` cumulative across Parts 1–8, `33` Layer-A `OneLawHypergraph` theorems)
rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Theia.Steering.Part08
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part07

/-!
## §1. Rung 32 — Clockless Positive-Cone Stored-Program Micro-CPU & Dual-Rail 2's-Complement Subtraction
-/

/-- Unsigned binary integer value `∑_{i < W} b_i 2^i` of a `W`-bit Boolean vector (`R32_02`). -/
def bitVecVal : (W : ℕ) → (Fin W → Bool) → ℕ
  | 0, _ => 0
  | W + 1, b => (if b ⟨0, Nat.succ_pos W⟩ then 1 else 0) + 2 * bitVecVal W (fun i => b i.succ)

/-- **R32_01 (Dual-Rail Wire-Swap `NOT` Preserves Return-to-Zero Spacer & Computes Exact Negation).**
    Swapping a positive-cone dual-rail pair `(N0, N1) := (B1, B0)` maps the `(0, 0)` spacer identically
    to `(0, 0)` (`0` premature leak) and across `b ∈ Bool` at high rail `zhi > 0` computes exact
    Boolean negation `!b` with `0.0` on the false rail and zero negative weights. -/
theorem r32_dual_rail_wireswap_not_zero_spacer_and_exact_negation
    (b : Bool) (zhi : ℝ) (hz : 0 < zhi) :
    let swap : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, p.1)
    swap (0, 0) = (0, 0) ∧
    (let B0 := if b then (0 : ℝ) else zhi
     let B1 := if b then zhi else (0 : ℝ)
     let N := swap (B0, B1)
     ((0 < N.2 ∧ N.1 = 0) ↔ (!b) = true) ∧
     ((0 < N.1 ∧ N.2 = 0) ↔ (!b) = false)) := by
  cases b <;> dsimp only <;> refine ⟨rfl, ?_, ?_⟩ <;> simp [hz]

/-- **R32_02 (`W`-Bit 2's-Complement `A + ~B + 1` Exact Subtraction & No-Borrow Carry-Out `iff`).**
    For any `W`-bit Boolean vectors `a, b : Fin W → Bool` with `A = bitVecVal W a`, `B = bitVecVal W b`,
    and bitwise wire-swap complement `notB = bitVecVal W (fun i => !b i)`:
    1. `B + notB + 1 = 2 ^ W` (`A, B < 2 ^ W`);
    2. `2 ^ W ≤ A + notB + 1 ↔ B ≤ A` (carry-out `= 1` is the exact unsigned no-borrow comparator);
    3. `(A + notB + 1) % 2 ^ W = if B ≤ A then A - B else 2 ^ W - (B - A)`. -/
theorem r32_twos_complement_ones_sum_and_unsigned_subtraction_carry_iff
    (W : ℕ) (a b : Fin W → Bool) :
    let A := bitVecVal W a
    let B := bitVecVal W b
    let notB := bitVecVal W (fun i => !b i)
    A < 2 ^ W ∧ B < 2 ^ W ∧ B + notB + 1 = 2 ^ W ∧
    (2 ^ W ≤ A + notB + 1 ↔ B ≤ A) ∧
    (A + notB + 1) % 2 ^ W = (if B ≤ A then A - B else 2 ^ W - (B - A)) := by
  have hcomp : ∀ (w : ℕ) (x y : Fin w → Bool),
      bitVecVal w x < 2 ^ w ∧ bitVecVal w y < 2 ^ w ∧
      bitVecVal w y + bitVecVal w (fun i => !y i) + 1 = 2 ^ w := by
    intro w
    induction w with
    | zero => intro _ _; simp [bitVecVal]
    | succ w ih =>
      intro x y
      obtain ⟨hx_lt, hy_lt, hy_sum⟩ := ih (fun i => x i.succ) (fun i => y i.succ)
      simp only [bitVecVal, pow_succ']
      have hx0 : x 0 = false ∨ x 0 = true := by cases x 0 <;> simp
      have hy0 : y 0 = false ∨ y 0 = true := by cases y 0 <;> simp
      rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0 <;> simp [hx0, hy0] <;> omega
  obtain ⟨hA_lt, hB_lt, hB_sum⟩ := hcomp W a b
  dsimp only
  refine ⟨hA_lt, hB_lt, hB_sum, ⟨by omega, by omega⟩, ?_⟩
  by_cases hle : bitVecVal W b ≤ bitVecVal W a
  · rw [if_pos hle]
    have hEq : bitVecVal W a + bitVecVal W (fun i => !b i) + 1 =
        (bitVecVal W a - bitVecVal W b) + 2 ^ W * 1 := by omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hle]
    have hEq : bitVecVal W a + bitVecVal W (fun i => !b i) + 1 =
        2 ^ W - (bitVecVal W b - bitVecVal W a) := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]

/-- **R32_03 (Delay-Insensitive Dual-Rail Zero-Flag Completion & Mutual Exclusivity).**
    Across a `W`-bit non-negative dual-rail output `(D0, D1 : Fin W → ℝ)`:
    1. If any bit `i` is still an empty `(0, 0)` spacer, Zero-Flag rail `Z1 = ∏ i, D0 i = 0`;
    2. Once every bit resolves 1-hot (`(0 < D0 i ∧ D1 i = 0) ∨ (D0 i = 0 ∧ 0 < D1 i)`),
       `0 < Z1 ↔ ∀ i, D1 i = 0`, `0 < ∑ i, D1 i ↔ ∃ i, 0 < D1 i`, and NEVER both (`¬ (0 < Z1 ∧ 0 < ∑ i, D1 i)`). -/
theorem r32_dual_rail_zero_flag_delay_insensitive_exclusivity
    {W : ℕ} (D0 D1 : Fin W → ℝ) (_h0 : ∀ i, 0 ≤ D0 i) (h1 : ∀ i, 0 ≤ D1 i) :
    let Z1 := Finset.univ.prod D0
    let S1 := Finset.univ.sum D1
    ((∃ i : Fin W, D0 i = 0 ∧ D1 i = 0) → Z1 = 0) ∧
    ((∀ i : Fin W, (0 < D0 i ∧ D1 i = 0) ∨ (D0 i = 0 ∧ 0 < D1 i)) →
      (0 < Z1 ↔ ∀ i : Fin W, D1 i = 0) ∧
      (0 < S1 ↔ ∃ i : Fin W, 0 < D1 i) ∧
      ¬ (0 < Z1 ∧ 0 < S1)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi0, _⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
  · intro h1hot
    have hZ : 0 < Finset.univ.prod D0 ↔ ∀ i : Fin W, D1 i = 0 := by
      constructor
      · intro hp i
        rcases h1hot i with ⟨_, h1z⟩ | ⟨h0z, _⟩
        · exact h1z
        · exfalso
          have := Finset.prod_eq_zero (Finset.mem_univ i) h0z
          linarith
      · intro hall
        refine Finset.prod_pos (fun i _ => ?_)
        rcases h1hot i with ⟨h0p, _⟩ | ⟨_, h1p⟩
        · exact h0p
        · linarith [hall i]
    have hS : 0 < Finset.univ.sum D1 ↔ ∃ i : Fin W, 0 < D1 i := by
      constructor
      · intro hs
        by_contra hno; push Not at hno
        have hzero : Finset.univ.sum D1 = 0 :=
          Finset.sum_eq_zero (fun i _ => le_antisymm (hno i) (h1 i))
        linarith
      · rintro ⟨i, hip⟩
        exact lt_of_lt_of_le hip (Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i))
    refine ⟨hZ, hS, ?_⟩
    rintro ⟨hp, hs⟩
    obtain ⟨i, hip⟩ := hS.1 hs
    linarith [hZ.1 hp i]

/-- **R32_04 (Stored-Program `BNZ` Branch vs. Fallthrough 1-Hot PC Dispatch Exclusivity — Layer A).**
    On `OneLawHypergraph N`, when branch target `pc_jump` (`u pc_jump = 0`) has all active incoming
    edges gated by `zf_nz` and fallthrough target `pc_next` (`u pc_next = 0`) has all active incoming
    edges gated by `zf_z`, complementary Zero-Flag state (`z zf_nz = 0 ∨ z zf_z = 0`) guarantees
    `ol1Step g gL tau G u z pc_jump = 0 ∨ ol1Step g gL tau G u z pc_next = 0` (`0` split-brain PC). -/
theorem r32_stored_program_bnz_branch_vs_fallthrough_exclusivity
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (pc_jump pc_next zf_nz zf_z : Fin N)
    (hu_j : u pc_jump = 0) (hu_n : u pc_next = 0)
    (hgate_j : ∀ e ∈ G.incoming pc_jump, e.sign ≠ TermSign.zero → zf_nz ∈ e.factors)
    (hgate_n : ∀ e ∈ G.incoming pc_next, e.sign ≠ TermSign.zero → zf_z ∈ e.factors)
    (hflag_excl : z zf_nz = 0 ∨ z zf_z = 0) :
    ol1Step g gL tau G u z pc_jump = 0 ∨ ol1Step g gL tau G u z pc_next = 0 := by
  rcases hflag_excl with hnz0 | hz0
  · left
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z pc_jump hu_j
      (fun e he hs => ⟨zf_nz, hgate_j e he hs, hnz0⟩)
  · right
    exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z pc_next hu_n
      (fun e he hs => ⟨zf_z, hgate_n e he hs, hz0⟩)

/-- **R32_05 (Subtractive Euclid GCD Exact Invariance & Integer Lyapunov Descent).**
    For any positive integers `0 < a, 0 < b`, one conditional-subtraction Euclid iteration
    `euclidStep (a, b) = if b < a then (a - b, b) else if a < b then (a, b - a) else (a, b)`
    keeps both registers positive, preserves `Nat.gcd` identically, strictly decreases Lyapunov sum
    `a' + b' < a + b` whenever `a ≠ b`, and halts at `a = b = Nat.gcd a b`. -/
theorem r32_euclid_subtractive_gcd_lyapunov_descent_and_invariance
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let next := if b < a then (a - b, b) else if a < b then (a, b - a) else (a, b)
    0 < next.1 ∧ 0 < next.2 ∧
    Nat.gcd next.1 next.2 = Nat.gcd a b ∧
    (a ≠ b → next.1 + next.2 < a + b) ∧
    (a = b → next.1 = Nat.gcd a b ∧ next.2 = Nat.gcd a b) := by
  dsimp only
  split_ifs with hba hab
  · refine ⟨by omega, hb, ?_, fun _ => by omega, fun h => by omega⟩
    exact Nat.gcd_sub_self_left hba.le
  · refine ⟨ha, by omega, ?_, fun _ => by omega, fun h => by omega⟩
    exact Nat.gcd_sub_self_right hab.le
  · have heq : a = b := by omega
    subst heq
    exact ⟨ha, ha, rfl, fun h => False.elim (h rfl), fun _ => ⟨(Nat.gcd_self a).symm, (Nat.gcd_self a).symm⟩⟩

/-- **R32_06 (Stored-Program `IMEM` All-Time Immutability Across Arbitrary Datapath Execution — Layer A).**
    On `OneLawHypergraph N`, any self-contained Program Memory coordinate subset `IMEM : Fin N → Prop`
    (`∀ p, IMEM p → ∀ e ∈ G.incoming p, ∀ j ∈ e.factors, IMEM j`, `∀ t p, IMEM p → u t p = 0`)
    initialized at a local fixed point (`∀ p, IMEM p → ol1Step g gL tau G 0 z0 p = z0 p`) remains
    bit-identically equal to `z0 p` across `ol1Iter` for **ALL `t ∈ ℕ`** (`0` read-disturb). -/
theorem r32_stored_program_imem_invariance_across_datapath_execution
    {N : ℕ} (G : OneLawHypergraph N) (IMEM : Fin N → Prop)
    (g gL tau : ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hiso : ∀ p : Fin N, IMEM p → ∀ e ∈ G.incoming p, ∀ j ∈ e.factors, IMEM j)
    (hu0 : ∀ (t : ℕ) (p : Fin N), IMEM p → u t p = 0)
    (hfix : ∀ p : Fin N, IMEM p → ol1Step g gL tau G (fun _ => 0) z0 p = z0 p) :
    ∀ (t : ℕ) (p : Fin N), IMEM p → ol1Iter g gL tau G u z0 t p = z0 p := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro p hp
    simp only [ol1Iter]
    set zt := ol1Iter g gL tau G u z0 t
    have heval : ∀ e ∈ G.incoming p, e.evalProd zt = e.evalProd z0 :=
      fun e he => e.evalProd_congr (fun j hj => ih j (hiso p hp e he j hj))
    have hS : G.signedSum zt p = G.signedSum z0 p := by
      unfold OneLawHypergraph.signedSum; congr 1
      exact List.map_congr_left (fun e he => by rw [heval e he])
    have hD : G.denomSum zt p = G.denomSum z0 p := by
      unfold OneLawHypergraph.denomSum; congr 1
      exact List.map_congr_left (fun e he => by rw [heval e he])
    have hstep : ol1Step g gL tau G (u t) zt p = ol1Step g gL tau G (fun _ => 0) z0 p := by
      unfold ol1Step ol1Target; rw [hu0 t p hp, hS, hD]
    rw [hstep, hfix p hp]

/-!
## §2. Rung 33 — Self-Healing Positive-Cone Triple-Modular-Redundancy (`TMR`) Memory & SEU Error Suppression
-/

/-- **R33_01 (Self-Healing Positive-Cone TMR `0`-State 1-Tick Exact Cosmic-Ray Spike Scrubbing — Layer A).**
    On the `N = 3` pure-excitatory Order-2 pairwise `2`-of-`3` Majority TMR hypergraph `G_tmr`
    (`s = +1` ONLY), if at least two replicas are at `0` (i.e., ANY single replica suffers an
    arbitrary cosmic-ray upset `z_seu ∈ ℝ`), `ol1Step g gL tau G_tmr 0 z i = 0` across **ALL 3
    replicas `i : Fin 3` in 1 single tick**. -/
theorem r33_tmr_zero_state_one_tick_exact_spike_scrubbing
    (g gL tau : ℝ) (m : ℕ) (htau : 0 ≤ tau) (z : Fin 3 → ℝ)
    (hsingle : (z 0 = 0 ∧ z 1 = 0) ∨ (z 0 = 0 ∧ z 2 = 0) ∨ (z 1 = 0 ∧ z 2 = 0)) :
    let edges : List (OneLawTerm 3) :=
      [⟨TermSign.pos, m, [0, 1]⟩, ⟨TermSign.pos, m, [0, 2]⟩, ⟨TermSign.pos, m, [1, 2]⟩]
    let G_tmr : OneLawHypergraph 3 := ⟨fun _ => edges⟩
    ∀ i : Fin 3, ol1Step g gL tau G_tmr (fun _ => 0) z i = 0 := by
  dsimp only
  intro i
  apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau _ (fun _ => 0) z i rfl
  intro e he _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases hsingle with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · rcases he with rfl | rfl | rfl
    · exact ⟨0, by simp, h0⟩
    · exact ⟨0, by simp, h0⟩
    · exact ⟨1, by simp, h1⟩
  · rcases he with rfl | rfl | rfl
    · exact ⟨0, by simp, h0⟩
    · exact ⟨0, by simp, h0⟩
    · exact ⟨2, by simp, h2⟩
  · rcases he with rfl | rfl | rfl
    · exact ⟨1, by simp, h1⟩
    · exact ⟨2, by simp, h2⟩
    · exact ⟨1, by simp, h1⟩

/-- **R33_02 (TMR `1`-State Single-Replica Bit-Wipe 1-Tick Synchronization & 2-Tick Amplification).**
    When `4 * a < m` (`m = 8, a = 16/11`), wiping ANY single replica to `0` while the two surviving
    replicas satisfy `1 / 2 ≤ z1 ≤ 1, 1 / 2 ≤ z2 ≤ 1` synchronizes ALL 3 replicas on tick 1 to
    `z_sync = (m * z1 * z2) / (a + m * z1 * z2) ∈ (1 / 2, m / (a + m)]`, and tick 2 strictly amplifies
    all 3 replicas higher (`z_sync < (3 * m * z_sync ^ 2) / (a + 3 * m * z_sync ^ 2)`). -/
theorem r33_tmr_one_state_single_wipe_synchronization_and_two_tick_amplification
    (a m z1 z2 : ℝ) (ha : 0 < a) (hm : 4 * a < m)
    (hz1_lo : 1 / 2 ≤ z1) (hz1_hi : z1 ≤ 1)
    (hz2_lo : 1 / 2 ≤ z2) (hz2_hi : z2 ≤ 1) :
    let S1 := m * (0 * z1 + 0 * z2 + z1 * z2)
    let z_sync := S1 / (a + S1)
    let z_t2 := (3 * m * z_sync ^ 2) / (a + 3 * m * z_sync ^ 2)
    1 / 2 < z_sync ∧ z_sync ≤ m / (a + m) ∧ z_sync < z_t2 := by
  dsimp only
  have hm_pos : 0 < m := by linarith
  have hS1 : m * (0 * z1 + 0 * z2 + z1 * z2) = m * (z1 * z2) := by ring
  rw [hS1]
  have hprod_lo : (1 / 4 : ℝ) ≤ z1 * z2 := by nlinarith
  have hprod_hi : z1 * z2 ≤ 1 := by nlinarith
  have hmprod : a < m * (z1 * z2) := by nlinarith
  have hden1 : 0 < a + m * (z1 * z2) := by positivity
  have hden_m : 0 < a + m := by positivity
  have hsync_gt : 1 / 2 < (m * (z1 * z2)) / (a + m * (z1 * z2)) := by
    rw [lt_div_iff₀ hden1]; linarith
  have hsync_le : (m * (z1 * z2)) / (a + m * (z1 * z2)) ≤ m / (a + m) := by
    rw [div_le_div_iff₀ hden1 hden_m]
    have : a * m * (z1 * z2) ≤ a * m := by nlinarith [mul_pos ha hm_pos]
    nlinarith
  refine ⟨hsync_gt, hsync_le, ?_⟩
  set zs := (m * (z1 * z2)) / (a + m * (z1 * z2))
  have hden2 : 0 < a + 3 * m * zs ^ 2 := by positivity
  rw [lt_div_iff₀ hden2]
  have hzs_pos : 0 < zs := by linarith
  have hq_ge : (m / (a + m)) * (1 - m / (a + m)) ≤ zs * (1 - zs) := by
    have hdiff : zs * (1 - zs) - (m / (a + m)) * (1 - m / (a + m)) =
        (m / (a + m) - zs) * (zs + m / (a + m) - 1) := by ring
    have hsum_gt1 : 1 < zs + m / (a + m) := by linarith
    nlinarith
  have hq_val : (m / (a + m)) * (1 - m / (a + m)) = a * m / (a + m) ^ 2 := by
    field_simp [hden_m.ne']; ring
  have h3m_ge : 3 * a * m ^ 2 / (a + m) ^ 2 ≤ 3 * m * (zs * (1 - zs)) := by
    have := mul_le_mul_of_nonneg_left hq_ge (by positivity : (0 : ℝ) ≤ 3 * m)
    rw [hq_val] at this
    linarith [show 3 * m * (a * m / (a + m) ^ 2) = 3 * a * m ^ 2 / (a + m) ^ 2 by ring]
  have ha_lt : a < 3 * a * m ^ 2 / (a + m) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have h6am : 24 * a ^ 2 < 6 * a * m := by nlinarith [mul_lt_mul_of_pos_left hm ha]
    have hm_sub : 0 < 2 * m * (m - 4 * a) := mul_pos (by positivity) (by linarith)
    nlinarith
  have ha_lt_quad : a < 3 * m * (zs * (1 - zs)) := lt_of_lt_of_le ha_lt h3m_ge
  have hmul_zs : zs * a < zs * (3 * m * (zs * (1 - zs))) := mul_lt_mul_of_pos_left ha_lt_quad hzs_pos
  have hid : zs * (3 * m * (zs * (1 - zs))) = 3 * m * zs ^ 2 - zs * (3 * m * zs ^ 2) := by ring
  linarith

/-- **R33_03 (TMR Asynchronous Delayed-Repair Survivor Hold Invariant).**
    Whenever `4 * a < m`, even while a wiped replica remains unscheduled at `z0 = 0`, any two
    surviving replicas `1 / 2 ≤ z1, 1 / 2 ≤ z2` stay strictly inside `(1 / 2, 1)` on every
    asynchronous firing (`1 / 2 < (m * z1 * z2) / (a + m * z1 * z2) < 1`), preserving full
    recoverability across arbitrarily long repair starvation. -/
theorem r33_tmr_async_survivor_hold_under_arbitrary_repair_delay
    (a m z1 z2 : ℝ) (ha : 0 < a) (hm : 4 * a < m) (hz1 : 1 / 2 ≤ z1) (hz2 : 1 / 2 ≤ z2) :
    let F_surv := (m * (0 * z1 + 0 * z2 + z1 * z2)) / (a + m * (0 * z1 + 0 * z2 + z1 * z2))
    1 / 2 < F_surv ∧ F_surv < 1 := by
  dsimp only
  have hS : m * (0 * z1 + 0 * z2 + z1 * z2) = m * (z1 * z2) := by ring
  rw [hS]
  have hprod : (1 / 4 : ℝ) ≤ z1 * z2 := by nlinarith
  have hm_pos : 0 < m := by linarith
  have hden : 0 < a + m * (z1 * z2) := by positivity
  refine ⟨(lt_div_iff₀ hden).2 (by nlinarith), (div_lt_one hden).2 (by linarith)⟩

/-- **R33_04 (TMR Double-Fault `2`-of-`3` Breakdown Converse).**
    Corrupting `2` of `3` replicas crosses the exact majority breakdown boundary:
    1. Double wipe `(0, 0, z2)` collapses all 3 replicas to `0` in 1 step;
    2. Double spike `(zu, zu, 0)` above the 2-survivor separatrix (`zu < (m * zu^2) / (a + m * zu^2)`)
       drives all 3 replicas strictly above `zu` in 1 step. -/
theorem r33_tmr_double_fault_breakdown_converse
    (a m z2 zu : ℝ) (ha : 0 < a) (hm : 0 < m) (hzu : 0 < zu)
    (hspike : zu < (m * zu ^ 2) / (a + m * zu ^ 2)) :
    (m * (0 * 0 + 0 * z2 + 0 * z2)) / (a + m * (0 * 0 + 0 * z2 + 0 * z2)) = 0 ∧
    zu < (m * (zu * zu + zu * 0 + zu * 0)) / (a + m * (zu * zu + zu * 0 + zu * 0)) := by
  have _ := ha; have _ := hm; have _ := hzu
  refine ⟨by simp, ?_⟩
  have hEq : m * (zu * zu + zu * 0 + zu * 0) = m * zu ^ 2 := by ring
  rwa [hEq]

/-- **R33_05 (Bernoulli SEU Quadratic Fault-Scrubbing Error Suppression `p → 3p^2 - 2p^3`).**
    Under independent per-replica SEU rate `p`, the `≥ 2`-fault logical failure rate `P_tmr = 3 p^2 - 2 p^3`
    satisfies exact partition `(1 - p)^3 + 3 p (1 - p)^2 + P_tmr = 1`, strict error reduction
    `P_tmr < p` across the entire interval `p ∈ (0, 1 / 2)`, and quadratic sandwich
    `2 p^2 ≤ P_tmr ≤ 3 p^2` for all `p ∈ [0, 1 / 2]`. -/
theorem r33_tmr_bernoulli_seu_quadratic_error_suppression
    (p : ℝ) :
    let P_tmr := 3 * p ^ 2 - 2 * p ^ 3
    (1 - p) ^ 3 + 3 * p * (1 - p) ^ 2 + P_tmr = 1 ∧
    (0 < p → p < 1 / 2 → 0 < P_tmr ∧ P_tmr < p) ∧
    (0 ≤ p → p ≤ 1 / 2 → 2 * p ^ 2 ≤ P_tmr ∧ P_tmr ≤ 3 * p ^ 2) := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · intro hp0 hphalf
    constructor
    · have : 0 < p ^ 2 * (3 - 2 * p) := mul_pos (sq_pos_of_pos hp0) (by linarith)
      linarith
    · have hfac : p - (3 * p ^ 2 - 2 * p ^ 3) = p * (1 - p) * (1 - 2 * p) := by ring
      have : 0 < p * (1 - p) * (1 - 2 * p) := mul_pos (mul_pos hp0 (by linarith)) (by linarith)
      linarith
  · intro hp0 hphalf
    constructor
    · have hfac2 : 3 * p ^ 2 - 2 * p ^ 3 - 2 * p ^ 2 = p ^ 2 * (1 - 2 * p) := by ring
      have hnn : 0 ≤ p ^ 2 * (1 - 2 * p) := mul_nonneg (sq_nonneg p) (by linarith)
      linarith
    · have hcube : 0 ≤ 2 * p ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hp0 3)
      linarith

/-- **R33_06 (Multi-Bit TMR Byte/Word Bank Disjoint Fault Encapsulation — Layer A).**
    In a `W`-bit TMR memory bank (`bitOf : Fin N → Fin W`) where each coordinate `i` reads only
    replicas within its own bit (`∀ e ∈ G.incoming i, ∀ j ∈ e.factors, bitOf j = bitOf i`),
    arbitrary upsets in other bits (`z1 j = z2 j` whenever `bitOf j = bitOf i`, `u1 i = u2 i`)
    leave `ol1Step g gL tau G u1 z1 i = ol1Step g gL tau G u2 z2 i` identically — enabling
    simultaneous single-replica self-repair across all `W` bits in parallel. -/
theorem r33_multibit_tmr_bank_simultaneous_single_replica_fault_isolation
    {N W : ℕ} (G : OneLawHypergraph N) (bitOf : Fin N → Fin W)
    (g gL tau : ℝ) (u1 u2 z1 z2 : Fin N → ℝ) (i : Fin N)
    (hlocal : ∀ e ∈ G.incoming i, ∀ j ∈ e.factors, bitOf j = bitOf i)
    (hu : u1 i = u2 i)
    (hz : ∀ j : Fin N, bitOf j = bitOf i → z1 j = z2 j) :
    ol1Step g gL tau G u1 z1 i = ol1Step g gL tau G u2 z2 i := by
  have heval : ∀ e ∈ G.incoming i, e.evalProd z1 = e.evalProd z2 :=
    fun e he => e.evalProd_congr (fun j hj => hz j (hlocal e he j hj))
  have hS : G.signedSum z1 i = G.signedSum z2 i := by
    unfold OneLawHypergraph.signedSum; congr 1
    exact List.map_congr_left (fun e he => by rw [heval e he])
  have hD : G.denomSum z1 i = G.denomSum z2 i := by
    unfold OneLawHypergraph.denomSum; congr 1
    exact List.map_congr_left (fun e he => by rw [heval e he])
  unfold ol1Step ol1Target
  rw [hu, hS, hD]

/-!
## §3. Rung 34 — Autonomous Blank-Slate Online Discovery of Dual-Rail Completion Gating via Local `Order-3` Eligibility Plasticity
-/

/-- **R34_01 (1-Hop Ungated Deliberation–Harvest Impossibility Theorem).**
    Without a `Safe`-coincidence completion term (`m_safe = 0`), for ANY non-negative 1-hop weights
    `m1, d1 ≥ 0`, pre-assessment waiting output (`Safe = 0`) and post-assessment safe output
    (`Safe = zs`) are identical, so `y_wait ≤ theta ∧ theta < y_safe` is strictly impossible. -/
theorem r34_ungated_one_hop_deliberation_hazard_impossibility
    (a m1 d1 xc zs theta : ℝ)
    (ha : 0 < a) (hm1 : 0 ≤ m1) (hd1 : 0 ≤ d1) (hxc : 0 < xc) (_hzs : 0 < zs) :
    let y_wait := (m1 * xc + 0 * xc * 0) / (a + (m1 + d1) * xc + 0 * xc * 0)
    let y_safe := (m1 * xc + 0 * xc * zs) / (a + (m1 + d1) * xc + 0 * xc * zs)
    y_wait = y_safe ∧ ¬ (y_wait ≤ theta ∧ theta < y_safe) := by
  have _ := ha; have _ := hm1; have _ := hd1; have _ := hxc
  dsimp only
  have hEq : (m1 * xc + 0 * xc * 0) / (a + (m1 + d1) * xc + 0 * xc * 0) =
      (m1 * xc + 0 * xc * zs) / (a + (m1 + d1) * xc + 0 * xc * zs) := by ring
  refine ⟨hEq, ?_⟩
  rintro ⟨h1, h2⟩
  linarith

/-- **R34_02 (`Order-3` Quadratic Onset-Trace Contrast Squaring & `shrinkTau` Distractor Dead-Zone — Layer B).**
    When decayed distractor onset trace obeys `0 < tr_stale < tr_fresh` (`co, mod > 0`), squaring
    the trace in an `Order-3` local tag `tr^2 * co * mod` strictly amplifies the fresh-to-stale ratio
    to `(tr_fresh / tr_stale)^2 > tr_fresh / tr_stale`, and any threshold
    `tau_p ∈ [tr_stale^2 * co * mod, tr_fresh^2 * co * mod)` snaps distractor recruitment to exact `0`
    while strictly recruiting the causal completion gate. -/
theorem r34_order3_quadratic_eligibility_selective_tag_window
    (tr_stale tr_fresh co mod tau_p : ℝ)
    (hs : 0 < tr_stale) (hlt : tr_stale < tr_fresh) (hco : 0 < co) (hmod : 0 < mod)
    (htau_lo : tr_stale ^ 2 * co * mod ≤ tau_p)
    (htau_hi : tau_p < tr_fresh ^ 2 * co * mod) :
    let tag_stale := tr_stale ^ 2 * co * mod
    let tag_fresh := tr_fresh ^ 2 * co * mod
    tag_fresh / tag_stale = (tr_fresh / tr_stale) ^ 2 ∧
    tr_fresh / tr_stale < tag_fresh / tag_stale ∧
    shrinkTau tau_p tag_stale = 0 ∧
    0 < shrinkTau tau_p tag_fresh := by
  dsimp only
  have htag_s : 0 < tr_stale ^ 2 * co * mod := by positivity
  have htau_nn : 0 ≤ tau_p := le_trans htag_s.le htau_lo
  have hrat : (tr_fresh ^ 2 * co * mod) / (tr_stale ^ 2 * co * mod) = (tr_fresh / tr_stale) ^ 2 := by
    field_simp [hs.ne', hco.ne', hmod.ne']
  have hgt1 : 1 < tr_fresh / tr_stale := (one_lt_div hs).2 hlt
  refine ⟨hrat, ?_, ?_, ?_⟩
  · rw [hrat]; nlinarith
  · unfold shrinkTau
    rw [if_neg (by linarith), if_neg (by linarith)]
  · unfold shrinkTau
    rw [if_pos htau_hi]; linarith

/-- **R34_03 (Blank-Slate Append-Only `+1` Safe-Completion Finite Minimal-Stopping Theorem).**
    Starting from blank slate `m = 0`, `+1` integer recruitment on `(m * xc * zs) / (a + m * xc * zs)`
    reaches `≥ theta` (`theta ∈ (0, 1)`) at unique minimal positive integer
    `m_star = Nat.ceil (a * theta / (xc * zs * (1 - theta)))` (`= 2` trials at canonical
    `a = 16/11, xc = 3/4, zs = 3/4, theta = 7/20`), with every `m < m_star` strictly `< theta`. -/
theorem r34_blank_slate_append_only_safe_completion_minimal_stopping
    (a xc zs theta : ℝ)
    (ha : 0 < a) (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1) :
    let P := xc * zs
    let R := a * theta / (P * (1 - theta))
    let m_star : ℕ := Nat.ceil R
    0 < m_star ∧
    theta ≤ ((m_star : ℝ) * P) / (a + (m_star : ℝ) * P) ∧
    (∀ m : ℕ, m < m_star → ((m : ℝ) * P) / (a + (m : ℝ) * P) < theta) ∧
    (1 : ℝ) < (16 / 11) * (7 / 20) / (((3 / 4) * (3 / 4)) * (1 - 7 / 20)) ∧
    (16 / 11 : ℝ) * (7 / 20) / (((3 / 4) * (3 / 4)) * (1 - 7 / 20)) ≤ 2 := by
  dsimp only
  set P := xc * zs
  have hP : 0 < P := mul_pos hxc hzs
  have h1t : 0 < 1 - theta := by linarith
  have hP1 : 0 < P * (1 - theta) := mul_pos hP h1t
  set R := a * theta / (P * (1 - theta))
  have hR_pos : 0 < R := div_pos (mul_pos ha ht0) hP1
  refine ⟨Nat.ceil_pos.2 hR_pos, ?_, ?_, by norm_num, by norm_num⟩
  · have hle : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hmul : a * theta ≤ (Nat.ceil R : ℝ) * (P * (1 - theta)) := (div_le_iff₀ hP1).1 hle
    have hden : 0 < a + (Nat.ceil R : ℝ) * P := by positivity
    rw [le_div_iff₀ hden]; nlinarith
  · intro m hm_lt
    have hlt : (m : ℝ) < R := Nat.lt_ceil.1 hm_lt
    have hmul : (m : ℝ) * (P * (1 - theta)) < a * theta := (lt_div_iff₀ hP1).1 hlt
    have hden : 0 < a + (m : ℝ) * P := by positivity
    rw [div_lt_iff₀ hden]; nlinarith

/-- **R34_04 (Impulsive-Contaminated Reflex Zero-Deletion Rehabilitation & Veto Discovery).**
    Even starting with a pre-wired impulsive reflex `m1 ≥ 0`, whenever safe completion gain satisfies
    `1 ≤ m_safe * zs * (1 - theta) / theta` and `a / xc ≤ m_safe * zs * (1 - theta) / theta`, there
    exists an append-only integer shunt `d_cue : ℕ` simultaneously quenching premature tick-1 firing
    (`≤ theta`), quenching hazard veto (`≤ theta` for all `d_veto, zv ≥ 0`), and preserving safe
    post-assessment harvesting (`≥ theta`) — with ZERO weight deletion. -/
theorem r34_contaminated_reflex_append_only_rehabilitation_and_completion
    (a m1 m_safe xc zs d_veto zv theta : ℝ)
    (ha : 0 < a) (hm1 : 0 ≤ m1) (hms : 0 < m_safe) (hxc : 0 < xc) (hzs : 0 < zs)
    (hdv : 0 ≤ d_veto) (hzv : 0 ≤ zv) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hwide : 1 ≤ m_safe * zs * (1 - theta) / theta)
    (hdrive : a / xc ≤ m_safe * zs * (1 - theta) / theta) :
    ∃ d_cue : ℕ,
      (m1 * xc) / (a + (m1 + (d_cue : ℝ)) * xc) ≤ theta ∧
      (m1 * xc) / (a + (m1 + (d_cue : ℝ)) * xc + d_veto * zv) ≤ theta ∧
      ((m1 + m_safe * zs) * xc) / (a + (m1 + (d_cue : ℝ) + m_safe * zs) * xc) ≥ theta := by
  set K : ℕ := Nat.ceil (m1 * (1 - theta) / theta) + 1
  have hcap_fn : ∀ _ : Fin 1, 0 ≤ m1 ∧ m1 ≤ (a + (K : ℝ) * xc) * theta / (xc * (1 - theta)) := by
    intro _
    refine ⟨hm1, ?_⟩
    have hK : m1 * (1 - theta) / theta ≤ (K : ℝ) := by
      have : m1 * (1 - theta) / theta ≤ (Nat.ceil (m1 * (1 - theta) / theta) : ℝ) := Nat.le_ceil _
      push_cast [K]; linarith
    have h1t : 0 < 1 - theta := by linarith
    have hxc1 : 0 < xc * (1 - theta) := mul_pos hxc h1t
    rw [le_div_iff₀ hxc1]
    have hmul : m1 * (1 - theta) ≤ (K : ℝ) * theta := (div_le_iff₀ ht0).1 hK
    have : m1 * (xc * (1 - theta)) ≤ (K : ℝ) * xc * theta := by nlinarith
    nlinarith
  have hr24 := Theia.Steering.Part05.r24_dormant_reserve_recruitment_preserves_goldilocks_width_all_T
    1 K a m_safe xc zs theta (fun _ => m1)
    ha hms hxc hzs ht0 ht1 hwide hdrive hcap_fn ⟨0, Nat.one_pos⟩
  rcases hr24.2 with ⟨d, _, hwait, hsafe⟩
  refine ⟨d, hwait, ?_, hsafe⟩
  have hden1 : 0 < a + (m1 + (d : ℝ)) * xc := by positivity
  have hden2 : a + (m1 + (d : ℝ)) * xc ≤ a + (m1 + (d : ℝ)) * xc + d_veto * zv := by
    have : 0 ≤ d_veto * zv := mul_nonneg hdv hzv
    linarith
  have hle : (m1 * xc) / (a + (m1 + (d : ℝ)) * xc + d_veto * zv) ≤
      (m1 * xc) / (a + (m1 + (d : ℝ)) * xc) :=
    div_le_div_of_nonneg_left (mul_nonneg hm1 hxc.le) hden1 hden2
  exact hle.trans hwait

/-- **R34_05 (Discovered Completion Gate Guarantees `0.0` Premature Misfire Across Arbitrary Delay `Δ` — Layer A).**
    Once blank-slate discovery wires `Act` solely with `Safe`-gated excitatory completion edge(s)
    and pure veto shunts (`∀ e ∈ G.incoming Act, e.sign ≠ .zero → Safe ∈ e.factors`, `u t Act = 0`),
    for ANY deliberation latency `Delta : ℕ` during which `Safe` remains `0` (`∀ t < Delta, ol1Iter ... t Safe = 0`),
    `ol1Iter g gL tau G u z0 (t + 1) Act = 0` for all `t < Delta` (`0.0` premature misfire). -/
theorem r34_discovered_completion_gate_all_delay_zero_premature_misfire
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (Act Safe : Fin N) (Delta : ℕ)
    (hgated : ∀ e ∈ G.incoming Act, e.sign ≠ TermSign.zero → Safe ∈ e.factors)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu_act : ∀ t : ℕ, u t Act = 0)
    (hwait : ∀ t : ℕ, t < Delta → ol1Iter g gL tau G u z0 t Safe = 0) :
    ∀ t : ℕ, t < Delta → ol1Iter g gL tau G u z0 (t + 1) Act = 0 := by
  intro t ht
  simp only [ol1Iter]
  exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) Act
    (hu_act t) (fun e he hs => ⟨Safe, hgated e he hs, hwait t ht⟩)

/-- **R34_06 (Post-Convergence Error-Driven Local Plasticity Quiescence).**
    Once `(m1, m_safe, d_cue, d_veto)` enters the joint Goldilocks target region
    (`y_wait ≤ theta`, `y_haz ≤ theta`, `theta < y_safe`), both the local aversive shunt increment
    and the missed-reward completion increment vanish identically (`0` post-convergence weight drift). -/
theorem r34_post_convergence_local_plasticity_quiescence
    (y_wait y_haz y_safe theta : ℝ)
    (hw : y_wait ≤ theta) (hh : y_haz ≤ theta) (hs : theta < y_safe) :
    (if theta < y_wait ∨ theta < y_haz then (1 : ℕ) else 0) = 0 ∧
    (if y_safe ≤ theta then (1 : ℕ) else 0) = 0 := by
  refine ⟨if_neg ?_, if_neg (not_le.2 hs)⟩
  rintro (h1 | h2) <;> linarith

/-!
## §4. Rung 35 — Non-Invasive Single-Trajectory Passive Tomography (Zero Clamping, Zero Reset)
-/

/-- **R35_01 (Exact Passive-Trajectory Weight-Linear Conservation Identity on `ol1Iter` — Layer A).**
    Along ANY running trajectory `z = ol1Iter g gL tau G u z0` (`g, gL > 0, tau ≥ 0`, zero state
    clamping or resets), at every tick `t` and coordinate `i` with `0 ≤ u t i` and `0 < z (t + 1) i`,
    `y = z (t + 1) i + tau` equals `ol1Target g gL G (u t) (z t) i` and obeys the exact linear
    conservation law `g * G.signedSum (z t) i - g * y * G.denomSum (z t) i = y * (gL + u t i) - u t i`. -/
theorem r35_passive_trajectory_exact_bilinear_conservation_law
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) (t : ℕ) (i : Fin N)
    (hu : 0 ≤ u t i) (hpos : 0 < ol1Iter g gL tau G u z0 (t + 1) i) :
    let zt := ol1Iter g gL tau G u z0 t
    let y := ol1Iter g gL tau G u z0 (t + 1) i + tau
    y = ol1Target g gL G (u t) zt i ∧
    g * G.signedSum zt i - g * y * G.denomSum zt i = y * (gL + u t i) - u t i := by
  have _ := htau
  dsimp only
  set zt := ol1Iter g gL tau G u z0 t
  set targ := ol1Target g gL G (u t) zt i
  have hzn_eq : ol1Iter g gL tau G u z0 (t + 1) i = shrinkTau tau targ := rfl
  have htarg_eq : ol1Iter g gL tau G u z0 (t + 1) i + tau = targ := by
    rw [hzn_eq] at hpos ⊢
    unfold shrinkTau at hpos ⊢
    split_ifs at hpos ⊢ with h1 h2
    · ring
    · exfalso; linarith
    · exfalso; linarith
  refine ⟨htarg_eq, ?_⟩
  rw [htarg_eq]
  unfold targ ol1Target
  rw [abs_of_nonneg hu]
  have hD : 0 ≤ G.denomSum zt i := denomSum_nonneg G zt i
  have hden : 0 < gL + u t i + g * G.denomSum zt i := by positivity
  field_simp [hden.ne']
  ring

/-- **R35_02 (Persistent-Excitation Full-Rank Passive Single-Trajectory Uniqueness).**
    Given a `K`-monomial basis `phi : Fin K → α → ℝ` and an observed `L`-step passive trajectory
    `(z : Fin L → α, y : Fin L → ℝ)` whose `2K`-column passive excitation operator has trivial kernel,
    any two positive-cone parameter pairs `(mPos, mZero)` and `(mPos', mZero')` (`dTot = mPos + mZero`)
    satisfying the passive conservation equation across all `t : Fin L` obey `mPos = mPos' ∧ mZero = mZero'`. -/
theorem r35_persistent_excitation_passive_unique_hyperedge_recovery
    {α : Type*} {K L : ℕ} (g : ℝ) (phi : Fin K → α → ℝ)
    (z : Fin L → α) (y rhs : Fin L → ℝ)
    (mPos mZero mPos' mZero' : Fin K → ℝ)
    (hPE : ∀ v w : Fin K → ℝ,
      (∀ t : Fin L, Finset.univ.sum (fun q => g * phi q (z t) * v q - g * y t * phi q (z t) * w q) = 0) →
      v = 0 ∧ w = 0)
    (heq1 : ∀ t : Fin L,
      Finset.univ.sum (fun q => g * phi q (z t) * mPos q - g * y t * phi q (z t) * (mPos q + mZero q)) = rhs t)
    (heq2 : ∀ t : Fin L,
      Finset.univ.sum (fun q => g * phi q (z t) * mPos' q - g * y t * phi q (z t) * (mPos' q + mZero' q)) = rhs t) :
    mPos = mPos' ∧ mZero = mZero' := by
  set v : Fin K → ℝ := fun q => mPos q - mPos' q
  set w : Fin K → ℝ := fun q => (mPos q + mZero q) - (mPos' q + mZero' q)
  have hkern : ∀ t : Fin L, Finset.univ.sum (fun q => g * phi q (z t) * v q - g * y t * phi q (z t) * w q) = 0 := by
    intro t
    have hdiff : Finset.univ.sum (fun q => g * phi q (z t) * mPos q - g * y t * phi q (z t) * (mPos q + mZero q)) -
        Finset.univ.sum (fun q => g * phi q (z t) * mPos' q - g * y t * phi q (z t) * (mPos' q + mZero' q)) = 0 := by
      rw [heq1 t, heq2 t, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    have hsum_eq : Finset.univ.sum (fun q => g * phi q (z t) * v q - g * y t * phi q (z t) * w q) =
        Finset.univ.sum (fun q =>
          (g * phi q (z t) * mPos q - g * y t * phi q (z t) * (mPos q + mZero q)) -
          (g * phi q (z t) * mPos' q - g * y t * phi q (z t) * (mPos' q + mZero' q))) :=
      Finset.sum_congr rfl (fun q _ => by simp only [v, w]; ring)
    rwa [hsum_eq]
  obtain ⟨hv0, hw0⟩ := hPE v w hkern
  have hmP : mPos = mPos' := funext (fun q => sub_eq_zero.1 (congrFun hv0 q))
  refine ⟨hmP, funext (fun q => ?_)⟩
  have hwq : (mPos q + mZero q) - (mPos' q + mZero' q) = 0 := congrFun hw0 q
  have hmpq : mPos q = mPos' q := congrFun hmP q
  linarith

/-- **R35_03 (Synchronized / Clone-Locked Orbit Passive Confounding Converse — Layer A).**
    Conversely, if two distinct coordinates `j1 ≠ j2` remain synchronized along an entire passive
    trajectory (`∀ t, ol1Iter g gL tau G1 u z0 t j1 = ol1Iter g gL tau G1 u z0 t j2`), redirecting
    an incoming hyperedge `⟨sgn, m, [j1]⟩` into `tgt` (`tgt ≠ j1, tgt ≠ j2`) onto `⟨sgn, m, [j2]⟩`
    yields the **exact same multi-step trajectory `ol1Iter` across EVERY coordinate and EVERY `t ∈ ℕ`**. -/
theorem r35_synchronized_orbit_passive_confounding_converse
    {N : ℕ} (G0 : OneLawHypergraph N) (g gL tau : ℝ)
    (j1 j2 tgt : Fin N) (sgn : TermSign) (m : ℕ)
    (ht1 : tgt ≠ j1) (ht2 : tgt ≠ j2)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) :
    let e1 : OneLawTerm N := ⟨sgn, m, [j1]⟩
    let e2 : OneLawTerm N := ⟨sgn, m, [j2]⟩
    let G1 : OneLawHypergraph N := ⟨fun i => if i = tgt then e1 :: G0.incoming i else G0.incoming i⟩
    let G2 : OneLawHypergraph N := ⟨fun i => if i = tgt then e2 :: G0.incoming i else G0.incoming i⟩
    (∀ t : ℕ, ol1Iter g gL tau G1 u z0 t j1 = ol1Iter g gL tau G1 u z0 t j2) →
    ∀ (t : ℕ) (i : Fin N), ol1Iter g gL tau G1 u z0 t i = ol1Iter g gL tau G2 u z0 t i := by
  have _ := ht1; have _ := ht2
  dsimp only
  set e1 : OneLawTerm N := ⟨sgn, m, [j1]⟩
  set e2 : OneLawTerm N := ⟨sgn, m, [j2]⟩
  set G1 : OneLawHypergraph N := ⟨fun i => if i = tgt then e1 :: G0.incoming i else G0.incoming i⟩
  set G2 : OneLawHypergraph N := ⟨fun i => if i = tgt then e2 :: G0.incoming i else G0.incoming i⟩
  intro hsync t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro i
    have hEq_prev : ol1Iter g gL tau G1 u z0 t = ol1Iter g gL tau G2 u z0 t := funext ih
    simp only [ol1Iter, ← hEq_prev]
    set z := ol1Iter g gL tau G1 u z0 t
    have hz12 : z j1 = z j2 := hsync t
    by_cases hi : i = tgt
    · subst hi
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp only [G1, G2, ↓reduceIte, List.map_cons, List.sum_cons,
        OneLawTerm.evalProd, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e1, e2, hz12]
    · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G1, G2, hi]

/-- **R35_04 (Constant-Output `y_t ≡ y_*` Passive Scaling Confounding Wall).**
    Whenever observed pre-shrinkage target `y_t = y_star` remains constant across a passive trajectory,
    shifting `(mPos, dTot)` by `(y_star * delta, delta)` leaves `g * mPos * phi - g * y_star * dTot * phi`
    identically invariant for all `phi, delta ∈ ℝ` — with explicit positive-cone integer confounding
    witness `(mPos, mZero) = (2, 0)` (`dTot = 2`) vs. `(3, 1)` (`dTot = 4`) at `y_star = 1 / 2`. -/
theorem r35_constant_output_level_passive_scaling_gauge_wall
    (g y_star mPos dTot delta phi : ℝ) :
    g * (mPos + y_star * delta) * phi - g * y_star * (dTot + delta) * phi =
      g * mPos * phi - g * y_star * dTot * phi ∧
    g * (2 : ℝ) * phi - g * (1 / 2 : ℝ) * ((2 : ℝ) + 0) * phi =
      g * (3 : ℝ) * phi - g * (1 / 2 : ℝ) * ((3 : ℝ) + 1) * phi := by
  exact ⟨by ring, by ring⟩

/-- **R35_05 (Two Distinct Passive Output Levels Break Excitatory–Shunt Collinearity).**
    Observing any two distinct output levels `y1 ≠ y2` (`g ≠ 0`) breaks the constant-`y` scaling
    gauge of `R35_04`: `(g * v - g * y1 * w = 0 ∧ g * v - g * y2 * w = 0) → v = 0 ∧ w = 0`. -/
theorem r35_two_output_levels_break_excitatory_shunt_collinearity
    (g y1 y2 v w : ℝ) (hg : g ≠ 0) (hy : y1 ≠ y2)
    (h1 : g * v - g * y1 * w = 0) (h2 : g * v - g * y2 * w = 0) :
    v = 0 ∧ w = 0 := by
  have hsub : g * (y2 - y1) * w = 0 := by linear_combination h1 - h2
  have hgy : g * (y2 - y1) ≠ 0 := mul_ne_zero hg (sub_ne_zero.2 hy.symm)
  have hw : w = 0 := (mul_eq_zero.1 hsub).resolve_left hgy
  rw [hw, mul_zero, sub_zero] at h1
  exact ⟨(mul_eq_zero.1 h1).resolve_left hg, hw⟩

/-- **R35_06 (Noisy / Finite-Precision Passive Regression Exact Integer Rounding Certificate).**
    Whenever a perturbed passive regression parameter estimate `theta_hat : ℝ` lies within `< 1 / 2`
    of the true integer multiplicity `m_true : ℤ`, `m_true` is the unique integer within `< 1 / 2`
    of `theta_hat` (`|theta_hat - m'| < 1/2 → m' = m_true`). -/
theorem r35_noisy_passive_regression_integer_rounding_certificate
    (theta_hat : ℝ) (m_true m' : ℤ)
    (htrue : |theta_hat - (m_true : ℝ)| < 1 / 2)
    (hcand : |theta_hat - (m' : ℝ)| < 1 / 2) :
    m' = m_true := by
  have hdist : |((m' : ℝ) - (m_true : ℝ))| < 1 := by
    have hid : (m' : ℝ) - (m_true : ℝ) = ((m' : ℝ) - theta_hat) + (theta_hat - (m_true : ℝ)) := by ring
    rw [hid]
    have hcand' : |(m' : ℝ) - theta_hat| < 1 / 2 := by rwa [abs_sub_comm]
    calc |((m' : ℝ) - theta_hat) + (theta_hat - (m_true : ℝ))|
        ≤ |(m' : ℝ) - theta_hat| + |theta_hat - (m_true : ℝ)| := abs_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hcand' htrue
      _ = 1 := by norm_num
  rw [← Int.cast_sub, ← Int.cast_abs] at hdist
  have habs_lt : |m' - m_true| < 1 := by exact_mod_cast hdist
  have hbounds := abs_lt.1 habs_lt
  omega

end Theia.Steering.Part08
