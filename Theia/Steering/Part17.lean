import Mathlib
import Theia.Steering.Part15
import Arche.Core.Async
import Arche.Phase.MinskyISA

/-!
# `Theia.Steering.Part17` — One-Law Steering Foundations Rungs 68–71

Mechanizes `24` Wave-6 Cryogenic Quantum Error Correction, Relational `Datalog`, Multi-Horizon
Reachability/Viability & Proof-Carrying Runtime Interlock theorems (`16` Layer-A `OneLawHypergraph`
laws + `0` Layer-B + `8` Layer-C laws, `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`
only, leaving `OneLawSteeringFoundations{,Part2..Part15}.lean` permanently frozen).
-/

set_option autoImplicit false

namespace Theia.Steering.Part17
open Arche.Core.Async
open Arche.Phase.MinskyISA

open Real
open scoped BigOperators
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3
open Theia.Steering.Part06
open Theia.Steering.Part07
open Theia.Steering.Part09


/-! ## §1. Rung 68 — `0.0 W` Cryogenic Surface/Toric Stabilizer Syndrome & Defect Localization -/

/-- **R68_01 (Quiescent Positive-Cone `XOR_4` Stabilizer Syndrome `16/16` Parity Truth — Layer A).**
    On `OneLawHypergraph N`, let `odd_A` (`q1 ⊕ q2`) and `odd_B` (`q3 ⊕ q4`) feed stabilizer node `syn`
    via `[⟨.pos, m_ex, [odd_A]⟩, ⟨.pos, m_ex, [odd_B]⟩, ⟨.zero, m_sh, [odd_A, odd_B]⟩]` (`u syn = 0`).
    Whenever single-pair excitation exceeds `tau` while dual-pair coincidence shunt `(0, m_sh, [odd_A, odd_B])`
    quenches `(z_pair, z_pair)` to `≤ tau`:
    1. On clean cycles (`q1 = q2 = q3 = q4 = false`), `G.signedSum z syn = 0` and `ol1Step = 0`;
    2. Across **all `16 / 16` 4-qubit error patterns `(q1, q2, q3, q4)`**, `0 < ol1Step ... syn` holds
       if and only if `xor (xor q1 q2) (xor q3 q4) = true` (odd error weight `{1, 3}`). -/
theorem r68_positive_cone_xor4_stabilizer_quiescent_and_16of16_parity
    {N : ℕ} (G : OneLawHypergraph N) (odd_A odd_B syn : Fin N) (m_ex m_sh : ℕ)
    (g gL tau z_pair : ℝ) (u z : Fin N → ℝ)
    (q1 q2 q3 q4 : Bool)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzp : 0 ≤ z_pair)
    (hinc : G.incoming syn =
      [⟨TermSign.pos, m_ex, [odd_A]⟩, ⟨TermSign.pos, m_ex, [odd_B]⟩,
       ⟨TermSign.zero, m_sh, [odd_A, odd_B]⟩])
    (hu0 : u syn = 0)
    (hA : z odd_A = if xor q1 q2 then z_pair else 0)
    (hB : z odd_B = if xor q3 q4 then z_pair else 0)
    (h_one : tau < (g * (m_ex : ℝ) * z_pair) / (gL + g * (m_ex : ℝ) * z_pair))
    (h_two : (2 * g * (m_ex : ℝ) * z_pair) /
        (gL + g * (2 * (m_ex : ℝ) * z_pair + (m_sh : ℝ) * (z_pair * z_pair))) ≤ tau) :
    ((q1 = false ∧ q2 = false ∧ q3 = false ∧ q4 = false) →
      G.signedSum z syn = 0 ∧ ol1Step g gL tau G u z syn = 0) ∧
    (0 < ol1Step g gL tau G u z syn ↔ xor (xor q1 q2) (xor q3 q4) = true) := by
  have hcase_00 : z odd_A = 0 → z odd_B = 0 →
      G.signedSum z syn = 0 ∧ ol1Step g gL tau G u z syn = 0 := by
    intro hA0 hB0
    have hS0 : G.signedSum z syn = 0 := by
      unfold OneLawHypergraph.signedSum
      rw [hinc]
      simp [OneLawTerm.evalProd, TermSign.toReal, hA0, hB0]
    refine ⟨hS0, ?_⟩
    unfold ol1Step ol1Target
    rw [hu0, hS0, mul_zero, add_zero, zero_div]
    exact shrinkTau_zero htau
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hcase_00 (by simp [hA]) (by simp [hB])
  · cases h12 : xor q1 q2 <;> cases h34 : xor q3 q4
    · have h0 := (hcase_00 (by simp [hA, h12]) (by simp [hB, h34])).2
      simp [h0]
    · have hA0 : z odd_A = 0 := by simp [hA, h12]
      have hB1 : z odd_B = z_pair := by simp [hB, h34]
      have hStep : 0 < ol1Step g gL tau G u z syn := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc, hu0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hA0, hB1, mul_zero, zero_add, abs_zero, abs_of_nonneg hzp]
        have heq : (g * ((m_ex : ℝ) * z_pair)) / (gL + g * ((m_ex : ℝ) * z_pair)) =
            (g * (m_ex : ℝ) * z_pair) / (gL + g * (m_ex : ℝ) * z_pair) := by ring
        rw [heq]
        unfold shrinkTau
        rw [if_pos h_one]
        linarith
      simp [hStep]
    · have hA1 : z odd_A = z_pair := by simp [hA, h12]
      have hB0 : z odd_B = 0 := by simp [hB, h34]
      have hStep : 0 < ol1Step g gL tau G u z syn := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc, hu0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hA1, hB0, mul_zero, add_zero, abs_zero, abs_of_nonneg hzp, zero_add]
        have heq : (g * ((m_ex : ℝ) * z_pair)) / (gL + g * ((m_ex : ℝ) * z_pair)) =
            (g * (m_ex : ℝ) * z_pair) / (gL + g * (m_ex : ℝ) * z_pair) := by ring
        rw [heq]
        unfold shrinkTau
        rw [if_pos h_one]
        linarith
      simp [hStep]
    · have hA1 : z odd_A = z_pair := by simp [hA, h12]
      have hB1 : z odd_B = z_pair := by simp [hB, h34]
      have hStep0 : ol1Step g gL tau G u z syn = 0 := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc, hu0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hA1, hB1, abs_of_nonneg hzp, abs_of_nonneg (mul_nonneg hzp hzp), abs_zero,
          zero_add]
        have heq : (g * ((m_ex : ℝ) * z_pair + (m_ex : ℝ) * z_pair)) /
            (gL + g * ((m_ex : ℝ) * z_pair + ((m_ex : ℝ) * z_pair + (m_sh : ℝ) * (z_pair * z_pair)))) =
            (2 * g * (m_ex : ℝ) * z_pair) /
            (gL + g * (2 * (m_ex : ℝ) * z_pair + (m_sh : ℝ) * (z_pair * z_pair))) := by ring
        rw [heq]
        have hden : 0 < gL + g * (2 * (m_ex : ℝ) * z_pair + (m_sh : ℝ) * (z_pair * z_pair)) := by
          positivity
        have hy_nn : 0 ≤ (2 * g * (m_ex : ℝ) * z_pair) /
            (gL + g * (2 * (m_ex : ℝ) * z_pair + (m_sh : ℝ) * (z_pair * z_pair))) :=
          div_nonneg (by positivity) hden.le
        unfold shrinkTau
        rw [if_neg (not_lt.2 h_two), if_neg (by linarith)]
      simp [hStep0]

/-- **R68_02 (Zero-Watt Cryogenic Standby Power on Error-Free Cycles vs. Signed Standing Burn — Layer A).**
    Across ANY finite cryogenic syndrome/decoder bank `CryoBank : Finset (Fin N)` on a positive-cone
    `OneLawHypergraph N` where every excitatory edge carries at least one clean-zero error rail
    (`z_clean q = 0`) and `u v = 0`, every node sits at `ol1Target = 0` and the entire bank dissipates
    **exact `0.0 W` two-rail Kirchhoff Joule power** (crediting & calling
    `r36_thomson_minimum_joule_heat_and_zero_dark_power_identity`), whereas `M_chk ≥ 1` signed balanced
    comparators at bias `p_bias > 0` burn `2 * M_chk * g * m * p_bias > 0` continuous standing Watts. -/
theorem r68_zero_watt_cryogenic_standby_vs_signed_comparator_burn
    {N : ℕ} (G : OneLawHypergraph N) (CryoBank : Finset (Fin N))
    (g gL : ℝ) (u z_clean : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL)
    (hu0 : ∀ v ∈ CryoBank, u v = 0)
    (hposG : ∀ v ∈ CryoBank, ∀ e ∈ G.incoming v, e.sign ≠ TermSign.neg)
    (hquiescent : ∀ v ∈ CryoBank, ∀ e ∈ G.incoming v, e.sign = TermSign.pos →
      ∃ q ∈ e.factors, z_clean q = 0) :
    (∀ v ∈ CryoBank, G.signedSum z_clean v = 0 ∧ ol1Target g gL G u z_clean v = 0) ∧
    (∑ v ∈ CryoBank,
      (let G_pos := u v + g * G.signedSum z_clean v
       let G_gnd := gL + g * (G.denomSum z_clean v - G.signedSum z_clean v)
       let V_star := G_pos / (G_pos + G_gnd)
       (1 - V_star) ^ 2 * G_pos + V_star ^ 2 * G_gnd)) = 0 ∧
    (∀ (M_chk m : ℕ) (p_bias : ℝ), 1 ≤ M_chk → 1 ≤ m → 0 < p_bias →
      0 < 2 * (M_chk : ℝ) * g * (m : ℝ) * p_bias) := by
  have hS0 : ∀ v ∈ CryoBank, G.signedSum z_clean v = 0 := by
    intro v hv
    unfold OneLawHypergraph.signedSum
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    cases hs : e.sign
    · exact absurd hs (hposG v hv e he)
    · simp [TermSign.toReal]
    · obtain ⟨q, hq, hzq⟩ := hquiescent v hv e he hs
      rw [OneLawTerm.evalProd_eq_zero_of_mem e z_clean hq hzq, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    refine ⟨hS0 v hv, ?_⟩
    unfold ol1Target
    rw [hu0 v hv, hS0 v hv, mul_zero, add_zero, zero_div]
  · refine Finset.sum_eq_zero fun v hv => ?_
    dsimp only
    have hGp0 : u v + g * G.signedSum z_clean v = 0 := by
      rw [hu0 v hv, hS0 v hv, mul_zero, add_zero]
    have hGg_pos : 0 < gL + g * (G.denomSum z_clean v - G.signedSum z_clean v) := by
      rw [hS0 v hv, sub_zero]
      have hD_nn : 0 ≤ G.denomSum z_clean v := denomSum_nonneg G z_clean v
      nlinarith
    have hthom := r36_thomson_minimum_joule_heat_and_zero_dark_power_identity
      (u v + g * G.signedSum z_clean v)
      (gL + g * (G.denomSum z_clean v - G.signedSum z_clean v))
      0 (by linarith) hGg_pos
    exact hthom.2.2.2.2.2.2 hGp0
  · intro M_chk m p_bias hM hm hp
    have hMp : (0 : ℝ) < (M_chk : ℝ) := Nat.cast_pos.2 (by omega)
    have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    positivity

/-- Cyclic predecessor `(i - 1) mod L` on `Fin L` (`L ≥ 1`). -/
def r68_toricPrev (L : ℕ) [NeZero L] (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

/-- Cyclic successor `(i + 1) mod L` on `Fin L` (`L ≥ 1`). -/
def r68_toricNext (L : ℕ) [NeZero L] (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩

/-- Plaquette boundary operator `∂_2(c)` mapping `Z`-plaquette subset `c` to data-qubit edges `(r, col, isVert)`. -/
def r68_toricPlaqBoundary (L : ℕ) [NeZero L] (c : Fin L → Fin L → Bool)
    (r col : Fin L) (isVert : Bool) : Bool :=
  if isVert then xor (c r col) (c r (r68_toricPrev L col))
  else xor (c r col) (c (r68_toricPrev L r) col)

/-- `X`-star coboundary syndrome `σ_X(e_Z)` at vertex `(r, col)` (4 incident edges). -/
def r68_toricStarSyndrome (L : ℕ) [NeZero L] (eZ : Fin L → Fin L → Bool → Bool)
    (r col : Fin L) : Bool :=
  xor (xor (eZ r col false) (eZ r (r68_toricPrev L col) false))
      (xor (eZ r col true)  (eZ (r68_toricPrev L r) col true))

/-- `Z`-plaquette syndrome `σ_Z(e_X)` at face `(r, col)` (4 boundary edges). -/
def r68_toricPlaqSyndrome (L : ℕ) [NeZero L] (eX : Fin L → Fin L → Bool → Bool)
    (r col : Fin L) : Bool :=
  xor (xor (eX r col false) (eX (r68_toricNext L r) col false))
      (xor (eX r col true)  (eX r (r68_toricNext L col) true))

/-- **R68_03 (Toric Code Homological Trivial-Stabilizer-Loop Invariance `∂_1 ∘ ∂_2 = 0` — Layer C).**
    On ANY `L × L` periodic toric lattice (`L ≥ 1`) and EVERY subset of plaquette stabilizers
    `c : Fin L → Fin L → Bool`, the induced homological boundary loop `r68_toricPlaqBoundary L c`
    excites **identically `false` (`0`) `X`-star syndrome at every vertex `(r, col)`**. -/
theorem r68_toric_homological_trivial_loop_zero_syndrome
    (L : ℕ) [NeZero L] (c : Fin L → Fin L → Bool) (r col : Fin L) :
    r68_toricStarSyndrome L (r68_toricPlaqBoundary L c) r col = false := by
  dsimp only [r68_toricStarSyndrome, r68_toricPlaqBoundary]
  cases c r col <;> cases c (r68_toricPrev L r) col <;>
    cases c r (r68_toricPrev L col) <;> cases c (r68_toricPrev L r) (r68_toricPrev L col) <;> rfl

/-- Single-qubit non-identity Pauli error species `{X, Y, Z}`. -/
inductive r68_Pauli : Type
  | errX | errY | errZ
  deriving DecidableEq, Repr

/-- Single-qubit `X`-component indicator (`true` for `X` and `Y`). -/
def r68_hasX : r68_Pauli → Bool
  | .errX => true | .errY => true | .errZ => false

/-- Single-qubit `Z`-component indicator (`true` for `Z` and `Y`). -/
def r68_hasZ : r68_Pauli → Bool
  | .errX => false | .errY => true | .errZ => true

/-- Single-qubit error field on the `d = 3` (`18`-qubit) torus. -/
def r68_singleErrField (q : Fin 3 × Fin 3 × Bool) (flag : Bool) : Fin 3 → Fin 3 → Bool → Bool :=
  fun r col isV => if (r, col, isV) = q then flag else false

/-- **R68_04 (Exhaustive `d = 3` [`18`-Qubit, `54` Pauli `{X, Y, Z}`] Single-Qubit Syndrome Injectivity — Layer C).**
    Across all `54` single-qubit Pauli `{X, Y, Z}` errors on the `3 × 3` (`18`-qubit) toric code,
    the joint `(Z-plaquette, X-star)` syndrome map is **100% injective** (`0` single-qubit syndrome aliasing). -/
theorem r68_d3_toric_54_single_qubit_pauli_syndrome_injectivity :
    ∀ (q1 q2 : Fin 3 × Fin 3 × Bool) (p1 p2 : r68_Pauli),
      (∀ r col : Fin 3,
        r68_toricPlaqSyndrome 3 (r68_singleErrField q1 (r68_hasX p1)) r col =
          r68_toricPlaqSyndrome 3 (r68_singleErrField q2 (r68_hasX p2)) r col) →
      (∀ r col : Fin 3,
        r68_toricStarSyndrome 3 (r68_singleErrField q1 (r68_hasZ p1)) r col =
          r68_toricStarSyndrome 3 (r68_singleErrField q2 (r68_hasZ p2)) r col) →
      q1 = q2 ∧ p1 = p2 := by
  intro q1 q2 p1 p2
  revert q1 q2
  cases p1 <;> cases p2 <;> decide

/-- **R68_05 (Positive-Cone Order-2 Defect-Pair Coincidence Exact 1-Hot Qubit Localization — Layer A).**
    On `OneLawHypergraph N`, when each data-qubit localizer `loc q` (`u = 0`) receives `[⟨.pos, m_loc, [p1 q, p2 q]⟩]`
    from its unique unordered stabilizer pair `{p1 q, p2 q}` (`p1 q ≠ p2 q`), any single-qubit fault
    exciting `{p1 q_err, p2 q_err}` to `z_syn > 0` (with all other syndromes at `0`) fires `ol1Step ... (loc q_err) > 0`
    while holding **`ol1Step ... (loc q) = 0` for EVERY `q ≠ q_err`** (`0.0` false-qubit leak). -/
theorem r68_order2_defect_pair_coincidence_exact_1hot_localization
    {N Q : ℕ} (G : OneLawHypergraph N) (loc p1 p2 : Fin Q → Fin N) (q_err : Fin Q) (m_loc : ℕ)
    (g gL tau z_syn : ℝ) (u z : Fin N → ℝ)
    (hgL : 0 < gL) (htau : 0 ≤ tau) (hzs : 0 ≤ z_syn)
    (hinc : ∀ q : Fin Q, G.incoming (loc q) = [⟨TermSign.pos, m_loc, [p1 q, p2 q]⟩])
    (hu0 : ∀ q : Fin Q, u (loc q) = 0)
    (hdistinct : ∀ q : Fin Q, p1 q ≠ p2 q)
    (hunique_pair : ∀ q : Fin Q, q ≠ q_err →
      ¬ ((p1 q = p1 q_err ∨ p1 q = p2 q_err) ∧ (p2 q = p1 q_err ∨ p2 q = p2 q_err)))
    (hz_on1 : z (p1 q_err) = z_syn) (hz_on2 : z (p2 q_err) = z_syn)
    (hz_off : ∀ v : Fin N, v ≠ p1 q_err → v ≠ p2 q_err → z v = 0)
    (hfire : tau < (g * (m_loc : ℝ) * (z_syn * z_syn)) / (gL + g * (m_loc : ℝ) * (z_syn * z_syn))) :
    0 < ol1Step g gL tau G u z (loc q_err) ∧
    (∀ q : Fin Q, q ≠ q_err → ol1Step g gL tau G u z (loc q) = 0) := by
  have _ := hgL
  have _ := hdistinct
  refine ⟨?_, ?_⟩
  · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc q_err, hu0 q_err]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      hz_on1, hz_on2, abs_zero, zero_add, abs_of_nonneg (mul_nonneg hzs hzs)]
    have heq : (g * ((m_loc : ℝ) * (z_syn * z_syn))) / (gL + g * ((m_loc : ℝ) * (z_syn * z_syn))) =
        (g * (m_loc : ℝ) * (z_syn * z_syn)) / (gL + g * (m_loc : ℝ) * (z_syn * z_syn)) := by ring
    rw [heq]
    unfold shrinkTau
    rw [if_pos hfire]
    linarith
  · intro q hq_ne
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z (loc q) (hu0 q) ?_
    intro e he _
    rw [hinc q, List.mem_singleton] at he; subst he
    by_cases h1 : p1 q = p1 q_err ∨ p1 q = p2 q_err
    · have h2_not : ¬ (p2 q = p1 q_err ∨ p2 q = p2 q_err) := fun h2 =>
        hunique_pair q hq_ne ⟨h1, h2⟩
      refine ⟨p2 q, by simp, hz_off (p2 q) (fun h => h2_not (Or.inl h)) (fun h => h2_not (Or.inr h))⟩
    · refine ⟨p1 q, by simp, hz_off (p1 q) (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h))⟩

/-- **R68_06 (Distance-`3` Non-Contractible Homological Logical Cycle Syndrome-Invisibility Converse — Layer C).**
    On the `d = 3` (`18`-qubit) toric code, the non-zero weight-`3` non-contractible logical `X` cycle
    wrapping around column `0` (`{(0,0,H), (1,0,H), (2,0,H)}`) produces **identically `false` (`0`)
    `Z`-plaquette syndrome across all `9` plaquettes**, proving distance-`3` undetectability of weight-`3` logical loops. -/
theorem r68_d3_weight3_noncontractible_logical_cycle_zero_syndrome :
    let e_log : Fin 3 → Fin 3 → Bool → Bool :=
      fun _r col isV => decide (col = 0 ∧ isV = false)
    e_log 0 0 false = true ∧
    (∀ r col : Fin 3, r68_toricPlaqSyndrome 3 e_log r col = false) := by
  decide


/-! ## §2. Rung 69 — First-Order Relational `Datalog` Equi-Join & Stratified Anti-Join -/

private lemma r69_list_sum_ge_single_nonneg {α : Type} (l : List α) (f : α → ℝ) (a : α)
    (hmem : a ∈ l) (hnn : ∀ x ∈ l, 0 ≤ f x) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hmem with rfl | htl
    · have htl_nn : 0 ≤ (tl.map f).sum := by
        refine List.sum_nonneg fun v hv => ?_
        rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
        exact hnn x (List.mem_cons_of_mem a hx)
      linarith
    · have hhd_nn : 0 ≤ f hd := hnn hd List.mem_cons_self
      have hrec := ih htl (fun x hx => hnn x (List.mem_cons_of_mem hd hx))
      linarith

/-- **R69_01 (Positive-Cone Order-2 Relational Equi-Join Exact Boolean Matrix-Product Semantics — Layer A).**
    On `OneLawHypergraph N`, let `out_xz` (`u = 0`) receive the `V` pure-excitatory Order-2 join
    triangles `(List.finRange V).map (fun y => ⟨.pos, m_j, [cellA y, cellB y]⟩)` encoding
    `(A ⋈ B)(x, z) ↔ ∃ y : Fin V, relA y = true ∧ relB y = true` (`0 < z_hi`).
    1. If `¬ ∃ y, relA y = true ∧ relB y = true`, `ol1Step g gL tau G u z out_xz = 0` (`0.0` hallucination);
    2. If `∃ y, relA y = true ∧ relB y = true` and `tau < (g * m_j * z_hi^2) / (gL + g * m_j * z_hi^2)`,
       `0 < ol1Step g gL tau G u z out_xz` (regardless of witness multiplicity `1..V`). -/
theorem r69_positive_cone_order2_equijoin_exact_boolean_matrix_product
    {N V : ℕ} (G : OneLawHypergraph N) (cellA cellB : Fin V → Fin N) (out_xz : Fin N) (m_j : ℕ)
    (relA relB : Fin V → Bool) (g gL tau z_hi : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 ≤ z_hi)
    (hA : ∀ y : Fin V, z (cellA y) = if relA y then z_hi else 0)
    (hB : ∀ y : Fin V, z (cellB y) = if relB y then z_hi else 0)
    (hinc : G.incoming out_xz =
      (List.finRange V).map (fun y => (⟨TermSign.pos, m_j, [cellA y, cellB y]⟩ : OneLawTerm N)))
    (hu0 : u out_xz = 0)
    (hfire : tau < (g * (m_j : ℝ) * (z_hi * z_hi)) / (gL + g * (m_j : ℝ) * (z_hi * z_hi))) :
    ((¬ ∃ y : Fin V, relA y = true ∧ relB y = true) → ol1Step g gL tau G u z out_xz = 0) ∧
    ((∃ y : Fin V, relA y = true ∧ relB y = true) → 0 < ol1Step g gL tau G u z out_xz) := by
  refine ⟨?_, ?_⟩
  · intro hno
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z out_xz hu0 ?_
    intro e he _
    rw [hinc, List.mem_map] at he
    rcases he with ⟨y, _, rfl⟩
    by_cases hAy : relA y = true
    · have hBy : relB y = false := by
        cases hrb : relB y
        · rfl
        · exfalso; exact hno ⟨y, hAy, hrb⟩
      exact ⟨cellB y, by simp, by simp [hB y, hBy]⟩
    · exact ⟨cellA y, by simp, by simp [hA y, hAy]⟩
  · rintro ⟨y_wit, hAw, hBw⟩
    have hS_eq_D : G.denomSum z out_xz = G.signedSum z out_xz := by
      unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
      rw [hinc, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, TermSign.toReal, one_mul, OneLawTerm.evalProd,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hp_nn : 0 ≤ z (cellA y) * z (cellB y) := by
        rw [hA y, hB y]
        split_ifs <;> positivity
      rw [abs_of_nonneg hp_nn]
    have hS_ge : (m_j : ℝ) * (z_hi * z_hi) ≤ G.signedSum z out_xz := by
      unfold OneLawHypergraph.signedSum
      rw [hinc, List.map_map]
      have hge := r69_list_sum_ge_single_nonneg (List.finRange V)
        ((fun e : OneLawTerm N => e.sign.toReal * (e.mult : ℝ) * e.evalProd z) ∘
          fun y : Fin V => (⟨TermSign.pos, m_j, [cellA y, cellB y]⟩ : OneLawTerm N))
        y_wit (List.mem_finRange y_wit)
        (fun y _ => by
          simp only [Function.comp_apply, TermSign.toReal, one_mul, OneLawTerm.evalProd,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hA y, hB y]
          split_ifs <;> positivity)
      simpa [Function.comp_apply, TermSign.toReal, OneLawTerm.evalProd, hA y_wit, hB y_wit,
        hAw, hBw] using hge
    have hgS_ge : g * ((m_j : ℝ) * (z_hi * z_hi)) ≤ g * G.signedSum z out_xz :=
      mul_le_mul_of_nonneg_left hS_ge hg
    have hd1 : 0 < gL + g * (m_j : ℝ) * (z_hi * z_hi) := by positivity
    have hd2 : 0 < gL + g * G.signedSum z out_xz := by linarith
    have hy_ge : (g * (m_j : ℝ) * (z_hi * z_hi)) / (gL + g * (m_j : ℝ) * (z_hi * z_hi)) ≤
        (g * G.signedSum z out_xz) / (gL + g * G.signedSum z out_xz) := by
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
    have hy_gt : tau < ol1Target g gL G u z out_xz := by
      unfold ol1Target
      rw [hu0, abs_zero, add_zero, zero_add, hS_eq_D]
      exact lt_of_lt_of_le hfire hy_ge
    unfold ol1Step shrinkTau
    rw [if_pos hy_gt]
    linarith

/-- **R69_02 (Zero Hallucinated Non-Reachable Tuples Across All-Time Async Transitive Closure — Layer A).**
    For ANY transitively closed binary relation `ClosedRel : Fin V → Fin V → Prop` (`htrans`), if every
    unreachable base/derived tuple `¬ ClosedRel x z` starts at `0`, receives `u = 0`, and every non-shunt
    incoming edge of `cellR x z` is a base rule `cellE x z`, self-hold `cellR x z`, or relational equi-join
    triangle `(cellE x y ∨ cellR x y) ∧ cellR y z` for some `y : Fin V`, then by contrapositive of
    transitivity (`¬ ClosedRel x z → ¬ ClosedRel x y ∨ ¬ ClosedRel y z`) and
    `r30_async_arbitrary_skew_apical_basal_reality_firewall`, **`ol1AsyncIter = 0` holds across ALL `t ∈ ℕ`
    and ALL asynchronous schedules `(S, r)`**. -/
theorem r69_datalog_zero_hallucinated_unreachable_tuples_all_time_async
    {N V : ℕ} (G : OneLawHypergraph N) (ClosedRel : Fin V → Fin V → Prop)
    (htrans : ∀ x y z : Fin V, ClosedRel x y → ClosedRel y z → ClosedRel x z)
    (cellE cellR : Fin V → Fin V → Fin N)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (huE : ∀ (t : ℕ) (x z : Fin V), ¬ ClosedRel x z → u t (cellE x z) = 0)
    (huR : ∀ (t : ℕ) (x z : Fin V), ¬ ClosedRel x z → u t (cellR x z) = 0)
    (hincE : ∀ (x z : Fin V), ¬ ClosedRel x z →
      ∀ e ∈ G.incoming (cellE x z), e.sign ≠ TermSign.zero → cellE x z ∈ e.factors)
    (hincR : ∀ (x z : Fin V), ¬ ClosedRel x z →
      ∀ e ∈ G.incoming (cellR x z), e.sign ≠ TermSign.zero →
        cellE x z ∈ e.factors ∨ cellR x z ∈ e.factors ∨
        ∃ y : Fin V, (cellE x y ∈ e.factors ∨ cellR x y ∈ e.factors) ∧ cellR y z ∈ e.factors)
    (hz0E : ∀ (x z : Fin V), ¬ ClosedRel x z → z0 (cellE x z) = 0)
    (hz0R : ∀ (x z : Fin V), ¬ ClosedRel x z → z0 (cellR x z) = 0) :
    ∀ (t : ℕ) (x z : Fin V), ¬ ClosedRel x z →
      ol1AsyncIter g gL tau G S r u z0 t (cellE x z) = 0 ∧
      ol1AsyncIter g gL tau G S r u z0 t (cellR x z) = 0 := by
  let UnreachSet : Fin N → Prop :=
    fun v => ∃ a b : Fin V, ¬ ClosedRel a b ∧ (v = cellE a b ∨ v = cellR a b)
  have hu_unr : ∀ (t : ℕ) (v : Fin N), UnreachSet v → u t v = 0 := by
    rintro t v ⟨a, b, hnot, rfl | rfl⟩
    · exact huE t a b hnot
    · exact huR t a b hnot
  have hz0_unr : ∀ v : Fin N, UnreachSet v → z0 v = 0 := by
    rintro v ⟨a, b, hnot, rfl | rfl⟩
    · exact hz0E a b hnot
    · exact hz0R a b hnot
  have hclosed_unr : ∀ v : Fin N, UnreachSet v →
      ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero → ∃ q ∈ e.factors, UnreachSet q := by
    rintro v ⟨a, b, hnot, rfl | rfl⟩ e he hs
    · exact ⟨cellE a b, hincE a b hnot e he hs, a, b, hnot, Or.inl rfl⟩
    · rcases hincR a b hnot e he hs with hE | hR | ⟨y, hxy, hyz⟩
      · exact ⟨cellE a b, hE, a, b, hnot, Or.inl rfl⟩
      · exact ⟨cellR a b, hR, a, b, hnot, Or.inr rfl⟩
      · by_cases hay : ClosedRel a y
        · have hnyb : ¬ ClosedRel y b := fun hyb => hnot (htrans a y b hay hyb)
          exact ⟨cellR y b, hyz, y, b, hnyb, Or.inr rfl⟩
        · rcases hxy with hEy | hRy
          · exact ⟨cellE a y, hEy, a, y, hay, Or.inl rfl⟩
          · exact ⟨cellR a y, hRy, a, y, hay, Or.inr rfl⟩
  have hall := r30_async_arbitrary_skew_apical_basal_reality_firewall
    G UnreachSet g gL tau htau hclosed_unr S r u z0 hu_unr hz0_unr
  intro t x z hnot
  exact ⟨hall t (cellE x z) ⟨x, z, hnot, Or.inl rfl⟩,
    hall t (cellR x z) ⟨x, z, hnot, Or.inr rfl⟩⟩

/-- Single immediate-consequence step `T_P(R)(x, z) = E(x, z) || ∃ y, E(x, y) && R(y, z)`. -/
def r69_datalogStep {V : ℕ} (E R : Fin V → Fin V → Bool) : Fin V → Fin V → Bool :=
  fun x z => E x z || (List.finRange V).any (fun y => E x y && R y z)

/-- `t`-step bottom-up Datalog evaluation from empty relation `false`. -/
def r69_datalogIter {V : ℕ} (E : Fin V → Fin V → Bool) : ℕ → Fin V → Fin V → Bool
  | 0 => fun _ _ => false
  | t + 1 => r69_datalogStep E (r69_datalogIter E t)

/-- **R69_03 (Monotone Relational `T_P` Upward Chain, Least Herbrand Soundness & Path Completeness — Layer C).**
    Bottom-up relational Datalog `r69_datalogIter E`:
    1. Forms a monotonically non-decreasing tuple chain across all `t ∈ ℕ`;
    2. Is sound (minimal) inside EVERY transitively closed Herbrand model `M` containing `E`;
    3. Derives every `(k + 1)`-hop directed path `path 0 → ... → path (k + 1)` by step `k + 1`. -/
theorem r69_datalog_monotone_chain_soundness_and_path_completeness {V : ℕ}
    (E : Fin V → Fin V → Bool) :
    (∀ (t : ℕ) (x z : Fin V),
      r69_datalogIter E t x z = true → r69_datalogIter E (t + 1) x z = true) ∧
    (∀ (M : Fin V → Fin V → Bool),
      (∀ x z, E x z = true → M x z = true) →
      (∀ x y z, E x y = true → M y z = true → M x z = true) →
      ∀ (t : ℕ) (x z : Fin V), r69_datalogIter E t x z = true → M x z = true) ∧
    (∀ (k : ℕ) (path : Fin (k + 2) → Fin V),
      (∀ s : Fin (k + 1), E (path s.castSucc) (path s.succ) = true) →
      r69_datalogIter E (k + 1) (path 0) (path (Fin.last (k + 1))) = true) := by
  have hstep_mono : ∀ (R1 R2 : Fin V → Fin V → Bool),
      (∀ x z, R1 x z = true → R2 x z = true) →
      ∀ x z, r69_datalogStep E R1 x z = true → r69_datalogStep E R2 x z = true := by
    intro R1 R2 h12 x z hst
    unfold r69_datalogStep at hst ⊢
    rw [Bool.or_eq_true] at hst ⊢
    rcases hst with hE | hany
    · exact Or.inl hE
    · right
      rw [List.any_eq_true] at hany ⊢
      rcases hany with ⟨y, hy, hand⟩
      rw [Bool.and_eq_true] at hand
      refine ⟨y, hy, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨hand.1, h12 y z hand.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t
    induction t with
    | zero => intro x z h; simp [r69_datalogIter] at h
    | succ t ih => exact hstep_mono _ _ ih
  · intro M hbase htrans t
    induction t with
    | zero => intro x z h; simp [r69_datalogIter] at h
    | succ t ih =>
      intro x z hst
      simp only [r69_datalogIter, r69_datalogStep, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true] at hst
      rcases hst with hE | ⟨y, _, hEy, hRyz⟩
      · exact hbase x z hE
      · exact htrans x y z hEy (ih y z hRyz)
  · intro k
    induction k with
    | zero =>
      intro path hpath
      have h01 := hpath 0
      simp only [r69_datalogIter, r69_datalogStep, Bool.or_eq_true]
      left
      simpa using h01
    | succ k ih =>
      intro path hpath
      let tailPath : Fin (k + 2) → Fin V := fun i => path i.succ
      have htail : ∀ s : Fin (k + 1), E (tailPath s.castSucc) (tailPath s.succ) = true := by
        intro s
        dsimp only [tailPath]
        have hs := hpath s.succ
        have hcs : s.succ.castSucc = s.castSucc.succ := by ext; rfl
        rw [← hcs]
        exact hs
      have hrec := ih tailPath htail
      have h01 : E (path 0) (path 1) = true := by
        simpa using hpath 0
      change r69_datalogStep E (r69_datalogIter E (k + 1)) (path 0) (path (Fin.last (k + 1 + 1))) = true
      unfold r69_datalogStep
      rw [Bool.or_eq_true]
      right
      rw [List.any_eq_true]
      refine ⟨path 1, List.mem_finRange (path 1), ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨h01, by simpa [tailPath, Fin.last] using hrec⟩

/-- **R69_04 (Stratified Anti-Join Pure-Shunt Exact Relational Difference `P(x, z) ∧ ¬ R(x, z)` — Layer A).**
    On `OneLawHypergraph N`, let Stratum-2 cell `cellQ` (`u = 0`) receive `[⟨.pos, m_p, [gate_s2, cellP]⟩,
    ⟨.zero, m_anti, [gate_s2, cellR]⟩]`.
    1. While Stratum 2 is closed (`z gate_s2 = 0`), `ol1Step ... cellQ = 0`;
    2. Once `z gate_s2 = z_g > 0` opens, across all 4 Boolean states `(bP, bR)` (`z_hi > 0`),
       `0 < ol1Step ... cellQ ↔ (bP = true ∧ bR = false)`. -/
theorem r69_stratified_antijoin_pure_shunt_exact_relational_difference
    {N : ℕ} (G : OneLawHypergraph N) (gate_s2 cellP cellR cellQ : Fin N) (m_p m_anti : ℕ)
    (bP bR : Bool) (g gL tau z_g z_hi : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzg : 0 ≤ z_g) (hzhi : 0 ≤ z_hi)
    (hinc : G.incoming cellQ =
      [⟨TermSign.pos, m_p, [gate_s2, cellP]⟩, ⟨TermSign.zero, m_anti, [gate_s2, cellR]⟩])
    (hu0 : u cellQ = 0)
    (hP : z cellP = if bP then z_hi else 0)
    (hR : z cellR = if bR then z_hi else 0) :
    (z gate_s2 = 0 → ol1Step g gL tau G u z cellQ = 0) ∧
    (z gate_s2 = z_g →
      tau < (g * (m_p : ℝ) * (z_g * z_hi)) / (gL + g * (m_p : ℝ) * (z_g * z_hi)) →
      (g * (m_p : ℝ) * (z_g * z_hi)) /
          (gL + g * ((m_p : ℝ) * (z_g * z_hi) + (m_anti : ℝ) * (z_g * z_hi))) ≤ tau →
      (0 < ol1Step g gL tau G u z cellQ ↔ (bP = true ∧ bR = false))) := by
  refine ⟨?_, ?_⟩
  · intro hg0
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z cellQ hu0 ?_
    intro e he hs
    rw [hinc] at he
    rcases List.mem_cons.1 he with rfl | hrest
    · exact ⟨gate_s2, by simp, hg0⟩
    · rw [List.mem_singleton] at hrest; subst hrest; exact absurd rfl hs
  · intro hge h_pass h_veto
    have hp_nn : 0 ≤ z_g * z_hi := mul_nonneg hzg hzhi
    cases bP <;> cases bR
    · have h0 : ol1Step g gL tau G u z cellQ = 0 := by
        refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z cellQ hu0 ?_
        intro e he hs; rw [hinc] at he
        rcases List.mem_cons.1 he with rfl | hrest
        · exact ⟨cellP, by simp, by simp [hP]⟩
        · rw [List.mem_singleton] at hrest; subst hrest; exact absurd rfl hs
      simp [h0]
    · have h0 : ol1Step g gL tau G u z cellQ = 0 := by
        refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z cellQ hu0 ?_
        intro e he hs; rw [hinc] at he
        rcases List.mem_cons.1 he with rfl | hrest
        · exact ⟨cellP, by simp, by simp [hP]⟩
        · rw [List.mem_singleton] at hrest; subst hrest; exact absurd rfl hs
      simp [h0]
    · have hPos : 0 < ol1Step g gL tau G u z cellQ := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc, hu0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hge, hP, hR, ↓reduceIte, Bool.false_eq_true, mul_zero, abs_zero, zero_add,
          abs_of_nonneg hp_nn]
        have heq : (g * ((m_p : ℝ) * (z_g * z_hi))) / (gL + g * ((m_p : ℝ) * (z_g * z_hi))) =
            (g * (m_p : ℝ) * (z_g * z_hi)) / (gL + g * (m_p : ℝ) * (z_g * z_hi)) := by ring
        rw [heq]
        unfold shrinkTau
        rw [if_pos h_pass]
        linarith
      simp [hPos]
    · have hVeto0 : ol1Step g gL tau G u z cellQ = 0 := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc, hu0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, zero_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
          mul_one, hge, hP, hR, ↓reduceIte, abs_zero, zero_add, abs_of_nonneg hp_nn]
        have heq : (g * ((m_p : ℝ) * (z_g * z_hi))) /
            (gL + g * ((m_p : ℝ) * (z_g * z_hi) + (m_anti : ℝ) * (z_g * z_hi))) =
            (g * (m_p : ℝ) * (z_g * z_hi)) /
            (gL + g * ((m_p : ℝ) * (z_g * z_hi) + (m_anti : ℝ) * (z_g * z_hi))) := by ring
        rw [heq]
        have hden : 0 < gL + g * ((m_p : ℝ) * (z_g * z_hi) + (m_anti : ℝ) * (z_g * z_hi)) := by
          positivity
        have hy_nn : 0 ≤ (g * (m_p : ℝ) * (z_g * z_hi)) /
            (gL + g * ((m_p : ℝ) * (z_g * z_hi) + (m_anti : ℝ) * (z_g * z_hi))) :=
          div_nonneg (by positivity) hden.le
        unfold shrinkTau
        rw [if_neg (not_lt.2 h_veto), if_neg (by linarith)]
      simp [hVeto0]

/-- **R69_05 (Premature Unstratified Anti-Join Race Hazard & Self-Negation Paradox Converse — Layer C).**
    1. On a 2-hop chain `0 → 1 → 2` (`E = {(0,1), (1,2)}`, `P = {(0,2)}`), evaluating `P(0,2) && !R_t(0,2)`
       prematurely at `t = 1` falsely outputs `true`, whereas at stratified fixpoint `t = 2` it outputs `false`;
    2. Unstratified self-negation `R(0,0) :- not R(0,0)` (`b ↦ !b`) admits zero Boolean fixed points. -/
theorem r69_premature_unstratified_antijoin_hazard_and_self_negation_converse :
    let E3 : Fin 3 → Fin 3 → Bool := fun x z => decide ((x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 2))
    (true && !(r69_datalogIter E3 1 0 2)) = true ∧
    (true && !(r69_datalogIter E3 2 0 2)) = false ∧
    (∀ b : Bool, (!b) ≠ b) := by
  decide

/-- **R69_06 (Pure-Excitatory Multi-Witness Join Non-Dilution Lower Bound — Layer A).**
    On any pure-excitatory Datalog relation node `v` (`∀ e ∈ G.incoming v, e.sign = TermSign.pos`,
    `0 ≤ u v`, `∀ j, 0 ≤ z j`), if `e_wit = ⟨.pos, m_j, [a, b]⟩ ∈ G.incoming v` has `z_lo ≤ z a` and
    `z_lo ≤ z b` (`0 ≤ z_lo`), then arbitrarily many additional parallel join triangles NEVER dilute
    `ol1Target`: `(g * m_j * z_lo^2) / (gL + g * m_j * z_lo^2) ≤ ol1Target g gL G u z v`. -/
theorem r69_pure_excitatory_multi_witness_join_nondilution_lower_bound
    {N : ℕ} (G : OneLawHypergraph N) (v a b : Fin N) (m_j : ℕ)
    (g gL z_lo : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (hzlo : 0 ≤ z_lo)
    (hu_nn : 0 ≤ u v) (hz_nn : ∀ i : Fin N, 0 ≤ z i)
    (hpos : ∀ e ∈ G.incoming v, e.sign = TermSign.pos)
    (hmem : (⟨TermSign.pos, m_j, [a, b]⟩ : OneLawTerm N) ∈ G.incoming v)
    (ha : z_lo ≤ z a) (hb : z_lo ≤ z b) :
    (g * (m_j : ℝ) * (z_lo * z_lo)) / (gL + g * (m_j : ℝ) * (z_lo * z_lo)) ≤
      ol1Target g gL G u z v := by
  have heval_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z := by
    intro e; unfold OneLawTerm.evalProd
    refine List.prod_nonneg fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
    exact hz_nn j
  have hD_eq_S : G.denomSum z v = G.signedSum z v := by
    unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [hpos e he, TermSign.toReal, one_mul, abs_of_nonneg (heval_nn e)]
  have hS_ge : (m_j : ℝ) * (z_lo * z_lo) ≤ G.signedSum z v := by
    unfold OneLawHypergraph.signedSum
    have hge := r69_list_sum_ge_single_nonneg (G.incoming v)
      (fun e : OneLawTerm N => e.sign.toReal * (e.mult : ℝ) * e.evalProd z)
      ⟨TermSign.pos, m_j, [a, b]⟩ hmem
      (fun e he => by
        rw [hpos e he, TermSign.toReal, one_mul]
        exact mul_nonneg (Nat.cast_nonneg e.mult) (heval_nn e))
    have hprod_le : z_lo * z_lo ≤ z a * z b := mul_le_mul ha hb hzlo (hz_nn a)
    have hterm_le : (m_j : ℝ) * (z_lo * z_lo) ≤
        TermSign.pos.toReal * (m_j : ℝ) *
          (⟨TermSign.pos, m_j, [a, b]⟩ : OneLawTerm N).evalProd z := by
      simp only [TermSign.toReal, one_mul, OneLawTerm.evalProd, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg m_j)
    exact hterm_le.trans hge
  have hX_le : g * (m_j : ℝ) * (z_lo * z_lo) ≤ u v + g * G.signedSum z v := by
    have := mul_le_mul_of_nonneg_left hS_ge hg
    linarith
  unfold ol1Target
  rw [abs_of_nonneg hu_nn, hD_eq_S]
  have hd1 : 0 < gL + g * (m_j : ℝ) * (z_lo * z_lo) := by positivity
  have hd2 : 0 < gL + u v + g * G.signedSum z v := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith


/-! ## §3. Rung 70 — Multi-Horizon Reachable Tubes, Deadbeat Cascades & Viability Cones -/

private lemma r70_evalProd_mono_nonneg {N : ℕ} (e : OneLawTerm N) (z1 z2 : Fin N → ℝ)
    (hz1 : ∀ i : Fin N, 0 ≤ z1 i) (h12 : ∀ i : Fin N, z1 i ≤ z2 i) :
    0 ≤ e.evalProd z1 ∧ e.evalProd z1 ≤ e.evalProd z2 := by
  unfold OneLawTerm.evalProd
  induction e.factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    have hj1 := hz1 j
    have hj12 := h12 j
    have hj2 : 0 ≤ z2 j := le_trans hj1 hj12
    exact ⟨mul_nonneg hj1 ih.1, mul_le_mul hj12 ih.2 ih.1 hj2⟩

private lemma r70_list_map_sum_le {α : Type} (l : List α) (f1 f2 : α → ℝ)
    (hle : ∀ a ∈ l, f1 a ≤ f2 a) :
    (l.map f1).sum ≤ (l.map f2).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle hd List.mem_cons_self
    have h2 := ih (fun a ha => hle a (List.mem_cons_of_mem hd ha))
    linarith

private lemma r70_shrinkTau_mono_nonneg {tau y1 y2 : ℝ} (htau : 0 ≤ tau)
    (hy1 : 0 ≤ y1) (h12 : y1 ≤ y2) :
    shrinkTau tau y1 ≤ shrinkTau tau y2 := by
  unfold shrinkTau
  split_ifs <;> linarith

/-- Pure-excitatory skeleton of `G` obtained by stripping all `s ≠ +1` edges. -/
def r70_excitatorySkeleton {N : ℕ} (G : OneLawHypergraph N) : OneLawHypergraph N :=
  ⟨fun i => (G.incoming i).filter (fun e => e.sign == TermSign.pos)⟩

private lemma r70_pure_exc_step_mono {N : ℕ} (G : OneLawHypergraph N)
    (g gL tau : ℝ) (u1 u2 z1 z2 : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hpos : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hu1 : ∀ i : Fin N, 0 ≤ u1 i) (hu12 : ∀ i : Fin N, u1 i ≤ u2 i)
    (hz1 : ∀ i : Fin N, 0 ≤ z1 i) (hz12 : ∀ i : Fin N, z1 i ≤ z2 i) :
    ∀ i : Fin N, ol1Step g gL tau G u1 z1 i ≤ ol1Step g gL tau G u2 z2 i := by
  intro i
  have hz2 : ∀ j : Fin N, 0 ≤ z2 j := fun j => le_trans (hz1 j) (hz12 j)
  have hu2 : ∀ j : Fin N, 0 ≤ u2 j := fun j => le_trans (hu1 j) (hu12 j)
  have hD1 : G.denomSum z1 i = G.signedSum z1 i := by
    unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [hpos i e he, TermSign.toReal, one_mul,
      abs_of_nonneg (r70_evalProd_mono_nonneg e z1 z2 hz1 hz12).1]
  have hD2 : G.denomSum z2 i = G.signedSum z2 i := by
    unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [hpos i e he, TermSign.toReal, one_mul,
      abs_of_nonneg (r70_evalProd_mono_nonneg e z2 z2 hz2 (fun j => le_refl (z2 j))).1]
  have hS_nn1 : 0 ≤ G.signedSum z1 i := by
    rw [← hD1]; exact denomSum_nonneg G z1 i
  have hS_le : G.signedSum z1 i ≤ G.signedSum z2 i := by
    unfold OneLawHypergraph.signedSum
    refine r70_list_map_sum_le (G.incoming i) _ _ fun e he => ?_
    rw [hpos i e he, TermSign.toReal, one_mul]
    exact mul_le_mul_of_nonneg_left (r70_evalProd_mono_nonneg e z1 z2 hz1 hz12).2 (Nat.cast_nonneg _)
  have hX_le : u1 i + g * G.signedSum z1 i ≤ u2 i + g * G.signedSum z2 i := by
    have := mul_le_mul_of_nonneg_left hS_le hg
    linarith [hu12 i]
  have hd1 : 0 < gL + u1 i + g * G.signedSum z1 i := by nlinarith [hu1 i]
  have hd2 : 0 < gL + u2 i + g * G.signedSum z2 i := by nlinarith [hu2 i]
  have htarg_le : ol1Target g gL G u1 z1 i ≤ ol1Target g gL G u2 z2 i := by
    unfold ol1Target
    rw [abs_of_nonneg (hu1 i), abs_of_nonneg (hu2 i), hD1, hD2]
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  have htarg_nn1 : 0 ≤ ol1Target g gL G u1 z1 i := by
    unfold ol1Target
    rw [abs_of_nonneg (hu1 i), hD1]
    exact div_nonneg (by nlinarith [hu1 i]) hd1.le
  exact r70_shrinkTau_mono_nonneg htau htarg_nn1 htarg_le

/-- **R70_01 (Exact `T`-Horizon Two-Trajectory Reachable-Tube Enclosure on Pure-Excitatory Hypergraphs — Layer A).**
    On any pure-excitatory `OneLawHypergraph N` (`e.sign = TermSign.pos`), for ANY initial state box
    `0 ≤ z_lo ≤ z0 ≤ z_hi` and ANY control box `0 ≤ u_lo t ≤ u t ≤ u_hi t`, the `T`-horizon state
    `ol1Iter g gL tau G u z0 T` is tightly bracketed across **ALL `T ∈ ℕ` and ALL `i : Fin N`** by
    just two corner rollouts (`ol1Iter ... u_lo z_lo T ≤ ol1Iter ... u z0 T ≤ ol1Iter ... u_hi z_hi T`). -/
theorem r70_pure_excitatory_two_trajectory_reachable_tube_enclosure
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (u_lo u u_hi : ℕ → Fin N → ℝ) (z_lo z0 z_hi : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hpos : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hulo_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u_lo t i)
    (hu_box : ∀ (t : ℕ) (i : Fin N), u_lo t i ≤ u t i ∧ u t i ≤ u_hi t i)
    (hzlo_nn : ∀ i : Fin N, 0 ≤ z_lo i)
    (hz_box : ∀ i : Fin N, z_lo i ≤ z0 i ∧ z0 i ≤ z_hi i) :
    ∀ (T : ℕ) (i : Fin N),
      0 ≤ ol1Iter g gL tau G u_lo z_lo T i ∧
      ol1Iter g gL tau G u_lo z_lo T i ≤ ol1Iter g gL tau G u z0 T i ∧
      ol1Iter g gL tau G u z0 T i ≤ ol1Iter g gL tau G u_hi z_hi T i := by
  have hpos_not_neg : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg := by
    intro i e he; rw [hpos i e he]; decide
  intro T
  induction T with
  | zero =>
    intro i
    exact ⟨hzlo_nn i, (hz_box i).1, (hz_box i).2⟩
  | succ t ih =>
    intro i
    simp only [ol1Iter]
    have hlo_nn : ∀ j : Fin N, 0 ≤ ol1Iter g gL tau G u_lo z_lo t j := fun j => (ih j).1
    have hmid_nn : ∀ j : Fin N, 0 ≤ ol1Iter g gL tau G u z0 t j :=
      fun j => le_trans (ih j).1 (ih j).2.1
    have hu_mid_nn : ∀ j : Fin N, 0 ≤ u t j :=
      fun j => le_trans (hulo_nn t j) (hu_box t j).1
    have hstep_lo_nn := (r12_compiled_positive_cone_nonneg_invariance
      G g gL tau (u_lo t) (ol1Iter g gL tau G u_lo z_lo t) hg hgL htau (hulo_nn t) hlo_nn hpos_not_neg i).1
    have hle1 := r70_pure_exc_step_mono G g gL tau (u_lo t) (u t)
      (ol1Iter g gL tau G u_lo z_lo t) (ol1Iter g gL tau G u z0 t)
      hg hgL htau hpos (hulo_nn t) (fun j => (hu_box t j).1) hlo_nn (fun j => (ih j).2.1) i
    have hle2 := r70_pure_exc_step_mono G g gL tau (u t) (u_hi t)
      (ol1Iter g gL tau G u z0 t) (ol1Iter g gL tau G u_hi z_hi t)
      hg hgL htau hpos hu_mid_nn (fun j => (hu_box t j).2) hmid_nn (fun j => (ih j).2.2) i
    exact ⟨hstep_lo_nn, hle1, hle2⟩

/-- **R70_02 (Conservative Shunt-Stripped Excitatory-Skeleton Over-Approximation of `s ∈ {0, +1}` Tubes — Layer A).**
    For ANY positive-cone `OneLawHypergraph N` (`e.sign ≠ TermSign.neg`, including arbitrary divisive
    `s = 0` shunts!), rolling out its excitatory skeleton `r70_excitatorySkeleton G` from `(u_hi, z_hi)`
    soundly upper-bounds `ol1Iter g gL tau G u z0 T i` across **ALL horizons `T ∈ ℕ` and ALL `i : Fin N`**. -/
theorem r70_shunt_stripped_skeleton_conservative_reachable_tube_overapprox
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (u u_hi : ℕ → Fin N → ℝ) (z0 z_hi : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hu_le : ∀ (t : ℕ) (i : Fin N), u t i ≤ u_hi t i)
    (hz0_nn : ∀ i : Fin N, 0 ≤ z0 i)
    (hz_le : ∀ i : Fin N, z0 i ≤ z_hi i) :
    ∀ (T : ℕ) (i : Fin N),
      0 ≤ ol1Iter g gL tau G u z0 T i ∧
      ol1Iter g gL tau G u z0 T i ≤ ol1Iter g gL tau (r70_excitatorySkeleton G) u_hi z_hi T i := by
  have hskel_pos : ∀ i : Fin N, ∀ e ∈ (r70_excitatorySkeleton G).incoming i, e.sign = TermSign.pos := by
    intro i e he
    unfold r70_excitatorySkeleton at he
    rw [List.mem_filter, beq_iff_eq] at he
    exact he.2
  have hS_eq_skel : ∀ (z : Fin N → ℝ) (i : Fin N),
      G.signedSum z i = (r70_excitatorySkeleton G).signedSum z i := by
    intro z i
    unfold OneLawHypergraph.signedSum r70_excitatorySkeleton
    dsimp only
    suffices h_list : ∀ l : List (OneLawTerm N), (∀ e ∈ l, e.sign ≠ TermSign.neg) →
        (l.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum =
          ((l.filter fun e => e.sign == TermSign.pos).map
            fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum from
      h_list (G.incoming i) (hposG i)
    intro l hl
    induction l with
    | nil => simp
    | cons e es ih_l =>
      have hno_neg : e.sign ≠ TermSign.neg := hl e List.mem_cons_self
      have ih_rest := ih_l (fun e' he' => hl e' (List.mem_cons_of_mem e he'))
      cases hs : e.sign
      · exact absurd hs hno_neg
      · simp [hs, ih_rest]; left; left; rfl
      · simp [hs, ih_rest]
  intro T
  induction T with
  | zero => intro i; exact ⟨hz0_nn i, hz_le i⟩
  | succ t ih =>
    intro i
    simp only [ol1Iter]
    set z_cur := ol1Iter g gL tau G u z0 t
    set z_top := ol1Iter g gL tau (r70_excitatorySkeleton G) u_hi z_hi t
    have hz_cur_nn : ∀ j : Fin N, 0 ≤ z_cur j := fun j => (ih j).1
    have hz_cur_le : ∀ j : Fin N, z_cur j ≤ z_top j := fun j => (ih j).2
    have hstep_nn := (r12_compiled_positive_cone_nonneg_invariance
      G g gL tau (u t) z_cur hg hgL htau (hu_nn t) hz_cur_nn hposG i).1
    refine ⟨hstep_nn, ?_⟩
    -- Step 1: G(u, z_cur) <= G_skel(u, z_cur) because stripping s=0 shunts shrinks denomSum while preserving signedSum
    have hS_cur_nn : 0 ≤ (r70_excitatorySkeleton G).signedSum z_cur i := by
      unfold OneLawHypergraph.signedSum
      refine List.sum_nonneg fun x hx => ?_
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      rw [hskel_pos i e he, TermSign.toReal, one_mul]
      exact mul_nonneg (Nat.cast_nonneg _)
        (r70_evalProd_mono_nonneg e z_cur z_cur hz_cur_nn (fun j => le_refl _)).1
    have hD_skel_eq : (r70_excitatorySkeleton G).denomSum z_cur i =
        (r70_excitatorySkeleton G).signedSum z_cur i := by
      unfold OneLawHypergraph.denomSum OneLawHypergraph.signedSum
      congr 1
      refine List.map_congr_left fun e he => ?_
      rw [hskel_pos i e he, TermSign.toReal, one_mul,
        abs_of_nonneg (r70_evalProd_mono_nonneg e z_cur z_cur hz_cur_nn (fun j => le_refl _)).1]
    have hD_ge_S : (r70_excitatorySkeleton G).signedSum z_cur i ≤ G.denomSum z_cur i := by
      rw [← hS_eq_skel z_cur i]
      exact (le_abs_self _).trans (signedSum_abs_le_denomSum G z_cur i)
    have hstep1 : ol1Step g gL tau G (u t) z_cur i ≤
        ol1Step g gL tau (r70_excitatorySkeleton G) (u t) z_cur i := by
      have hd_skel : 0 < gL + u t i + g * (r70_excitatorySkeleton G).signedSum z_cur i := by
        nlinarith [hu_nn t i]
      have hd_G : 0 < gL + u t i + g * G.denomSum z_cur i := by
        have := mul_le_mul_of_nonneg_left hD_ge_S hg
        linarith
      have ht_nn : 0 ≤ ol1Target g gL G (u t) z_cur i := by
        unfold ol1Target
        rw [abs_of_nonneg (hu_nn t i), hS_eq_skel z_cur i]
        exact div_nonneg (by nlinarith [hu_nn t i]) hd_G.le
      have ht_le : ol1Target g gL G (u t) z_cur i ≤
          ol1Target g gL (r70_excitatorySkeleton G) (u t) z_cur i := by
        unfold ol1Target
        rw [abs_of_nonneg (hu_nn t i), hS_eq_skel z_cur i, hD_skel_eq]
        rw [div_le_div_iff₀ hd_G hd_skel]
        have hden_cmp : gL + u t i + g * (r70_excitatorySkeleton G).signedSum z_cur i ≤
            gL + u t i + g * G.denomSum z_cur i := by
          have := mul_le_mul_of_nonneg_left hD_ge_S hg
          linarith
        have hnum_nn : 0 ≤ u t i + g * (r70_excitatorySkeleton G).signedSum z_cur i := by
          nlinarith [hu_nn t i]
        exact mul_le_mul_of_nonneg_left hden_cmp hnum_nn
      exact r70_shrinkTau_mono_nonneg htau ht_nn ht_le
    -- Step 2: G_skel(u, z_cur) <= G_skel(u_hi, z_top) by R70_01 pure-excitatory step monotonicity
    have hstep2 := r70_pure_exc_step_mono (r70_excitatorySkeleton G) g gL tau
      (u t) (u_hi t) z_cur z_top hg hgL htau hskel_pos
      (hu_nn t) (hu_le t) hz_cur_nn hz_cur_le i
    exact hstep1.trans hstep2

/-- **R70_03 (`L`-Hop Cascaded `k = 2` Chain Exact Minimum Deadbeat Causal Delay & Ignition — Layer A).**
    On an `L`-hop cascade `node : Fin (L + 1) → Fin N` (`G.incoming (node s.succ) = [⟨.pos, m_c, [node s.castSucc, node s.castSucc]⟩]`,
    `u t (node s.succ) = 0`) starting from dark rest `z0 ≡ 0`:
    1. *Causal Deadbeat Lower Bound:* Under **arbitrary** control inputs `u`, `ol1Iter ... t (node k) = 0`
       for ALL `t ≤ k.1` (no control input of any magnitude can reach stage `L` in `≤ L` ticks);
    2. *Exact `(k + 1)`-Step Deadbeat Ignition:* Whenever `z_hi ≤ ol1Iter ... (t + 1) (node 0)` for all `t`
       and `z_hi ≤ shrinkTau tau ((g * m_c * z_hi^2) / (gL + g * m_c * z_hi^2))` (`0 ≤ z_hi`), stage `k`
       reaches `≥ z_hi` at exact step `k.1 + 1`. -/
theorem r70_cascaded_chain_minimum_deadbeat_delay_and_horizon_ignition
    {N L : ℕ} (G : OneLawHypergraph N) (node : Fin (L + 1) → Fin N) (m_c : ℕ)
    (g gL tau z_hi : ℝ) (u : ℕ → Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 ≤ z_hi)
    (hinc : ∀ s : Fin L, G.incoming (node s.succ) =
      [⟨TermSign.pos, m_c, [node s.castSucc, node s.castSucc]⟩])
    (hu_succ : ∀ (t : ℕ) (s : Fin L), u t (node s.succ) = 0) :
    (∀ (t : ℕ) (k : Fin (L + 1)), t ≤ k.1 →
      ol1Iter g gL tau G u (fun _ => 0) t (node k) = 0) ∧
    ((∀ t : ℕ, z_hi ≤ ol1Iter g gL tau G u (fun _ => 0) (t + 1) (node 0)) →
     z_hi ≤ shrinkTau tau ((g * (m_c : ℝ) * (z_hi * z_hi)) / (gL + g * (m_c : ℝ) * (z_hi * z_hi))) →
     ∀ (k : Fin (L + 1)) (t : ℕ), z_hi ≤ ol1Iter g gL tau G u (fun _ => 0) (k.1 + 1 + t) (node k)) := by
  refine ⟨?_, ?_⟩
  · intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro k htk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨s, rfl⟩
      · simp at htk
      · simp only [ol1Iter]
        have hs_zero : ol1Iter g gL tau G u (fun _ => 0) t (node s.castSucc) = 0 :=
          ih s.castSucc (by simp [Fin.val_succ, Fin.val_castSucc] at htk ⊢; omega)
        refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) _ (node s.succ) (hu_succ t s) ?_
        intro e he _
        rw [hinc s, List.mem_singleton] at he; subst he
        exact ⟨node s.castSucc, by simp, hs_zero⟩
  · intro hstage0 hsustain k
    induction k using Fin.induction with
    | zero =>
      intro t
      simpa [Nat.zero_add, Nat.add_comm] using hstage0 t
    | succ s ih =>
      intro t
      have hidx : (s.succ.1 : ℕ) + 1 + t = (s.castSucc.1 + 1 + t) + 1 := by simp; omega
      rw [hidx]
      simp only [ol1Iter]
      set z_prev := ol1Iter g gL tau G u (fun _ => 0) (s.castSucc.1 + 1 + t)
      have hprev_ge : z_hi ≤ z_prev (node s.castSucc) := ih t
      have hprev_nn : 0 ≤ z_prev (node s.castSucc) := le_trans hzhi hprev_ge
      have hp_ge : z_hi * z_hi ≤ z_prev (node s.castSucc) * z_prev (node s.castSucc) :=
        mul_le_mul hprev_ge hprev_ge hzhi hprev_nn
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hinc s, hu_succ _ s]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
        abs_zero, zero_add, abs_of_nonneg (mul_nonneg hprev_nn hprev_nn)]
      have hd1 : 0 < gL + g * (m_c : ℝ) * (z_hi * z_hi) := by positivity
      have hd2 : 0 < gL + g * ((m_c : ℝ) * (z_prev (node s.castSucc) * z_prev (node s.castSucc))) := by
        positivity
      have hy_le : (g * (m_c : ℝ) * (z_hi * z_hi)) / (gL + g * (m_c : ℝ) * (z_hi * z_hi)) ≤
          (g * ((m_c : ℝ) * (z_prev (node s.castSucc) * z_prev (node s.castSucc)))) /
          (gL + g * ((m_c : ℝ) * (z_prev (node s.castSucc) * z_prev (node s.castSucc)))) := by
        rw [div_le_div_iff₀ hd1 hd2]
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hp_ge (Nat.cast_nonneg m_c)) hg
        nlinarith
      have hy1_nn : 0 ≤ (g * (m_c : ℝ) * (z_hi * z_hi)) / (gL + g * (m_c : ℝ) * (z_hi * z_hi)) :=
        div_nonneg (by positivity) hd1.le
      exact hsustain.trans (r70_shrinkTau_mono_nonneg htau hy1_nn hy_le)

/-- **R70_04 (Two-Step Inevitable-Collision Cone Outside the Viability Kernel Under `u ≥ 0` — Layer A).**
    On `OneLawHypergraph N`, suppose committed inertia nodes `v1` (`[⟨.pos, m1, [v0, v0]⟩]`) and
    `v2` (`[⟨.pos, m2, [v1, v1]⟩]`) propagate upstream momentum `v0` into terminal hazard `v2`.
    Even if `z0 v1 = 0` and `z0 v2 = 0 < z_crit` (appearing completely safe at `t = 0` and `t = 1` when `u 0 v2 = 0`),
    once `z0 v0 ≥ z_esc` satisfies the 2-step escape threshold, **NO non-negative control policy `u ≥ 0`**
    can prevent `z_crit ≤ ol1Iter g gL tau G u z0 2 v2` (`z0 ∉ Viab_2`). -/
theorem r70_two_step_inevitable_collision_cone_under_nonneg_control
    {N : ℕ} (G : OneLawHypergraph N) (v0 v1 v2 : Fin N) (m1 m2 : ℕ)
    (g gL tau z_esc z_mid z_crit : ℝ) (z0 : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hesc_nn : 0 ≤ z_esc) (hmid_nn : 0 ≤ z_mid)
    (hinc1 : G.incoming v1 = [⟨TermSign.pos, m1, [v0, v0]⟩])
    (hinc2 : G.incoming v2 = [⟨TermSign.pos, m2, [v1, v1]⟩])
    (hz0_esc : z_esc ≤ z0 v0)
    (hstep1_thr : z_mid ≤ shrinkTau tau ((g * (m1 : ℝ) * (z_esc * z_esc)) /
      (gL + g * (m1 : ℝ) * (z_esc * z_esc))))
    (hstep2_thr : z_crit ≤ shrinkTau tau ((g * (m2 : ℝ) * (z_mid * z_mid)) /
      (gL + g * (m2 : ℝ) * (z_mid * z_mid)))) :
    ∀ u : ℕ → Fin N → ℝ, (∀ (t : ℕ) (i : Fin N), 0 ≤ u t i) →
      z_crit ≤ ol1Iter g gL tau G u z0 2 v2 := by
  intro u hu_nn
  have h1 : z_mid ≤ ol1Iter g gL tau G u z0 1 v1 := by
    simp only [ol1Iter]
    have hv0_nn : 0 ≤ z0 v0 := le_trans hesc_nn hz0_esc
    have hp1 : z_esc * z_esc ≤ z0 v0 * z0 v0 := mul_le_mul hz0_esc hz0_esc hesc_nn hv0_nn
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc1, abs_of_nonneg (hu_nn 0 v1)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      abs_of_nonneg (mul_nonneg hv0_nn hv0_nn)]
    have hd_lo : 0 < gL + g * (m1 : ℝ) * (z_esc * z_esc) := by positivity
    have hd_hi : 0 < gL + u 0 v1 + g * ((m1 : ℝ) * (z0 v0 * z0 v0)) := by
      have := hu_nn 0 v1; positivity
    have hy_le : (g * (m1 : ℝ) * (z_esc * z_esc)) / (gL + g * (m1 : ℝ) * (z_esc * z_esc)) ≤
        (u 0 v1 + g * ((m1 : ℝ) * (z0 v0 * z0 v0))) /
        (gL + u 0 v1 + g * ((m1 : ℝ) * (z0 v0 * z0 v0))) := by
      rw [div_le_div_iff₀ hd_lo hd_hi]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg m1)) hg
      nlinarith [hu_nn 0 v1]
    exact hstep1_thr.trans (r70_shrinkTau_mono_nonneg htau (div_nonneg (by positivity) hd_lo.le) hy_le)
  simp only [ol1Iter] at h1 ⊢
  set z1 := ol1Step g gL tau G (u 0) z0
  have hz1_nn : 0 ≤ z1 v1 := le_trans hmid_nn h1
  have hp2 : z_mid * z_mid ≤ z1 v1 * z1 v1 := mul_le_mul h1 h1 hmid_nn hz1_nn
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  rw [hinc2, abs_of_nonneg (hu_nn 1 v2)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
    abs_of_nonneg (mul_nonneg hz1_nn hz1_nn)]
  have hd_lo : 0 < gL + g * (m2 : ℝ) * (z_mid * z_mid) := by positivity
  have hd_hi : 0 < gL + u 1 v2 + g * ((m2 : ℝ) * (z1 v1 * z1 v1)) := by
    have := hu_nn 1 v2; positivity
  have hy_le : (g * (m2 : ℝ) * (z_mid * z_mid)) / (gL + g * (m2 : ℝ) * (z_mid * z_mid)) ≤
      (u 1 v2 + g * ((m2 : ℝ) * (z1 v1 * z1 v1))) /
      (gL + u 1 v2 + g * ((m2 : ℝ) * (z1 v1 * z1 v1))) := by
    rw [div_le_div_iff₀ hd_lo hd_hi]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg m2)) hg
    nlinarith [hu_nn 1 v2]
  exact hstep2_thr.trans (r70_shrinkTau_mono_nonneg htau (div_nonneg (by positivity) hd_lo.le) hy_le)

/-- Backward `T`-horizon viability kernel recursion `Viab_T`. -/
def r70_viable {X U : Type} (F : U → X → X) (Safe : X → Prop) : ℕ → X → Prop
  | 0 => Safe
  | T + 1 => fun x => Safe x ∧ ∃ u : U, r70_viable F Safe T (F u x)

/-- **R70_05 (Monotone Viability-Kernel Backward Set Recursion Nesting, Order Closure & Invariant Inclusion — Layer C).**
    For any monotone controlled transition `F : U → X → X` (`x ≤ y → F u x ≤ F u y`) and downward-closed
    safe set `Safe` (`x ≤ y → Safe y → Safe x`):
    1. *Horizon Nesting:* `r70_viable F Safe (T + 1) x → r70_viable F Safe T x`;
    2. *Downward Order Closure:* `x ≤ y → r70_viable F Safe T y → r70_viable F Safe T x`;
    3. *Controlled Invariant Infinite-Horizon Viability:* Every controlled invariant subset `Inv ⊆ Safe`
       is contained in `r70_viable F Safe T` for ALL `T ∈ ℕ`. -/
theorem r70_monotone_viability_kernel_nesting_closure_and_invariance
    {X U : Type} [Preorder X] (F : U → X → X) (Safe : X → Prop)
    (hF_mono : ∀ (u : U) {x y : X}, x ≤ y → F u x ≤ F u y)
    (hSafe_down : ∀ {x y : X}, x ≤ y → Safe y → Safe x) :
    (∀ (T : ℕ) (x : X), r70_viable F Safe (T + 1) x → r70_viable F Safe T x) ∧
    (∀ (T : ℕ) {x y : X}, x ≤ y → r70_viable F Safe T y → r70_viable F Safe T x) ∧
    (∀ (Inv : X → Prop), (∀ x, Inv x → Safe x ∧ ∃ u : U, Inv (F u x)) →
      ∀ (T : ℕ) (x : X), Inv x → r70_viable F Safe T x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    induction T with
    | zero => intro x h; exact h.1
    | succ T ih =>
      intro x ⟨hs, u, hv⟩
      exact ⟨hs, u, ih (F u x) hv⟩
  · intro T
    induction T with
    | zero => intro x y hxy hy; exact hSafe_down hxy hy
    | succ T ih =>
      intro x y hxy ⟨hsy, u, hvy⟩
      exact ⟨hSafe_down hxy hsy, u, ih (hF_mono u hxy) hvy⟩
  · intro Inv hInv T
    induction T with
    | zero => intro x hx; exact (hInv x hx).1
    | succ T ih =>
      intro x hx
      obtain ⟨hs, u, hfu⟩ := hInv x hx
      exact ⟨hs, u, ih (F u x) hfu⟩

/-- **R70_06 (Bounded-Control Steady-State Reachability Ceiling & Unreachable Target Certificate — Layer C).**
    Under bounded non-negative control `0 ≤ u ≤ u_max` and excitatory feedback multiplicity `M_exc ≥ 0`
    on `z ∈ [0, 1)`, pre-shrinkage target `(u + g * M_exc * z) / (gL + u + g * M_exc * z)` is strictly
    bounded below `1` by `y_ceil = (u_max + g * M_exc) / (gL + u_max + g * M_exc)`, certifying
    unreachability of every target `z_goal > y_ceil`. -/
theorem r70_bounded_control_reachability_ceiling_certificate
    (g gL u u_max M_exc z z_goal : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (hu0 : 0 ≤ u) (humax : u ≤ u_max)
    (hM : 0 ≤ M_exc) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let y_ceil := (u_max + g * M_exc) / (gL + u_max + g * M_exc)
    (u + g * M_exc * z) / (gL + u + g * M_exc * z) ≤ y_ceil ∧
    y_ceil < 1 ∧
    (y_ceil < z_goal → (u + g * M_exc * z) / (gL + u + g * M_exc * z) < z_goal) := by
  dsimp only
  have humax_nn : 0 ≤ u_max := le_trans hu0 humax
  have hgm_le : g * M_exc * z ≤ g * M_exc := by
    have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hg hM)
    linarith
  have hd1 : 0 < gL + u + g * M_exc * z := by positivity
  have hd2 : 0 < gL + u_max + g * M_exc := by positivity
  have hle : (u + g * M_exc * z) / (gL + u + g * M_exc * z) ≤
      (u_max + g * M_exc) / (gL + u_max + g * M_exc) := by
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  have hlt1 : (u_max + g * M_exc) / (gL + u_max + g * M_exc) < 1 :=
    (div_lt_one hd2).2 (by linarith)
  exact ⟨hle, hlt1, fun hgoal => lt_of_le_of_lt hle hgoal⟩


/-! ## §4. Rung 71 — Self-Verifying Proof-Carrying Hypergraph (`0.0 W` Monitor & Interlock) -/

/-- **R71_01 (`0.0 W` Inline Order-3 Safety Monitor Safe-Trajectory Silence vs. Violation Ignition — Layer A).**
    On `OneLawHypergraph N`, an inline Order-3 violation monitor `v_mon` (`[⟨.pos, m_mon, [h1, h2, h3]⟩]`,
    `u v_mon = 0`) satisfies:
    1. Across ALL safe states (`z h1 = 0 ∨ z h2 = 0 ∨ z h3 = 0`), `G.signedSum z v_mon = 0`,
       `ol1Step g gL tau G u z v_mon = 0`, and two-rail Kirchhoff monitor power is **exact `0.0 W`**;
    2. Upon any simultaneous 3-factor violation `p = z h1 * (z h2 * z h3)` exceeding
       `gL * (theta + tau) / (g * m_mon * (1 - (theta + tau)))`, `theta < ol1Step g gL tau G u z v_mon`. -/
theorem r71_inline_order3_monitor_zero_watt_safe_silence_and_violation_trip
    {N : ℕ} (G : OneLawHypergraph N) (h1 h2 h3 v_mon : Fin N) (m_mon : ℕ)
    (g gL tau theta : ℝ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta) (hceil : theta + tau < 1)
    (hm : 1 ≤ m_mon)
    (hinc : G.incoming v_mon = [⟨TermSign.pos, m_mon, [h1, h2, h3]⟩])
    (hu0 : u v_mon = 0) :
    ((z h1 = 0 ∨ z h2 = 0 ∨ z h3 = 0) →
      G.signedSum z v_mon = 0 ∧
      ol1Step g gL tau G u z v_mon = 0 ∧
      (let G_pos := u v_mon + g * G.signedSum z v_mon
       let G_gnd := gL + g * (G.denomSum z v_mon - G.signedSum z v_mon)
       (G_pos * G_gnd) / (G_pos + G_gnd) = 0)) ∧
    (gL * (theta + tau) / (g * (m_mon : ℝ) * (1 - (theta + tau))) < z h1 * (z h2 * z h3) →
      theta < ol1Step g gL tau G u z v_mon) := by
  refine ⟨?_, ?_⟩
  · intro hsafe
    have hS0 : G.signedSum z v_mon = 0 := by
      unfold OneLawHypergraph.signedSum
      rw [hinc]
      rcases hsafe with hz | hz | hz <;>
        simp [OneLawTerm.evalProd, TermSign.toReal, hz]
    have hStep0 : ol1Step g gL tau G u z v_mon = 0 := by
      unfold ol1Step ol1Target
      rw [hu0, hS0, mul_zero, add_zero, zero_div]
      exact shrinkTau_zero htau
    refine ⟨hS0, hStep0, ?_⟩
    dsimp only
    rw [hu0, hS0, mul_zero, add_zero, zero_mul, zero_div]
  · intro hviol
    set p := z h1 * (z h2 * z h3)
    have hm_pos : (0 : ℝ) < (m_mon : ℝ) := Nat.cast_pos.2 (by omega)
    have h1mr : 0 < 1 - (theta + tau) := by linarith
    have hgm1 : 0 < g * (m_mon : ℝ) * (1 - (theta + tau)) := mul_pos (mul_pos hg hm_pos) h1mr
    have hp_pos : 0 < p := lt_trans (div_pos (mul_pos hgL (by linarith)) hgm1) hviol
    rw [div_lt_iff₀ hgm1] at hviol
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc, hu0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      abs_zero, zero_add]
    have hp_eq : z h1 * (z h2 * z h3) = p := rfl
    rw [hp_eq, abs_of_pos hp_pos]
    have hden : 0 < gL + g * ((m_mon : ℝ) * p) := by positivity
    have hy_gt : theta + tau < (g * ((m_mon : ℝ) * p)) / (gL + g * ((m_mon : ℝ) * p)) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **R71_02 (Proof-Carrying Kill-Shunt Exact Zero Actuator Drag Across All Safe States — Layer A).**
    Attaching dominant interlock shunt `e_kill = ⟨TermSign.zero, m_kill, [v_fault]⟩` to primary
    actuator `v_act` (`G_mon`) exerts **exact `0.0` drag** (`ol1Step G_mon = ol1Step G_raw` on every
    coordinate `i : Fin N`) across all pre-fault safe states where `z v_fault = 0`
    (crediting & calling `r4_hypergraph_gated_term_zero_collateral_on_inactive_gate`). -/
theorem r71_proof_carrying_interlock_zero_safe_trajectory_drag
    {N : ℕ} (G_raw : OneLawHypergraph N) (v_act v_fault : Fin N) (m_kill : ℕ)
    (g gL tau : ℝ) (u z : Fin N → ℝ) (hsafe : z v_fault = 0) :
    let e_kill : OneLawTerm N := ⟨TermSign.zero, m_kill, [v_fault]⟩
    let G_mon : OneLawHypergraph N :=
      ⟨fun i => if i = v_act then e_kill :: G_raw.incoming i else G_raw.incoming i⟩
    ∀ i : Fin N, ol1Step g gL tau G_mon u z i = ol1Step g gL tau G_raw u z i := by
  intro e_kill G_mon i
  exact r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
    G_raw g gL tau u z v_act v_fault e_kill (by simp [e_kill]) hsafe i

/-- **R71_03 (Indelible `k = 2` Fault Latch All-Time Async Retention After Violation Hiding — Layer A).**
    Once fault latch `v_fault` (`G.incoming v_fault = [⟨.pos, m_trig, [v_mon]⟩, ⟨.pos, m_latch, [v_fault, v_fault]⟩]`,
    `u t v_fault ≥ 0`) reaches `z0 v_fault ≥ z_lock` above its self-sustaining floor
    (`z_lock ≤ shrinkTau tau ((g * m_latch * z_lock^2) / (gL + g * m_latch * z_lock^2))`),
    **`z_lock ≤ ol1AsyncIter ... t v_fault` holds across ALL future `t ∈ ℕ`, ALL schedules `S`, and
    ALL rates `r ∈ [0, 1]`** — even when the untrusted controller immediately hides `v_mon = 0`! -/
theorem r71_indelible_fault_latch_all_time_async_retention_after_hiding
    {N : ℕ} (G : OneLawHypergraph N) (v_mon v_fault : Fin N) (m_trig m_latch : ℕ)
    (g gL tau z_lock : ℝ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzlock : 0 ≤ z_lock)
    (hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (hr : ∀ (t : ℕ) (i : Fin N), 0 ≤ r t i ∧ r t i ≤ 1)
    (hu_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ u t i)
    (hz0_nn : ∀ i : Fin N, 0 ≤ z0 i)
    (hinc : G.incoming v_fault =
      [⟨TermSign.pos, m_trig, [v_mon]⟩, ⟨TermSign.pos, m_latch, [v_fault, v_fault]⟩])
    (hlock0 : z_lock ≤ z0 v_fault)
    (hsustain : z_lock ≤ shrinkTau tau
      ((g * (m_latch : ℝ) * (z_lock * z_lock)) / (gL + g * (m_latch : ℝ) * (z_lock * z_lock)))) :
    ∀ t : ℕ, z_lock ≤ ol1AsyncIter g gL tau G S r u z0 t v_fault := by
  have hall_nn : ∀ (t : ℕ) (i : Fin N), 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i := by
    intro t
    induction t with
    | zero => exact hz0_nn
    | succ t ih_nn =>
      intro i
      simp only [ol1AsyncIter, ol1AsyncStep]
      by_cases hSi : S t i
      · simp only [hSi, ↓reduceIte]
        have hst := (r12_compiled_positive_cone_nonneg_invariance
          G g gL tau (u t) (ol1AsyncIter g gL tau G S r u z0 t)
          hg hgL htau (hu_nn t) ih_nn hposG i).1
        obtain ⟨hr0, hr1⟩ := hr t i
        have hprev := ih_nn i
        nlinarith
      · simp [hSi, ih_nn i]
  intro t
  induction t with
  | zero => exact hlock0
  | succ t ih =>
    simp only [ol1AsyncIter, ol1AsyncStep]
    by_cases hSf : S t v_fault
    · simp only [hSf, ↓reduceIte]
      set z_cur := ol1AsyncIter g gL tau G S r u z0 t
      have hmon_nn : 0 ≤ z_cur v_mon := hall_nn t v_mon
      have hflt_nn : 0 ≤ z_cur v_fault := hall_nn t v_fault
      have hp_ge : z_lock * z_lock ≤ z_cur v_fault * z_cur v_fault :=
        mul_le_mul ih ih hzlock hflt_nn
      have hstep_ge : z_lock ≤ ol1Step g gL tau G (u t) z_cur v_fault := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        rw [hinc, abs_of_nonneg (hu_nn t v_fault)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
          abs_of_nonneg hmon_nn, abs_of_nonneg (mul_nonneg hflt_nn hflt_nn)]
        have hd1 : 0 < gL + g * (m_latch : ℝ) * (z_lock * z_lock) := by positivity
        have hd2 : 0 < gL + u t v_fault +
            g * ((m_trig : ℝ) * z_cur v_mon + (m_latch : ℝ) * (z_cur v_fault * z_cur v_fault)) := by
          have := hu_nn t v_fault; positivity
        have hy_le : (g * (m_latch : ℝ) * (z_lock * z_lock)) /
              (gL + g * (m_latch : ℝ) * (z_lock * z_lock)) ≤
            (u t v_fault +
              g * ((m_trig : ℝ) * z_cur v_mon + (m_latch : ℝ) * (z_cur v_fault * z_cur v_fault))) /
            (gL + u t v_fault +
              g * ((m_trig : ℝ) * z_cur v_mon + (m_latch : ℝ) * (z_cur v_fault * z_cur v_fault))) := by
          rw [div_le_div_iff₀ hd1 hd2]
          have h1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp_ge (Nat.cast_nonneg m_latch)) hg
          have h2 : 0 ≤ g * ((m_trig : ℝ) * z_cur v_mon) := by positivity
          nlinarith [hu_nn t v_fault]
        have hy1_nn : 0 ≤ (g * (m_latch : ℝ) * (z_lock * z_lock)) /
            (gL + g * (m_latch : ℝ) * (z_lock * z_lock)) := div_nonneg (by positivity) hd1.le
        exact hsustain.trans (r70_shrinkTau_mono_nonneg htau hy1_nn hy_le)
      obtain ⟨hr0, hr1⟩ := hr t v_fault
      nlinarith
    · simp [hSf, ih]

/-- **R71_04 (`1`-Tick Fail-Closed Hardware Interlock Bounded-Input Non-Bypassability — Layer A).**
    Once `z_lock ≤ z v_fault` (`0 < z_lock`), choosing kill-shunt multiplicity `m_kill` satisfying
    `((u_max + g * S_max) / tau - gL) / (g * z_lock) ≤ m_kill` (`0 < tau`) clamps untrusted actuator
    `v_act` to **exact `0.0` in ONE step (`ol1Step ... v_act = 0`)** across **ALL adversarial commands
    `0 ≤ u v_act ≤ u_max` and ALL internal drives `0 ≤ G_raw.signedSum z v_act ≤ S_max`**. -/
theorem r71_one_tick_fail_closed_interlock_bounded_input_nonbypassability
    {N : ℕ} (G_raw : OneLawHypergraph N) (v_act v_fault : Fin N) (m_kill : ℕ)
    (g gL tau u_max S_max z_lock : ℝ) (u z : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) (hzlock : 0 < z_lock)
    (hu0 : 0 ≤ u v_act) (humax : u v_act ≤ u_max)
    (hS0 : 0 ≤ G_raw.signedSum z v_act) (hSmax : G_raw.signedSum z v_act ≤ S_max)
    (hfault : z_lock ≤ z v_fault)
    (hkill : ((u_max + g * S_max) / tau - gL) / (g * z_lock) ≤ (m_kill : ℝ)) :
    let e_kill : OneLawTerm N := ⟨TermSign.zero, m_kill, [v_fault]⟩
    let G_mon : OneLawHypergraph N :=
      ⟨fun i => if i = v_act then e_kill :: G_raw.incoming i else G_raw.incoming i⟩
    ol1Step g gL tau G_mon u z v_act = 0 := by
  dsimp only
  have hvf_pos : 0 < z v_fault := lt_of_lt_of_le hzlock hfault
  have hS_mon : (⟨fun i => if i = v_act then
      (⟨TermSign.zero, m_kill, [v_fault]⟩ : OneLawTerm N) :: G_raw.incoming i
      else G_raw.incoming i⟩ : OneLawHypergraph N).signedSum z v_act =
      G_raw.signedSum z v_act := by
    unfold OneLawHypergraph.signedSum
    simp [TermSign.toReal]
  have hD_mon : (⟨fun i => if i = v_act then
      (⟨TermSign.zero, m_kill, [v_fault]⟩ : OneLawTerm N) :: G_raw.incoming i
      else G_raw.incoming i⟩ : OneLawHypergraph N).denomSum z v_act =
      (m_kill : ℝ) * z v_fault + G_raw.denomSum z v_act := by
    unfold OneLawHypergraph.denomSum
    simp [OneLawTerm.evalProd, abs_of_pos hvf_pos]
  have hD_raw_nn : 0 ≤ G_raw.denomSum z v_act := denomSum_nonneg G_raw z v_act
  have hgz : 0 < g * z_lock := mul_pos hg hzlock
  have hsh_ge : (u_max + g * S_max) / tau - gL ≤ g * ((m_kill : ℝ) * z v_fault) := by
    rw [div_le_iff₀ hgz] at hkill
    have h1 : (m_kill : ℝ) * (g * z_lock) ≤ (m_kill : ℝ) * (g * z v_fault) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfault hg.le) (Nat.cast_nonneg m_kill)
    linarith
  have hden_ge : (u_max + g * S_max) / tau ≤
      gL + u v_act + g * ((m_kill : ℝ) * z v_fault + G_raw.denomSum z v_act) := by
    nlinarith
  have hden_pos : 0 < gL + u v_act + g * ((m_kill : ℝ) * z v_fault + G_raw.denomSum z v_act) := by
    positivity
  have hnum_le : u v_act + g * G_raw.signedSum z v_act ≤ u_max + g * S_max := by
    have := mul_le_mul_of_nonneg_left hSmax hg.le
    linarith
  have hy_le_tau : (u v_act + g * G_raw.signedSum z v_act) /
      (gL + u v_act + g * ((m_kill : ℝ) * z v_fault + G_raw.denomSum z v_act)) ≤ tau := by
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hden_ge htau.le
    rw [div_mul_cancel₀ _ htau.ne'] at hmul
    linarith
  have hy_nn : 0 ≤ (u v_act + g * G_raw.signedSum z v_act) /
      (gL + u v_act + g * ((m_kill : ℝ) * z v_fault + G_raw.denomSum z v_act)) :=
    div_nonneg (by nlinarith) hden_pos.le
  unfold ol1Step ol1Target
  rw [abs_of_nonneg hu0, hS_mon, hD_mon]
  unfold shrinkTau
  rw [if_neg (not_lt.2 hy_le_tau), if_neg (by linarith)]

/-- **R71_05 (Zero-OS-Latency Positive-Cone Simplex Fail-Safe Backup Handoff — Layer A).**
    On `OneLawHypergraph N`, gating certified Simplex backup actuator `v_safe` via
    `[⟨.pos, m_bk, [v_fault, ref_safe]⟩]` (`u v_safe = 0`):
    1. Holds `ol1Step ... v_safe = 0` (`0.0` backup interference) whenever `z v_fault = 0`;
    2. Engages `theta < ol1Step ... v_safe` in 1 step once `z v_fault ≥ z_lock` and `z ref_safe ≥ z_ref`
       satisfy `gL * (theta + tau) / (1 - (theta + tau)) < g * m_bk * (z_lock * z_ref)`. -/
theorem r71_positive_cone_simplex_failsafe_backup_handoff
    {N : ℕ} (G : OneLawHypergraph N) (v_fault ref_safe v_safe : Fin N) (m_bk : ℕ)
    (g gL tau theta z_lock z_ref : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta) (hceil : theta + tau < 1)
    (hzlock : 0 ≤ z_lock) (hzref : 0 ≤ z_ref)
    (hinc : G.incoming v_safe = [⟨TermSign.pos, m_bk, [v_fault, ref_safe]⟩])
    (hu0 : u v_safe = 0) :
    (z v_fault = 0 → ol1Step g gL tau G u z v_safe = 0) ∧
    (z_lock ≤ z v_fault → z_ref ≤ z ref_safe →
      gL * (theta + tau) / (1 - (theta + tau)) < g * (m_bk : ℝ) * (z_lock * z_ref) →
      theta < ol1Step g gL tau G u z v_safe) := by
  refine ⟨?_, ?_⟩
  · intro hf0
    refine ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z v_safe hu0 ?_
    intro e he _; rw [hinc, List.mem_singleton] at he; subst he
    exact ⟨v_fault, by simp, hf0⟩
  · intro hfl hrf hdrive
    have h1mr : 0 < 1 - (theta + tau) := by linarith
    have hvf_nn : 0 ≤ z v_fault := le_trans hzlock hfl
    have hrf_nn : 0 ≤ z ref_safe := le_trans hzref hrf
    have hp_ge : z_lock * z_ref ≤ z v_fault * z ref_safe :=
      mul_le_mul hfl hrf hzref hvf_nn
    have hgp_gt : gL * (theta + tau) / (1 - (theta + tau)) <
        g * (m_bk : ℝ) * (z v_fault * z ref_safe) :=
      lt_of_lt_of_le hdrive
        (mul_le_mul_of_nonneg_left hp_ge (mul_nonneg hg (Nat.cast_nonneg m_bk)))
    rw [div_lt_iff₀ h1mr] at hgp_gt
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc, hu0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      TermSign.toReal, one_mul, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, mul_one,
      abs_zero, zero_add, abs_of_nonneg (mul_nonneg hvf_nn hrf_nn)]
    have hden : 0 < gL + g * ((m_bk : ℝ) * (z v_fault * z ref_safe)) := by positivity
    have hy_gt : theta + tau <
        (g * ((m_bk : ℝ) * (z v_fault * z ref_safe))) /
        (gL + g * ((m_bk : ℝ) * (z v_fault * z ref_safe))) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **R71_06 (Exact Hardware Kill-Shunt Sizing `iff` & Unbounded-Port Injection Converse — Layer C).**
    1. *Minimal Kill-Shunt Sizing `iff`:* For `0 < g, 0 < gL, 0 < tau, 0 < z_lock, 0 ≤ N_max`,
       `N_max / (gL + g * m_kill * z_lock) ≤ tau ↔ (N_max / tau - gL) / (g * z_lock) ≤ m_kill`;
    2. *Unbounded Direct-Port Injection Converse:* For ANY finite kill-shunt `m_kill ≥ 0` (`0 < tau < 1`),
       unbounded port injection `u_adv > (tau / (1 - tau)) * (gL + g * m_kill * z_lock)` exceeds `tau`,
       proving hardware input-current limiting (`u ≤ u_max`) is necessary and sufficient for non-bypassability. -/
theorem r71_hardware_kill_shunt_sizing_iff_and_unbounded_port_converse
    (g gL tau N_max m_kill z_lock u_adv : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hN : 0 ≤ N_max) (hmk : 0 ≤ m_kill) (hzlock : 0 < z_lock) :
    (N_max / (gL + g * m_kill * z_lock) ≤ tau ↔
      (N_max / tau - gL) / (g * z_lock) ≤ m_kill) ∧
    ((tau / (1 - tau)) * (gL + g * m_kill * z_lock) < u_adv →
      tau < u_adv / (gL + u_adv + g * m_kill * z_lock)) := by
  have _ := hN
  have hgz : 0 < g * z_lock := mul_pos hg hzlock
  have hden : 0 < gL + g * m_kill * z_lock := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hden, div_le_iff₀ hgz]
    constructor
    · intro h
      have hdiv : N_max / tau ≤ gL + g * m_kill * z_lock := (div_le_iff₀ htau0).2 (by linarith)
      linarith
    · intro h
      have hdiv : N_max / tau ≤ gL + g * m_kill * z_lock := by linarith
      have hmul := (div_le_iff₀ htau0).1 hdiv
      linarith
  · intro hu_gt
    have h1mt : 0 < 1 - tau := by linarith
    have hu_pos : 0 < u_adv :=
      lt_trans (mul_pos (div_pos htau0 h1mt) hden) hu_gt
    have hden_adv : 0 < gL + u_adv + g * m_kill * z_lock := by linarith
    rw [lt_div_iff₀ hden_adv]
    have hmul := mul_lt_mul_of_pos_right hu_gt h1mt
    have hcancel : (tau / (1 - tau)) * (gL + g * m_kill * z_lock) * (1 - tau) =
        tau * (gL + g * m_kill * z_lock) := by
      field_simp [h1mt.ne']
    rw [hcancel] at hmul
    linarith

end Theia.Steering.Part17

