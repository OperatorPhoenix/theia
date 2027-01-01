import Mathlib
import Theia.Rev4Laws
import Theia.Steering.Part10
import Arche.Core.Async

/-!
# `Theia.Steering.Part11` — One-Law Steering Foundations Rungs 44–47

Mechanizes the `24` Wave-4 Systems & Physics theorems (`12` Layer-A `OneLawHypergraph` laws + `12` Layer-C
exact algebraic / coding / graph / bifurcation laws, `0 sorry`, standard axioms only, leaving
`OneLawSteeringFoundations{,Part2..Part10}.lean` line numbers permanently frozen):

1. **Rung 44 (`§1`):** Positive-cone Hamming `[7, 4, 3]` parity-check syndrome decoder & single-error
   self-healing codebook (`r44_*`, `6` theorems).
2. **Rung 45 (`§2`):** Reversible dual-rail Fredkin (`CSWAP`) & Toffoli (`CCNOT`) conservative routing
   vs. Landauer pure-shunt bit-erasure collapse & mandatory Kirchhoff Joule heat (`r45_*`, `6` theorems).
3. **Rung 46 (`§3`):** Clockless asynchronous graph shortest-path wavefront, cycle-free first-arrival
   predecessor spanning trees, and dynamic obstacle pure-shunt corridor cutoff (`r46_*`, `6` theorems,
   crediting & calling `TopologicalOrganismRev4Laws.hp8_dcn_pallGated_mthal_collapse`).
4. **Rung 47 (`§4`):** Higher-order simplicial `k = 2, 3` vs. `k = 1` epidemic contagion backward
   bifurcation, 1-tick single-patient-zero extinction, and critical quarantine shunt firewall (`r47_*`, `6` theorems).
-/

set_option autoImplicit false

namespace Theia.Steering.Part11
open Arche.Core.Async

open Real
open Arche.Core
open Theia.Steering.Part06
open Theia.Steering.Part09

/-! ## §1. Rung 44 — Positive-Cone Hamming `[7, 4, 3]` Parity-Check Syndrome Decoder & Single-Error Self-Healing -/

/-- Hamming `[7, 4, 3]` systematic encoder mapping `(d1, d2, d3, d4)` to `(p1, p2, d1, p4, d2, d3, d4)` (`R44_04`). -/
def hamming74Encode (m : Fin 4 → Bool) : Fin 7 → Bool
  | ⟨0, _⟩ => xor (xor (m 0) (m 1)) (m 3)
  | ⟨1, _⟩ => xor (xor (m 0) (m 2)) (m 3)
  | ⟨2, _⟩ => m 0
  | ⟨3, _⟩ => xor (xor (m 1) (m 2)) (m 3)
  | ⟨4, _⟩ => m 1
  | ⟨5, _⟩ => m 2
  | ⟨6, _⟩ => m 3

/-- 3-bit Hamming parity-check syndrome `(s1, s2, s3)` of a 7-bit word `r` (`R44_04`). -/
def hamming74Syndrome (r : Fin 7 → Bool) : Bool × Bool × Bool :=
  (xor (xor (r 0) (r 2)) (xor (r 4) (r 6)),
   xor (xor (r 1) (r 2)) (xor (r 5) (r 6)),
   xor (xor (r 3) (r 4)) (xor (r 5) (r 6)))

/-- Hamming `[7, 4, 3]` single-error syndrome corrector (`R44_04`). -/
def hamming74Correct (r : Fin 7 → Bool) : Fin 7 → Bool :=
  let syn := hamming74Syndrome r
  fun i =>
    let b1 := (i.1 + 1) % 2 == 1
    let b2 := ((i.1 + 1) / 2) % 2 == 1
    let b3 := ((i.1 + 1) / 4) % 2 == 1
    if (syn.1 == b1) && (syn.2.1 == b2) && (syn.2.2 == b3) then !r i else r i

/-- **R44_01 (Positive-Cone Dual-Rail Bilinear `XOR` Zero-Spacer Safety & Exact Parity Truth — Layer C).**
    With pure-excitatory (`s = +1` ONLY, `0` negative weights) Order-2 bilinear pairing
    `X0 = m * (A0 * B0 + A1 * B1)`, `X1 = m * (A0 * B1 + A1 * B0)` (`m, zhi > 0`):
    1. Whenever either dual-rail operand is at the `(0, 0)` return-to-zero spacer, `(X0, X1) = (0, 0)`;
    2. Across all 4 Boolean input pairs `(a, b) ∈ Bool²` at rail amplitude `zhi > 0`, `(X0, X1)` is
       strictly 1-hot (`false` rail `= 0`) and encodes exact parity `xor a b`. -/
theorem r44_dual_rail_positive_cone_xor_zero_spacer_and_exact_parity
    (m zhi : ℝ) (a b : Bool) (hm : 0 < m) (hzhi : 0 < zhi) :
    (∀ B0 B1 : ℝ, m * (0 * B0 + 0 * B1) = 0 ∧ m * (0 * B1 + 0 * B0) = 0) ∧
    (∀ A0 A1 : ℝ, m * (A0 * 0 + A1 * 0) = 0 ∧ m * (A0 * 0 + A1 * 0) = 0) ∧
    (let A0 := if a then (0 : ℝ) else zhi
     let A1 := if a then zhi else (0 : ℝ)
     let B0 := if b then (0 : ℝ) else zhi
     let B1 := if b then zhi else (0 : ℝ)
     let X0 := m * (A0 * B0 + A1 * B1)
     let X1 := m * (A0 * B1 + A1 * B0)
     ((0 < X1 ∧ X0 = 0) ↔ xor a b = true) ∧
     ((0 < X0 ∧ X1 = 0) ↔ xor a b = false)) := by
  refine ⟨fun _ _ => ⟨by ring, by ring⟩, fun _ _ => ⟨by ring, by ring⟩, ?_⟩
  cases a <;> cases b <;> dsimp only <;> refine ⟨?_, ?_⟩ <;> simp <;> positivity

/-- **R44_02 (Order-3 Positive-Cone 3-Syndrome Intersection Unique 1-Hot Error Locator — Layer C).**
    Across all 8 syndrome triples `(s1, s2, s3) ∈ Bool³` at rail amplitude `zhi > 0` (`m > 0`):
    1. Clean syndrome `(false, false, false)` drives clean detector `m * S1_0 * S2_0 * S3_0 > 0` while
       holding ALL 7 bit-error locators `pos ∈ {1..7}` at **exact `0.0`**;
    2. Every non-zero syndrome `(s1, s2, s3) ≠ (false, false, false)` holds the clean detector at `0.0`
       and drives **strictly ONE** bit-error locator `i : Fin 7` strictly positive (`0.0` on all 6 others). -/
theorem r44_order3_three_syndrome_intersection_unique_onehot_locator
    (m zhi : ℝ) (s1 s2 s3 : Bool) (hm : 0 < m) (hzhi : 0 < zhi) :
    let S1_0 := if s1 then (0 : ℝ) else zhi
    let S1_1 := if s1 then zhi else (0 : ℝ)
    let S2_0 := if s2 then (0 : ℝ) else zhi
    let S2_1 := if s2 then zhi else (0 : ℝ)
    let S3_0 := if s3 then (0 : ℝ) else zhi
    let S3_1 := if s3 then zhi else (0 : ℝ)
    let clean := m * S1_0 * S2_0 * S3_0
    let loc : Fin 7 → ℝ := fun i =>
      let f1 := if (i.1 + 1) % 2 == 1 then S1_1 else S1_0
      let f2 := if ((i.1 + 1) / 2) % 2 == 1 then S2_1 else S2_0
      let f3 := if ((i.1 + 1) / 4) % 2 == 1 then S3_1 else S3_0
      m * f1 * f2 * f3
    ((s1 = false ∧ s2 = false ∧ s3 = false) → 0 < clean ∧ ∀ i : Fin 7, loc i = 0) ∧
    (¬ (s1 = false ∧ s2 = false ∧ s3 = false) →
      clean = 0 ∧ ∃ i : Fin 7, 0 < loc i ∧ ∀ j : Fin 7, j ≠ i → loc j = 0) := by
  have hpos : 0 < m * zhi * zhi * zhi := by positivity
  cases s1 <;> cases s2 <;> cases s3 <;> dsimp only
  · refine ⟨fun _ => ⟨hpos, fun i => ?_⟩, fun h => False.elim (h ⟨rfl, rfl, rfl⟩)⟩
    fin_cases i <;> norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.2.2), fun _ => ⟨by norm_num, ⟨3, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.2.1), fun _ => ⟨by norm_num, ⟨1, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.2.1), fun _ => ⟨by norm_num, ⟨5, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.1), fun _ => ⟨by norm_num, ⟨0, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.1), fun _ => ⟨by norm_num, ⟨4, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.1), fun _ => ⟨by norm_num, ⟨2, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num
  · refine ⟨fun h => False.elim (Bool.noConfusion h.1), fun _ => ⟨by norm_num, ⟨6, by simpa using hpos, fun j hj => ?_⟩⟩⟩
    fin_cases j <;> first | contradiction | norm_num

/-- **R44_03 (Clean-Codeword Zero-Disturbance Invariance on `OneLawHypergraph` — Layer A).**
    On `OneLawHypergraph N`, if every error-flip incoming hyperedge in `flipEdges` into corrected rail `out`
    is gated by an error-locator factor `errLoc ∈ e.factors` currently at `z errLoc = 0` (clean codeword),
    then `ol1Step` on `G` with `flipEdges ++ G_pass.incoming out` equals `ol1Step` on the uncorrupted
    pass-through hypergraph `G_pass` identically (`0.0` clean-codeword read-disturb!). -/
theorem r44_clean_codeword_zero_flip_disturbance_on_hypergraph
    {N : ℕ} (G_pass : OneLawHypergraph N) (flipEdges : List (OneLawTerm N))
    (g gL tau : ℝ) (u z : Fin N → ℝ) (out errLoc : Fin N)
    (hgated : ∀ e ∈ flipEdges, errLoc ∈ e.factors)
    (hclean : z errLoc = 0) :
    let G : OneLawHypergraph N :=
      ⟨fun i => if i = out then flipEdges ++ G_pass.incoming out else G_pass.incoming i⟩
    ol1Step g gL tau G u z out = ol1Step g gL tau G_pass u z out := by
  dsimp only
  induction flipEdges with
  | nil =>
    have hG_nil : (⟨fun i => if i = out then [] ++ G_pass.incoming out else G_pass.incoming i⟩ : OneLawHypergraph N) =
        G_pass := by
      cases G_pass; congr 1; funext i; by_cases hi : i = out <;> simp [hi]
    rw [hG_nil]
  | cons e rest ih =>
    have ih' := ih (fun e' he' => hgated e' (List.mem_cons_of_mem e he'))
    set G_rest : OneLawHypergraph N :=
      ⟨fun i => if i = out then rest ++ G_pass.incoming out else G_pass.incoming i⟩
    have hstep :=
      Arche.Calculus.SteeringFoundations1.r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
        G_rest g gL tau u z out errLoc e (hgated e List.mem_cons_self) hclean out
    have hG_eq :
        (⟨fun i => if i = out then (e :: rest) ++ G_pass.incoming out else G_pass.incoming i⟩ : OneLawHypergraph N) =
        ⟨fun i => if i = out then e :: G_rest.incoming i else G_rest.incoming i⟩ := by
      congr 1; funext i; by_cases hi : i = out <;> simp [G_rest, hi]
    rw [hG_eq, hstep, ih']

/-- **R44_04 (Exhaustive `128 / 128` Hamming `[7, 4, 3]` Zero- & Single-Bit Error Exact Self-Healing — Layer C).**
    For EVERY 4-bit message `(b0, b1, b2, b3) ∈ Bool⁴` (`16` codewords):
    1. Clean codeword `cw = hamming74Encode m` produces zero syndrome `(false, false, false)` and
       `hamming74Correct cw = cw` identically;
    2. Flipping ANY single bit `err : Fin 7` (`7` error positions, `16 × 8 = 128` states total) is
       recovered with **100% exactness**: `hamming74Correct (flip cw err) = cw`! -/
theorem r44_hamming74_exhaustive_128_single_error_exact_recovery
    (b0 b1 b2 b3 : Bool) (err i : Fin 7) :
    let m : Fin 4 → Bool := fun k =>
      match k.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
    let cw := hamming74Encode m
    let corrupted : Fin 7 → Bool := fun j => if j = err then !cw j else cw j
    hamming74Syndrome cw = (false, false, false) ∧
    hamming74Correct cw i = cw i ∧
    hamming74Correct corrupted i = cw i := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases err <;> fin_cases i <;> decide

/-- **R44_05 (Minimum-Distance-3 Two-Bit Error Syndrome Aliasing Converse Wall — Layer C).**
    Conversely, flipping ANY two distinct bit positions `e1 ≠ e2 : Fin 7` on a valid Hamming `[7, 4, 3]`
    codeword produces a non-zero syndrome that aliases with a third single-bit position, causing
    `hamming74Correct` to miscorrect onto a distinct distance-3 codeword (`∃ k, hamming74Correct rx2 k ≠ cw k`). -/
theorem r44_hamming74_two_bit_error_syndrome_aliasing_converse
    (b0 b1 b2 b3 : Bool) (e1 e2 : Fin 7) (hne : e1 ≠ e2) :
    let m : Fin 4 → Bool := fun k =>
      match k.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
    let cw := hamming74Encode m
    let rx2 : Fin 7 → Bool := fun j => if j = e1 ∨ j = e2 then !cw j else cw j
    hamming74Syndrome rx2 ≠ (false, false, false) ∧
    ∃ k : Fin 7, hamming74Correct rx2 k ≠ cw k := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases e1 <;> fin_cases e2 <;>
    first | contradiction | decide

/-- **R44_06 (Hamming `[7, 4, 3]` Quadratic Block-Failure Bound `≤ 21 p^2` & `4/7 > 1/3` Rate Advantage — Layer C).**
    Under independent per-bit error probability `p ∈ [0, 1]`, the `[7, 4, 3]` post-correction block
    failure probability `P_fail = 1 - (1 - p)^7 - 7 * p * (1 - p)^6` satisfies `0 ≤ P_fail ≤ 21 * p^2`,
    strictly improves over single-bit uncoded error rate `P_fail < p` across `p ∈ (0, 1 / 21)`, and
    achieves code rate `4 / 7 > 1 / 3` (`12 / 7`× higher information efficiency than 3-replica TMR). -/
theorem r44_hamming74_quadratic_block_error_bound_and_rate_advantage
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let P_fail := 1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6
    (1 / 3 : ℝ) < 4 / 7 ∧
    0 ≤ P_fail ∧
    P_fail ≤ 21 * p ^ 2 ∧
    (0 < p → p < 1 / 21 → P_fail < p) := by
  dsimp only
  have hq : 0 ≤ 1 - p := by linarith
  have hfac_lo : 1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6 =
      p ^ 2 * (21 * (1 - p) ^ 5 + 35 * p * (1 - p) ^ 4 + 35 * p ^ 2 * (1 - p) ^ 3 +
        21 * p ^ 3 * (1 - p) ^ 2 + 7 * p ^ 4 * (1 - p) + p ^ 5) := by ring
  have hfac_hi : 21 * p ^ 2 - (1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6) =
      p ^ 3 * (70 * (1 - p) ^ 2 + 35 * p * (1 - p) + 35 * p ^ 2 * (1 - p) ^ 2 +
        35 * p ^ 3 * (1 - p) + 14 * p ^ 2 + 6 * p ^ 4) := by ring
  have hlo_nn : 0 ≤ 1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6 := by
    rw [hfac_lo]; positivity
  have hhi_le : 1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6 ≤ 21 * p ^ 2 := by
    have : 0 ≤ 21 * p ^ 2 - (1 - (1 - p) ^ 7 - 7 * p * (1 - p) ^ 6) := by
      rw [hfac_hi]; positivity
    linarith
  refine ⟨by norm_num, hlo_nn, hhi_le, ?_⟩
  intro hp_pos hp_lt
  have h21 : 21 * p ^ 2 < p := by nlinarith
  linarith

/-! ## §2. Rung 45 — Reversible Dual-Rail Fredkin (`CSWAP`) & Toffoli (`CCNOT`) vs. Landauer Shunt Bit-Erasure -/

/-- Classical Boolean Fredkin (`CSWAP`) reversible gate on `Bool × Bool × Bool` (`R45_01`). -/
def fredkinBool (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if x.1 then (x.1, x.2.2, x.2.1) else x

/-- Classical Boolean Toffoli (`CCNOT`) reversible gate on `Bool × Bool × Bool` (`R45_02`). -/
def toffoliBool (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (x.1, x.2.1, if x.1 && x.2.1 then !x.2.2 else x.2.2)

/-- Integer Hamming weight of a Boolean triple (`R45_01`). -/
def tripleHammingWeight (x : Bool × Bool × Bool) : ℕ :=
  (if x.1 then 1 else 0) + (if x.2.1 then 1 else 0) + (if x.2.2 then 1 else 0)

/-- **R45_01 (Positive-Cone Dual-Rail Fredkin `CSWAP` Exact Involution, Bijection & Weight Conservation — Layer C).**
    Across all 8 Boolean triples `x = (c, a, b) ∈ Bool³` at rail level `zhi > 0` (`m > 0`), `fredkinBool`
    is an exact self-inverse bijection (`fredkinBool (fredkinBool x) = x`) that strictly conserves
    Hamming weight, and the pure-excitatory Order-2 positive-cone swap equations evaluate 1-hot (`0.0`
    false rails) with conserved total rail sum `C0' + C1' + A0' + A1' + B0' + B1' = 3 * (m * zhi^2)`. -/
theorem r45_fredkin_dual_rail_involution_bijection_and_weight_conservation
    (m zhi : ℝ) (c a b : Bool) (hm : 0 < m) (hzhi : 0 < zhi) :
    let x := (c, a, b)
    let y := fredkinBool x
    let C0 := if c then (0 : ℝ) else zhi
    let C1 := if c then zhi else (0 : ℝ)
    let A0 := if a then (0 : ℝ) else zhi
    let A1 := if a then zhi else (0 : ℝ)
    let B0 := if b then (0 : ℝ) else zhi
    let B1 := if b then zhi else (0 : ℝ)
    let C0' := m * (C0 * C0)
    let C1' := m * (C1 * C1)
    let A0' := m * (C0 * A0 + C1 * B0)
    let A1' := m * (C0 * A1 + C1 * B1)
    let B0' := m * (C0 * B0 + C1 * A0)
    let B1' := m * (C0 * B1 + C1 * A1)
    fredkinBool y = x ∧
    tripleHammingWeight y = tripleHammingWeight x ∧
    C0' + C1' + A0' + A1' + B0' + B1' = 3 * (m * zhi ^ 2) ∧
    ((0 < A1' ∧ A0' = 0) ↔ y.2.1 = true) ∧
    ((0 < B1' ∧ B0' = 0) ↔ y.2.2 = true) := by
  have hpos : 0 < m * zhi ^ 2 := by positivity
  have hzz : m * (zhi * zhi) = m * zhi ^ 2 := by ring
  cases c <;> cases a <;> cases b <;>
    simp [fredkinBool, tripleHammingWeight, hzz, hpos] <;> ring

/-- **R45_02 (Positive-Cone Order-3 Dual-Rail Toffoli `CCNOT` Exact Involution & `0.0` False-Rail Truth — Layer C).**
    Across all 8 Boolean triples `x = (a, b, c) ∈ Bool³` at rail level `zhi > 0` (`m > 0`), `toffoliBool`
    is an exact self-inverse permutation (`toffoliBool (toffoliBool x) = x`), and the pure-excitatory
    4-monomial Order-3 target equations `C0', C1'` fire **strictly ONE** monomial on the true rail
    (`= m * zhi^3 > 0`) and **exact `0.0`** on the false rail! -/
theorem r45_toffoli_order3_dual_rail_involution_and_exact_truth
    (m zhi : ℝ) (a b c : Bool) (hm : 0 < m) (hzhi : 0 < zhi) :
    let x := (a, b, c)
    let y := toffoliBool x
    let A0 := if a then (0 : ℝ) else zhi
    let A1 := if a then zhi else (0 : ℝ)
    let B0 := if b then (0 : ℝ) else zhi
    let B1 := if b then zhi else (0 : ℝ)
    let C0 := if c then (0 : ℝ) else zhi
    let C1 := if c then zhi else (0 : ℝ)
    let C0' := m * (A0 * B0 * C0 + A0 * B1 * C0 + A1 * B0 * C0 + A1 * B1 * C1)
    let C1' := m * (A0 * B0 * C1 + A0 * B1 * C1 + A1 * B0 * C1 + A1 * B1 * C0)
    toffoliBool y = x ∧
    C0' + C1' = m * zhi ^ 3 ∧
    ((C1' = m * zhi ^ 3 ∧ C0' = 0) ↔ y.2.2 = true) ∧
    ((C0' = m * zhi ^ 3 ∧ C1' = 0) ↔ y.2.2 = false) := by
  have h3 : m * (zhi * zhi * zhi) = m * zhi ^ 3 := by ring
  cases a <;> cases b <;> cases c <;>
    simp [toffoliBool, h3, hm.ne', hzhi.ne']

/-- **R45_03 (Reversible Positive-Cone Spacer Conservation & Exact `0.0 W` Dark Kirchhoff Power — Layer A).**
    On any positive-cone `OneLawHypergraph N` (`e.sign ≠ .neg`, `0 ≤ g, 0 < gL, 0 ≤ tau`) whose active
    incoming edges are non-empty (`e.factors ≠ []`), at the all-zero return-to-zero spacer `z = 0, u = 0`,
    every coordinate stays at `ol1Step = 0`, `+1V` rail conductance `kirchhoffPosCond` vanishes, and
    static two-rail Kirchhoff Joule dissipation `(1 - V)^2 * G_pos + V^2 * G_gnd` is **exact `0.0 W`**! -/
theorem r45_reversible_rtz_spacer_zero_state_and_zero_kirchhoff_power
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (_hg : 0 ≤ g) (_hgL : 0 < gL) (htau : 0 ≤ tau)
    (hnonempty : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → e.factors ≠ []) :
    ∀ i : Fin N,
      ol1Step g gL tau G (fun _ => 0) (fun _ => 0) i = 0 ∧
      kirchhoffPosCond g G (fun _ => 0) (fun _ => 0) i = 0 ∧
      let V := ol1Target g gL G (fun _ => 0) (fun _ => 0) i
      let G_pos := kirchhoffPosCond g G (fun _ => 0) (fun _ => 0) i
      let G_gnd := kirchhoffGndCond g gL G (fun _ => 0) i
      (1 - V) ^ 2 * G_pos + V ^ 2 * G_gnd = 0 := by
  intro i
  have hfactor0 : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → ∃ j ∈ e.factors, (0 : ℝ) = 0 := by
    intro e he hs
    cases hfs : e.factors with
    | nil => exact False.elim (hnonempty i e he hs hfs)
    | cons hd tl => exact ⟨hd, List.mem_cons_self, rfl⟩
  have hstep0 : ol1Step g gL tau G (fun _ => 0) (fun _ => 0) i = 0 :=
    ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) (fun _ => 0) i rfl hfactor0
  have hGp0 : kirchhoffPosCond g G (fun _ => 0) (fun _ => 0) i = 0 := by
    unfold kirchhoffPosCond
    have hsum0 : ((G.incoming i).map fun e =>
        if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd (fun _ => 0) else 0).sum = 0 := by
      refine List.sum_eq_zero (fun x hx => ?_)
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      by_cases hs : e.sign = TermSign.pos
      · obtain ⟨j, hj, _⟩ := hfactor0 e he (by rw [hs]; decide)
        rw [if_pos hs, e.evalProd_eq_zero_of_mem (fun _ => 0) hj rfl, mul_zero]
      · rw [if_neg hs]
    rw [hsum0]; ring
  have hV0 : ol1Target g gL G (fun _ => 0) (fun _ => 0) i = 0 := by
    have hS0 : G.signedSum (fun _ => 0) i = 0 := by
      unfold OneLawHypergraph.signedSum
      refine List.sum_eq_zero (fun x hx => ?_)
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      by_cases hs : e.sign = TermSign.zero
      · rw [hs, show TermSign.zero.toReal = 0 from rfl]; ring
      · obtain ⟨j, hj, _⟩ := hfactor0 e he hs
        rw [e.evalProd_eq_zero_of_mem (fun _ => 0) hj rfl, mul_zero]
    unfold ol1Target; rw [hS0, mul_zero, add_zero, zero_div]
  refine ⟨hstep0, hGp0, ?_⟩
  dsimp only
  rw [hV0, hGp0]; ring

/-- **R45_04 (Landauer Pure-Shunt Bit Erasure Many-to-One Non-Injective State Collapse — Layer A).**
    On the `N = 2` positive-cone shunt-erased bit latch `G_erase` (`bit 0` has self-latch `(+1, m_s, [0, 0])`
    plus reset shunt `(0, m_r, [1])`; `driver 1` holds fixed point `z_drv > 0`), whenever reset shunt
    pushes pre-shrinkage target `≤ tau` (`g * m_s * z1^2 ≤ tau * (gL + g * (m_s * z1^2 + m_r * z_drv))`),
    **two distinct pre-erasure states `z_zero = (0, z_drv)` and `z_one = (z1, z_drv)` (`z1 > 0`) map in
    1 step to the EXACT SAME post-erasure state `(0, z_drv)`**, proving no inverse recovery function exists! -/
theorem r45_landauer_pure_shunt_erasure_many_to_one_irreversibility
    (g gL tau z1 z_drv : ℝ) (ms mr : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hz1 : 0 < z1) (hzdrv : 0 < z_drv)
    (hshunt_kill : g * ((ms : ℝ) * z1 ^ 2) ≤
      tau * (gL + g * ((ms : ℝ) * z1 ^ 2 + (mr : ℝ) * z_drv))) :
    let G_erase : OneLawHypergraph 2 :=
      ⟨fun i => if i = 0 then [⟨TermSign.pos, ms, [0, 0]⟩, ⟨TermSign.zero, mr, [1]⟩]
                else [⟨TermSign.pos, ms, [1, 1]⟩]⟩
    let z_zero : Fin 2 → ℝ := fun i => if i = 0 then 0 else z_drv
    let z_one : Fin 2 → ℝ := fun i => if i = 0 then z1 else z_drv
    z_zero ≠ z_one ∧
    ol1Step g gL tau G_erase (fun _ => 0) z_zero = ol1Step g gL tau G_erase (fun _ => 0) z_one ∧
    ¬ ∃ Inv : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      Inv (ol1Step g gL tau G_erase (fun _ => 0) z_zero) = z_zero ∧
      Inv (ol1Step g gL tau G_erase (fun _ => 0) z_one) = z_one := by
  dsimp only
  set G_erase : OneLawHypergraph 2 :=
    ⟨fun i => if i = 0 then [⟨TermSign.pos, ms, [0, 0]⟩, ⟨TermSign.zero, mr, [1]⟩]
              else [⟨TermSign.pos, ms, [1, 1]⟩]⟩
  set z_zero : Fin 2 → ℝ := fun i => if i = 0 then 0 else z_drv
  set z_one : Fin 2 → ℝ := fun i => if i = 0 then z1 else z_drv
  have hneq : z_zero ≠ z_one := by
    intro h
    have h0 := congrFun h 0
    simp [z_zero, z_one] at h0
    linarith
  have hstep_eq : ol1Step g gL tau G_erase (fun _ => 0) z_zero =
      ol1Step g gL tau G_erase (fun _ => 0) z_one := by
    funext i
    fin_cases i
    · have h0_z : ol1Step g gL tau G_erase (fun _ => 0) z_zero 0 = 0 := by
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_erase (fun _ => 0) z_zero 0 rfl
        intro e he hs
        simp only [G_erase, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨0, by simp, by simp [z_zero]⟩
        · exact False.elim (hs rfl)
      have h0_o : ol1Step g gL tau G_erase (fun _ => 0) z_one 0 = 0 := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
        simp only [G_erase, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, List.sum_cons, List.sum_nil, add_zero, zero_add, abs_zero, z_one,
          Fin.isValue, one_ne_zero]
        rw [show TermSign.pos.toReal = 1 from rfl, show TermSign.zero.toReal = 0 from rfl,
            abs_of_pos (mul_pos hz1 hz1), abs_of_pos hzdrv]
        have hden : 0 < gL + g * ((ms : ℝ) * (z1 * z1) + (mr : ℝ) * z_drv) := by positivity
        have hnum_nn : 0 ≤ g * (1 * (ms : ℝ) * (z1 * z1) + 0 * (mr : ℝ) * z_drv) := by positivity
        have hy_nn : 0 ≤ (g * (1 * (ms : ℝ) * (z1 * z1) + 0 * (mr : ℝ) * z_drv)) /
            (gL + g * ((ms : ℝ) * (z1 * z1) + (mr : ℝ) * z_drv)) := div_nonneg hnum_nn hden.le
        have hy_le : (g * (1 * (ms : ℝ) * (z1 * z1) + 0 * (mr : ℝ) * z_drv)) /
            (gL + g * ((ms : ℝ) * (z1 * z1) + (mr : ℝ) * z_drv)) ≤ tau := by
          rw [div_le_iff₀ hden]; nlinarith
        unfold shrinkTau
        rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
      exact h0_z.trans h0_o.symm
    · unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      simp [G_erase, z_zero, z_one]
  refine ⟨hneq, hstep_eq, ?_⟩
  rintro ⟨Inv, hI0, hI1⟩
  rw [hstep_eq] at hI0
  exact hneq (hI0.symm.trans hI1)

/-- **R45_05 (Active Pure-Shunt Bit Erasure Mandatory Positive Kirchhoff Joule Heat — Layer A).**
    During physical erasure of an active `1`-latched coordinate `i` (`0 < g, 0 < gL`, `z ≥ 0, u i ≥ 0`,
    active self-latch edge `e_on ∈ G.incoming i` with `e_on.sign = .pos, 0 < e_on.mult, ∀ j ∈ e_on.factors, 0 < z j`,
    and active erase shunt `e_sh ∈ G.incoming i` with `e_sh.sign = .zero`), the two-rail passive Kirchhoff
    crossbar (`R36_01/03`) **necessarily dissipates strictly positive Joule heat**:
    `0 < (1 - V)^2 * G_pos + V^2 * G_gnd = (G_pos * G_gnd) / (G_pos + G_gnd)`! -/
theorem r45_active_shunt_bit_erasure_strictly_positive_kirchhoff_joule_heat
    {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ)
    (hg : 0 < g) (hgL : 0 < gL)
    (u z : Fin N → ℝ) (i : Fin N)
    (hu : 0 ≤ u i) (hz : ∀ j : Fin N, 0 ≤ z j)
    (hpos : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (e_on : OneLawTerm N) (heon_mem : e_on ∈ G.incoming i)
    (heon_sign : e_on.sign = TermSign.pos) (heon_mult : 0 < e_on.mult)
    (heon_act : ∀ j ∈ e_on.factors, 0 < z j) :
    let G_pos := kirchhoffPosCond g G u z i
    let G_gnd := kirchhoffGndCond g gL G z i
    let V := ol1Target g gL G u z i
    let P_erase := (1 - V) ^ 2 * G_pos + V ^ 2 * G_gnd
    0 < G_pos ∧ 0 < G_gnd ∧
    P_erase = (G_pos * G_gnd) / (G_pos + G_gnd) ∧
    0 < P_erase := by
  dsimp only
  have hr36 := r36_passive_kirchhoff_divider_exact_ol1Target_equivalence
    G g gL hg.le hgL u z i hu hz hpos
  dsimp only at hr36
  rcases hr36 with ⟨hGp_nn, hGg_pos, _, _, hV_iff⟩
  have hV_eq : ol1Target g gL G u z i =
      kirchhoffPosCond g G u z i / (kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i) := by
    have hkcl := (hV_iff (ol1Target g gL G u z i)).2 rfl
    have htot : 0 < kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i := by linarith
    exact (eq_div_iff htot.ne').2 (by linarith)
  have heon_prod_pos : 0 < e_on.evalProd z := by
    have hlist_pos : ∀ fs : List (Fin N), (∀ j ∈ fs, 0 < z j) → 0 < (fs.map z).prod := by
      intro fs hfs
      induction fs with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_pos (hfs j List.mem_cons_self)
          (ih (fun j' hj' => hfs j' (List.mem_cons_of_mem j hj')))
    exact hlist_pos e_on.factors heon_act
  have hterm_nn : ∀ e : OneLawTerm N,
      0 ≤ (if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0) := by
    intro e
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _)
        (List.prod_nonneg (fun x hx => by rcases List.mem_map.1 hx with ⟨j, _, rfl⟩; exact hz j))
    · exact le_rfl
  have hmem_le_sum : ∀ es : List (OneLawTerm N), e_on ∈ es →
      (if e_on.sign = TermSign.pos then (e_on.mult : ℝ) * e_on.evalProd z else 0) ≤
        (es.map fun e => if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum := by
    intro es hmem
    induction es with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hmem with rfl | htl
      · have htl_nn : 0 ≤ (tl.map fun e => if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum :=
          List.sum_nonneg (fun x hx => by rcases List.mem_map.1 hx with ⟨e', _, rfl⟩; exact hterm_nn e')
        linarith
      · linarith [hterm_nn hd, ih htl]
  have hGp_pos : 0 < kirchhoffPosCond g G u z i := by
    unfold kirchhoffPosCond
    have h1 := hmem_le_sum (G.incoming i) heon_mem
    rw [if_pos heon_sign] at h1
    have heon_val : 0 < (e_on.mult : ℝ) * e_on.evalProd z :=
      mul_pos (Nat.cast_pos.2 heon_mult) heon_prod_pos
    have hsum_pos : 0 < ((G.incoming i).map fun e =>
        if e.sign = TermSign.pos then (e.mult : ℝ) * e.evalProd z else 0).sum := lt_of_lt_of_le heon_val h1
    nlinarith [mul_pos hg hsum_pos]
  have hjoule := r36_thomson_minimum_joule_heat_and_zero_dark_power_identity
    (kirchhoffPosCond g G u z i) (kirchhoffGndCond g gL G z i) 0 hGp_pos.le hGg_pos
  dsimp only at hjoule
  rw [hV_eq]
  have htot_pos : 0 < kirchhoffPosCond g G u z i + kirchhoffGndCond g gL G z i := by linarith
  exact ⟨hGp_pos, hGg_pos, hjoule.2.1,
    by rw [hjoule.2.1]; exact div_pos (mul_pos hGp_pos hGg_pos) htot_pos⟩

/-- **R45_06 (Garbage-Free Irreversible `AND` Information-Loss Pigeonhole Theorem — Layer C).**
    No function `F : Bool × Bool → Bool` computing Boolean conjunction `a && b` (or with any `≤ 1`-bit
    output) can be invertible: `(false, false), (false, true), (true, false)` all collide at `false`
    (`3 -> 1` state collapse), requiring at least `2` preserved garbage/ancilla bits as in `toffoliBool`. -/
theorem r45_irreversible_boolean_and_three_to_one_collision_impossibility :
    let f : Bool × Bool → Bool := fun p => p.1 && p.2
    f (false, false) = false ∧ f (false, true) = false ∧ f (true, false) = false ∧
    ¬ Function.Injective f := by
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro hinj
  have h : ((false, false) : Bool × Bool) = (false, true) :=
    hinj (rfl : (fun p : Bool × Bool => p.1 && p.2) (false, false) =
      (fun p : Bool × Bool => p.1 && p.2) (false, true))
  simp at h

/-! ## §3. Rung 46 — Clockless Asynchronous Graph Shortest-Path Wavefront & Dynamic Obstacle Re-Routing -/

/-- **R46_01 (Graph Wavefront Speed-of-Light Causal Lower Bound `t < dist v → z_t(v) = 0` — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`, `u ≡ 0`), given any hop-distance function `dist : Fin N → ℕ`
    such that `z0 v = 0` whenever `0 < dist v` and every active (`e.sign ≠ .zero`) incoming hyperedge
    into `v` (`0 < dist v`) contains a factor `j ∈ e.factors` satisfying `dist v ≤ dist j + 1`,
    EVERY vertex `v` satisfies `ol1Iter g gL tau G (fun _ _ => 0) z0 t v = 0` for all `t < dist v`! -/
theorem r46_graph_wavefront_causal_hop_distance_lower_bound
    {N : ℕ} (G : OneLawHypergraph N) (dist : Fin N → ℕ)
    (g gL tau : ℝ) (htau : 0 ≤ tau) (z0 : Fin N → ℝ)
    (hz0 : ∀ v : Fin N, 0 < dist v → z0 v = 0)
    (hstep_dist : ∀ v : Fin N, 0 < dist v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      ∃ j ∈ e.factors, dist v ≤ dist j + 1) :
    ∀ (t : ℕ) (v : Fin N), t < dist v → ol1Iter g gL tau G (fun _ _ => 0) z0 t v = 0 := by
  intro t
  induction t with
  | zero =>
    intro v hv
    exact hz0 v hv
  | succ t ih =>
    intro v hv
    simp only [ol1Iter]
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0)
      (ol1Iter g gL tau G (fun _ _ => 0) z0 t) v rfl
    intro e he hs
    obtain ⟨j, hj_mem, hj_dist⟩ := hstep_dist v (by omega) e he hs
    exact ⟨j, hj_mem, ih j (by omega)⟩

/-- **R46_02 (Regenerative Wavefront Exact Shortest-Hop Ignition `t ≥ dist v → z_hi ≤ z_t(v)` — Layer A).**
    On a pure-excitatory `OneLawHypergraph N` (`e.sign = .pos`, `0 ≤ g, 0 < gL, 0 ≤ tau`), suppose
    source vertices (`dist v = 0`) start at `zhi ≤ z0 v` (`0 ≤ z0`, `0 < zhi`) and self-sustain above `zhi`,
    while every vertex `v` with `0 < dist v` has a shortest-path predecessor `u` (`dist u + 1 = dist v`)
    such that `u` alone at `zhi` drives `ol1Step ... v ≥ zhi`. Then `zhi ≤ ol1Iter ... t v` for ALL
    `t ≥ dist v`, so combining with `R46_01` proves **exact first-ignition tick `t*(v) = dist v`**! -/
theorem r46_regenerative_wavefront_exact_shortest_hop_ignition
    {N : ℕ} (G : OneLawHypergraph N) (dist : Fin N → ℕ)
    (g gL tau zhi : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < zhi)
    (z0 : Fin N → ℝ) (hz0_nn : ∀ i, 0 ≤ z0 i)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hsrc0 : ∀ s : Fin N, dist s = 0 → zhi ≤ z0 s)
    (hsrc_hold : ∀ s : Fin N, dist s = 0 →
      zhi ≤ ol1Step g gL tau G (fun _ => 0) (fun j => if j = s then zhi else 0) s)
    (hpred_fire : ∀ v : Fin N, 0 < dist v → ∃ u : Fin N, dist u + 1 = dist v ∧
      zhi ≤ ol1Step g gL tau G (fun _ => 0) (fun j => if j = u then zhi else 0) v) :
    ∀ (t : ℕ) (v : Fin N),
      0 ≤ ol1Iter g gL tau G (fun _ _ => 0) z0 t v ∧
      (dist v ≤ t → zhi ≤ ol1Iter g gL tau G (fun _ _ => 0) z0 t v) := by
  have h1_nn : ∀ u : Fin N, ∀ j : Fin N, 0 ≤ (if j = u then zhi else 0) := by
    intro u j; split_ifs <;> linarith
  intro t
  induction t with
  | zero =>
    intro v
    refine ⟨hz0_nn v, fun hd => ?_⟩
    exact hsrc0 v (Nat.eq_zero_of_le_zero hd)
  | succ t ih =>
    set zt := ol1Iter g gL tau G (fun _ _ => 0) z0 t
    have hzt_nn : ∀ j : Fin N, 0 ≤ zt j := fun j => (ih j).1
    intro v
    have hstep_nn := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
      G g gL tau hg hgL htau (fun _ => 0) (fun _ => 0) zt zt v (hexc v)
      le_rfl le_rfl hzt_nn (fun _ => le_rfl)).1
    refine ⟨hstep_nn, fun hd => ?_⟩
    simp only [ol1Iter]
    by_cases hv0 : dist v = 0
    · have hzv : zhi ≤ zt v := (ih v).2 (by omega)
      have hle : ∀ j : Fin N, (if j = v then zhi else 0) ≤ zt j := by
        intro j; split_ifs with hj
        · subst hj; exact hzv
        · exact hzt_nn j
      have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
        G g gL tau hg hgL htau (fun _ => 0) (fun _ => 0) (fun j => if j = v then zhi else 0) zt v
        (hexc v) le_rfl le_rfl (h1_nn v) hle).2
      exact le_trans (hsrc_hold v hv0) hmono
    · obtain ⟨u, hu_dist, hu_fire⟩ := hpred_fire v (Nat.pos_of_ne_zero hv0)
      have hzu : zhi ≤ zt u := (ih u).2 (by omega)
      have hle : ∀ j : Fin N, (if j = u then zhi else 0) ≤ zt j := by
        intro j; split_ifs with hj
        · subst hj; exact hzu
        · exact hzt_nn j
      have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
        G g gL tau hg hgL htau (fun _ => 0) (fun _ => 0) (fun j => if j = u then zhi else 0) zt v
        (hexc v) le_rfl le_rfl (h1_nn u) hle).2
      exact le_trans hu_fire hmono

/-- **R46_03 (Strict Arrival-Timestamp Predecessor-Lock Universal Cycle-Free Spanning-Tree Theorem — Layer C).**
    On ANY finite directed or cyclic graph `V`, if every vertex `v ≠ source` locks onto a predecessor
    `parent v` whose wavefront arrival time is strictly earlier (`arr (parent v) < arr v`), then for
    EVERY non-empty walk length `k ≥ 1` and EVERY vertex `v ≠ source`, `(parent^[k]) v ≠ v` (`0` routing
    loops of any period!) and iterating `parent` strictly decreases `arr` toward `source`! -/
theorem r46_first_arrival_predecessor_lock_universal_cycle_freeness
    {V : Type*} [DecidableEq V] (source : V) (parent : V → V) (arr : V → ℕ)
    (hsrc_min : arr source = 0)
    (hnon_src : ∀ v : V, v ≠ source → 0 < arr v)
    (hstrict : ∀ v : V, v ≠ source → arr (parent v) < arr v)
    (hfix_src : parent source = source) :
    (∀ (k : ℕ) (v : V), 1 ≤ k → v ≠ source → (parent^[k]) v ≠ v) ∧
    (∀ (k : ℕ) (v : V), arr v ≤ k → (parent^[k]) v = source) := by
  have hiter_lt : ∀ (k : ℕ) (v : V), 1 ≤ k → v ≠ source → arr ((parent^[k]) v) < arr v := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro v _ hv
      by_cases hk0 : k = 0
      · subst hk0; simpa using hstrict v hv
      · have hk1 : 1 ≤ k := by omega
        rw [Function.iterate_succ_apply']
        set w := (parent^[k]) v
        have hw_lt : arr w < arr v := ih v hk1 hv
        by_cases hws : w = source
        · rw [hws, hfix_src, hsrc_min]; exact hnon_src v hv
        · exact lt_trans (hstrict w hws) hw_lt
  refine ⟨?_, ?_⟩
  · intro k v hk hv hcyc
    have hlt := hiter_lt k v hk hv
    rw [hcyc] at hlt
    exact lt_irrefl _ hlt
  · intro k
    induction k with
    | zero =>
      intro v hv
      by_contra hne
      have := hnon_src v hne
      omega
    | succ k ih =>
      intro v hv
      have hiter_comm : (parent^[k + 1]) v = (parent^[k]) (parent v) :=
        Function.iterate_succ_apply parent k v
      rw [hiter_comm]
      by_cases hvs : v = source
      · rw [hvs, hfix_src]; exact ih source (by omega)
      · have hlt := hstrict v hvs
        exact ih (parent v) (by omega)

/-- **R46_04 (Closed Capture-Window `OPEN_v = 0` Late-Predecessor Zero-Hijack Invariance — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`), once vertex `v`'s first-arrival capture latch `open_v` has
    drained to `z open_v = 0`, any competing late-arriving predecessor pointer `p_late` (`u p_late = 0`,
    `z p_late = 0`) whose active incoming edges either self-latch (`p_late ∈ e.factors`) or require
    `open_v ∈ e.factors` remains at **exact `0.0`** under `ol1Step` regardless of arbitrarily strong
    late incoming corridor waves `E_{w->v}`! -/
theorem r46_closed_capture_window_blocks_late_predecessor_hijack
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (p_late open_v : Fin N)
    (hu0 : u p_late = 0) (hp0 : z p_late = 0) (hopen0 : z open_v = 0)
    (hgated : ∀ e ∈ G.incoming p_late, e.sign ≠ TermSign.zero →
      p_late ∈ e.factors ∨ open_v ∈ e.factors) :
    ol1Step g gL tau G u z p_late = 0 := by
  apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z p_late hu0
  intro e he hs
  rcases hgated e he hs with hp | ho
  · exact ⟨p_late, hp, hp0⟩
  · exact ⟨open_v, ho, hopen0⟩

/-- **R46_05 (Dynamic Obstacle Pure-Shunt Corridor Erase & Two-Tick Blocked-Relay Cutoff — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`), when directed edge relay `edge_uv` (`u edge_uv = 0`) has all
    active incoming hyperedges gated by corridor-open latch `clear_uv ∈ e.factors`:
    1. Once `z clear_uv = 0`, `ol1Step g gL tau G u z edge_uv = 0` immediately (crediting & calling
       `TopologicalOrganismRev4Laws.hp8_dcn_pallGated_mthal_collapse`);
    2. Dynamically, injecting an obstacle pure shunt `e_obs = ⟨.zero, d_obs, [obs]⟩` onto `clear_uv`
       (`edge_uv ≠ clear_uv`, `u clear_uv = 0`, `g * S_clear ≤ tau * (gL + g * (d_obs * z obs + D_clear))`)
       erases `clear_uv` to `0` on tick 1 and zeroes `edge_uv` to **exact `0.0`** on tick 2 even while
       upstream wavefront vertices remain arbitrarily saturated! -/
theorem r46_obstacle_shunt_corridor_zeroes_blocked_edge_relay
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (u z : Fin N → ℝ) (edge_uv clear_uv obs : Fin N) (d_obs : ℕ)
    (hu0 : u edge_uv = 0)
    (hgated : ∀ e ∈ G.incoming edge_uv, e.sign ≠ TermSign.zero → clear_uv ∈ e.factors) :
    (z clear_uv = 0 → ol1Step g gL tau G u z edge_uv = 0) ∧
    (let e_obs : OneLawTerm N := ⟨TermSign.zero, d_obs, [obs]⟩
     let G_obs : OneLawHypergraph N :=
       ⟨fun i => if i = clear_uv then e_obs :: G.incoming i else G.incoming i⟩
     edge_uv ≠ clear_uv → 0 < g → 0 < gL → u clear_uv = 0 →
     0 ≤ z obs → 0 ≤ G.signedSum z clear_uv →
     g * G.signedSum z clear_uv ≤ tau * (gL + g * ((d_obs : ℝ) * z obs + G.denomSum z clear_uv)) →
     ∀ u_next : Fin N → ℝ, u_next edge_uv = 0 →
       ol1Step g gL tau G_obs u z clear_uv = 0 ∧
       ol1Step g gL tau G_obs u_next (ol1Step g gL tau G_obs u z) edge_uv = 0) := by
  refine ⟨fun hclear0 =>
    Theia.Rev4Laws.hp8_dcn_pallGated_mthal_collapse
      g gL tau htau G edge_uv clear_uv u z hu0 hgated hclear0, ?_⟩
  dsimp only
  set e_obs : OneLawTerm N := ⟨TermSign.zero, d_obs, [obs]⟩
  set G_obs : OneLawHypergraph N :=
    ⟨fun i => if i = clear_uv then e_obs :: G.incoming i else G.incoming i⟩
  intro hne hg hgL hu_cl hzobs hS_nn hquench u_next hu_next
  have hD_nn : 0 ≤ G.denomSum z clear_uv := denomSum_nonneg G z clear_uv
  have hS_eq : G_obs.signedSum z clear_uv = G.signedSum z clear_uv := by
    unfold OneLawHypergraph.signedSum
    simp [G_obs, e_obs, TermSign.toReal]
  have hD_eq : G_obs.denomSum z clear_uv = (d_obs : ℝ) * z obs + G.denomSum z clear_uv := by
    unfold OneLawHypergraph.denomSum
    simp [G_obs, e_obs, OneLawTerm.evalProd, abs_of_nonneg hzobs]
  have hstep1 : ol1Step g gL tau G_obs u z clear_uv = 0 := by
    unfold ol1Step ol1Target
    rw [hu_cl, abs_zero, add_zero, zero_add, hS_eq, hD_eq]
    have hden : 0 < gL + g * ((d_obs : ℝ) * z obs + G.denomSum z clear_uv) := by positivity
    have hy_nn : 0 ≤ (g * G.signedSum z clear_uv) /
        (gL + g * ((d_obs : ℝ) * z obs + G.denomSum z clear_uv)) :=
      div_nonneg (by positivity) hden.le
    have hy_le : (g * G.signedSum z clear_uv) /
        (gL + g * ((d_obs : ℝ) * z obs + G.denomSum z clear_uv)) ≤ tau :=
      (div_le_iff₀ hden).2 hquench
    unfold shrinkTau
    rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
  have hgated_obs : ∀ e ∈ G_obs.incoming edge_uv, e.sign ≠ TermSign.zero → clear_uv ∈ e.factors := by
    intro e he hs
    have hinc : G_obs.incoming edge_uv = G.incoming edge_uv := by simp [G_obs, hne]
    rw [hinc] at he
    exact hgated e he hs
  exact ⟨hstep1,
    Theia.Rev4Laws.hp8_dcn_pallGated_mthal_collapse
      g gL tau htau G_obs edge_uv clear_uv u_next (ol1Step g gL tau G_obs u z) hu_next hgated_obs hstep1⟩

/-- **R46_06 (Obstacle Cut-Set Disconnected Target All-Time Sync & Async Zero Reachability — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`), if obstacle shunts isolate a reachable vertex/relay component
    `Reach : Fin N → Prop` so that every active incoming hyperedge into any `v` with `¬ Reach v` carries
    a factor `j` with `¬ Reach j` (or an already-zeroed blocked corridor `¬ Reach clear`), then from
    `z0 v = 0` and `u t v = 0` on `¬ Reach`, EVERY disconnected vertex stays at **exact `0.0` across ALL
    `t ∈ ℕ` under both `ol1Iter` and `ol1AsyncIter`**! -/
theorem r46_obstacle_cut_disconnected_component_all_time_zero_wavefront
    {N : ℕ} (G : OneLawHypergraph N) (Reach : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hcut : ∀ v : Fin N, ¬ Reach v → ∀ e ∈ G.incoming v, e.sign ≠ TermSign.zero →
      ∃ j ∈ e.factors, ¬ Reach j)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu0 : ∀ (t : ℕ) (v : Fin N), ¬ Reach v → u t v = 0)
    (hz0 : ∀ v : Fin N, ¬ Reach v → z0 v = 0) :
    ∀ (t : ℕ) (v : Fin N), ¬ Reach v →
      ol1Iter g gL tau G u z0 t v = 0 ∧
      ol1AsyncIter g gL tau G S r u z0 t v = 0 := by
  intro t
  induction t with
  | zero => intro v hv; exact ⟨hz0 v hv, hz0 v hv⟩
  | succ t ih =>
    intro v hv
    refine ⟨?_, ?_⟩
    · simp only [ol1Iter]
      exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1Iter g gL tau G u z0 t) v
        (hu0 t v hv) (fun e he hs => by
          obtain ⟨j, hj_mem, hj_unr⟩ := hcut v hv e he hs
          exact ⟨j, hj_mem, (ih j hj_unr).1⟩)
    · simp only [ol1AsyncIter, ol1AsyncStep]
      have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) v = 0 :=
        ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) v
          (hu0 t v hv) (fun e he hs => by
            obtain ⟨j, hj_mem, hj_unr⟩ := hcut v hv e he hs
            exact ⟨j, hj_mem, (ih j hj_unr).2⟩)
      rw [(ih v hv).2, hstep0]
      split_ifs <;> ring

/-! ## §4. Rung 47 — Higher-Order Simplicial `k = 2, 3` vs. `k = 1` Epidemic Contagion & Critical Quarantine Shunt -/

/-- **R47_01 (Order-1 Dyadic Contagion Transcritical `R_0 = M_1 / a = 1` Bifurcation & Zero Critical-Mass Wall — Layer C).**
    For homogeneous dyadic (`k = 1`) contagion `F1(z) = (M1 * z) / (a + M1 * z)` (`0 < a, 0 < M1`):
    1. **Sub-threshold (`M1 ≤ a`):** `F1(z) < z` for ALL `z > 0` (unconditional epidemic extinction);
    2. **Super-threshold (`a < M1`):** Unique positive endemic fixed point `z_end = 1 - a / M1 ∈ (0, 1)`
       satisfies `F1(z_end) = z_end`, AND **every arbitrarily small positive spark `0 < z < z_end` strictly
       amplifies `z < F1(z)`** (`0` critical-mass protection!). -/
theorem r47_order1_dyadic_contagion_transcritical_threshold_iff
    (a M1 : ℝ) (ha : 0 < a) (hM1 : 0 < M1) :
    let F1 := fun z => (M1 * z) / (a + M1 * z)
    (M1 ≤ a → ∀ z : ℝ, 0 < z → F1 z < z) ∧
    (a < M1 →
      let z_end := 1 - a / M1
      0 < z_end ∧ z_end < 1 ∧ F1 z_end = z_end ∧
      (∀ z : ℝ, 0 < z → z < z_end → z < F1 z) ∧
      (∀ z : ℝ, z_end < z → F1 z < z)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hle z hz
    have hden : 0 < a + M1 * z := by positivity
    rw [div_lt_iff₀ hden]
    have : M1 * z ^ 2 > 0 := by positivity
    nlinarith
  · intro hgt
    set z_end := 1 - a / M1
    have hze_eq : z_end = (M1 - a) / M1 := by
      dsimp only [z_end]; field_simp [hM1.ne']
    have hze_pos : 0 < z_end := by rw [hze_eq]; exact div_pos (by linarith) hM1
    have hze_lt1 : z_end < 1 := by
      dsimp only [z_end]; have : 0 < a / M1 := div_pos ha hM1; linarith
    have hden_e : 0 < a + M1 * z_end := by positivity
    have hMz_e : M1 * z_end = M1 - a := by
      rw [hze_eq]; field_simp [hM1.ne']
    refine ⟨hze_pos, hze_lt1, ?_, ?_, ?_⟩
    · rw [div_eq_iff hden_e.ne']
      nlinarith [hMz_e]
    · intro z hz hlt
      have hden : 0 < a + M1 * z := by positivity
      rw [lt_div_iff₀ hden]
      have hMz_lt : M1 * z < M1 - a := by nlinarith [mul_lt_mul_of_pos_left hlt hM1, hMz_e]
      nlinarith
    · intro z hgt_e
      have hz : 0 < z := lt_trans hze_pos hgt_e
      have hden : 0 < a + M1 * z := by positivity
      rw [div_lt_iff₀ hden]
      have hMz_gt : M1 - a < M1 * z := by nlinarith [mul_lt_mul_of_pos_left hgt_e hM1, hMz_e]
      nlinarith

/-- **R47_02 (Simplicial `k = 2` Contagion Backward Bifurcation, Critical-Mass Tipping & Bistability — Layer C).**
    For homogeneous 2-simplex (`k = 2`) contagion `F2(z) = (M2 * z^2) / (a + M2 * z^2)` with `4 * a < M2` (`0 < a`):
    1. Both critical-mass threshold `z_minus = (1 - √(1 - 4a/M2)) / 2` and endemic plateau
       `z_plus = (1 + √(1 - 4a/M2)) / 2` satisfy `0 < z_minus < 1/2 < z_plus < 1` and `F2(z_±) = z_±`;
    2. **Sub-Critical Extinction Basin:** Every `z ∈ (0, z_minus)` obeys `F2(z) < z` (collapsing toward `0`);
    3. **Explosive Super-Critical Basin:** Every `z ∈ (z_minus, z_plus)` obeys `z < F2(z) < z_plus`! -/
theorem r47_simplicial_order2_backward_bifurcation_bistability_and_critical_mass
    (a M2 : ℝ) (ha : 0 < a) (hM2 : 4 * a < M2) :
    let F2 := fun z => (M2 * z ^ 2) / (a + M2 * z ^ 2)
    let disc := 1 - 4 * a / M2
    let z_minus := (1 - Real.sqrt disc) / 2
    let z_plus := (1 + Real.sqrt disc) / 2
    0 < z_minus ∧ z_minus < 1 / 2 ∧ 1 / 2 < z_plus ∧ z_plus < 1 ∧
    F2 z_minus = z_minus ∧ F2 z_plus = z_plus ∧
    (∀ z : ℝ, 0 < z → z < z_minus → F2 z < z) ∧
    (∀ z : ℝ, z_minus < z → z < z_plus → z < F2 z ∧ F2 z < z_plus) := by
  dsimp only
  have hM2_pos : 0 < M2 := by linarith
  set disc := 1 - 4 * a / M2
  have hdisc_pos : 0 < disc := by
    dsimp only [disc]
    have : 4 * a / M2 < 1 := (div_lt_one hM2_pos).2 hM2
    linarith
  have hdisc_lt1 : disc < 1 := by
    dsimp only [disc]
    have : 0 < 4 * a / M2 := div_pos (by positivity) hM2_pos
    linarith
  set s := Real.sqrt disc
  have hs_pos : 0 < s := Real.sqrt_pos.2 hdisc_pos
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hdisc_pos.le hdisc_lt1
  set zm := (1 - s) / 2
  set zp := (1 + s) / 2
  have hzm_pos : 0 < zm := by dsimp only [zm]; linarith
  have hzm_half : zm < 1 / 2 := by dsimp only [zm]; linarith
  have hzp_half : 1 / 2 < zp := by dsimp only [zp]; linarith
  have hzp_lt1 : zp < 1 := by dsimp only [zp]; linarith
  have hvieta_sum : zm + zp = 1 := by dsimp only [zm, zp]; ring
  have hvieta_prod : M2 * (zm * zp) = a := by
    have hp : zm * zp = (1 - s ^ 2) / 4 := by dsimp only [zm, zp]; ring
    rw [hp, hs_sq]
    dsimp only [disc]
    field_simp [hM2_pos.ne']; ring
  have hquad_fac : ∀ z : ℝ, a + M2 * z ^ 2 - M2 * z = M2 * (z - zm) * (z - zp) := by
    intro z
    calc a + M2 * z ^ 2 - M2 * z
        = M2 * (zm * zp) + M2 * z ^ 2 - M2 * (zm + zp) * z := by rw [hvieta_prod, hvieta_sum]; ring
      _ = M2 * (z - zm) * (z - zp) := by ring
  have hden_zm : 0 < a + M2 * zm ^ 2 := by positivity
  have hden_zp : 0 < a + M2 * zp ^ 2 := by positivity
  refine ⟨hzm_pos, hzm_half, hzp_half, hzp_lt1, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff hden_zm.ne']
    have h0 := hquad_fac zm
    simp only [sub_self, mul_zero, zero_mul] at h0
    nlinarith
  · rw [div_eq_iff hden_zp.ne']
    have h0 := hquad_fac zp
    simp only [sub_self, mul_zero] at h0
    nlinarith
  · intro z hz hlt
    have hden : 0 < a + M2 * z ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    have hfac_pos : 0 < a + M2 * z ^ 2 - M2 * z := by
      rw [hquad_fac z]
      have h1 : z - zm < 0 := by linarith
      have h2 : z - zp < 0 := by linarith
      have h12 : 0 < (z - zm) * (z - zp) := mul_pos_of_neg_of_neg h1 h2
      have h123 : 0 < M2 * ((z - zm) * (z - zp)) := mul_pos hM2_pos h12
      linarith
    nlinarith [mul_pos hz hfac_pos]
  · intro z hgt hlt
    have hz : 0 < z := lt_trans hzm_pos hgt
    have hden : 0 < a + M2 * z ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden]
      have hfac_neg : a + M2 * z ^ 2 - M2 * z < 0 := by
        rw [hquad_fac z]
        have h1 : 0 < z - zm := by linarith
        have h2 : z - zp < 0 := by linarith
        have h12 : (z - zm) * (z - zp) < 0 := mul_neg_of_pos_of_neg h1 h2
        nlinarith
      nlinarith [mul_neg_of_pos_of_neg hz hfac_neg]
    · have hzp_fix : (M2 * zp ^ 2) / (a + M2 * zp ^ 2) = zp := by
        rw [div_eq_iff hden_zp.ne']
        have h0 := hquad_fac zp
        simp only [sub_self, mul_zero] at h0
        nlinarith
      rw [← hzp_fix, div_lt_div_iff₀ hden hden_zp]
      have hsq_lt : z ^ 2 < zp ^ 2 := sq_lt_sq.2 (by rw [abs_of_pos hz, abs_of_pos (lt_trans hz hlt)]; exact hlt)
      have hdiff_pos : 0 < M2 * zp ^ 2 * (a + M2 * z ^ 2) - M2 * z ^ 2 * (a + M2 * zp ^ 2) := by
        have hid : M2 * zp ^ 2 * (a + M2 * z ^ 2) - M2 * z ^ 2 * (a + M2 * zp ^ 2) =
            a * M2 * (zp ^ 2 - z ^ 2) := by ring
        rw [hid]
        exact mul_pos (mul_pos ha hM2_pos) (by linarith)
      linarith

/-- **R47_03 (Single Patient-Zero 1-Tick Global Extinction on Simplicial `k ≥ 2` Hypergraphs — Layer A).**
    On ANY simplicial contagion `OneLawHypergraph N` (`0 ≤ tau`, `u ≡ 0`) where every active incoming
    infection hyperedge requires at least `2` distinct infected peers (`2 ≤ e.factors.toFinset.card`),
    an arbitrary single-node patient-zero outbreak (`∀ j ≠ p0, z j = 0`, arbitrary `z p0 ∈ ℝ`) collapses
    to **exact `0.0` across ALL `N` nodes in 1 single tick**! -/
theorem r47_simplicial_single_patient_zero_one_tick_global_extinction
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (htau : 0 ≤ tau)
    (z : Fin N → ℝ) (p0 : Fin N)
    (hsimp : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → 2 ≤ e.factors.toFinset.card)
    (hsingle : ∀ j : Fin N, j ≠ p0 → z j = 0) :
    ∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z i = 0 := by
  intro i
  apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) z i rfl
  intro e he hs
  have hcard : ({p0} : Finset (Fin N)).card < e.factors.toFinset.card := by
    have hge := hsimp i e he hs
    simp only [Finset.card_singleton]
    omega
  have hnot_sub : ¬ (e.factors.toFinset ⊆ ({p0} : Finset (Fin N))) :=
    fun hsub => not_le_of_gt hcard (Finset.card_le_card hsub)
  obtain ⟨j, hj_mem, hj_ne⟩ := Finset.not_subset.1 hnot_sub
  exact ⟨j, List.mem_toFinset.1 hj_mem, hsingle j (by simpa using hj_ne)⟩

/-- **R47_04 (Critical Quarantine Pure-Shunt Budget Eradicates Active Simplicial Endemic Pandemic — Layer C).**
    Given an active simplicial endemic parameter `4 * a < M2` (`0 < a, 0 < z_Q`), broadcasting a pure
    denominator quarantine shunt `m_quar : ℕ` satisfies `M2 / 4 < a + m_quar * z_Q` **if and only if**
    `(M2 / 4 - a) / z_Q < m_quar`, and under that threshold `rho = √(M2 / (4 * (a + m_quar * z_Q))) < 1`
    contracts EVERY active pandemic prevalence `z ≥ 0` geometrically `(M2 * z^2) / (a + m_quar * z_Q + M2 * z^2) ≤ rho * z`! -/
theorem r47_critical_quarantine_shunt_budget_eradicates_endemic_outbreak_iff
    (a M2 z_Q : ℝ) (m_quar : ℕ) (z : ℝ)
    (ha : 0 < a) (hM2 : 4 * a < M2) (hzQ : 0 < z_Q) (hz : 0 ≤ z) :
    ((M2 / 4 - a) / z_Q < (m_quar : ℝ) ↔ M2 / 4 < a + (m_quar : ℝ) * z_Q) ∧
    ((M2 / 4 - a) / z_Q < (m_quar : ℝ) →
      let rho := Real.sqrt (M2 / (4 * (a + (m_quar : ℝ) * z_Q)))
      rho < 1 ∧
      (M2 * z ^ 2) / (a + (m_quar : ℝ) * z_Q + M2 * z ^ 2) ≤ rho * z) := by
  have hiff : (M2 / 4 - a) / z_Q < (m_quar : ℝ) ↔ M2 / 4 < a + (m_quar : ℝ) * z_Q := by
    rw [div_lt_iff₀ hzQ]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, fun hgt => ?_⟩
  dsimp only
  have hM2_pos : 0 < M2 := by linarith
  have hD_nn : 0 ≤ (m_quar : ℝ) * z_Q := mul_nonneg (Nat.cast_nonneg _) hzQ.le
  have hr39 := r39_excessive_longrange_shunt_flooding_global_extinction
    a ((m_quar : ℝ) * z_Q) M2 z ha hD_nn hM2_pos (hiff.1 hgt) hz
  exact ⟨hr39.1, hr39.2.1⟩

/-- **R47_05 (Quarantine Pure-Shunt All-Time Monotone Epidemic Suppression on `ol1Iter` — Layer A).**
    On any pure-excitatory contagion `OneLawHypergraph N` (`e.sign = .pos`, `0 ≤ g, 0 < gL, 0 ≤ tau`,
    `u ≥ 0, z0 ≥ 0`), adding arbitrary non-negative pure-denominator quarantine shunts `quar i`
    (`∀ e ∈ quar i, e.sign = .zero`) guarantees `0 ≤ ol1Iter G_quar ≤ ol1Iter G_raw` coordinate-wise
    across **EVERY node `i : Fin N` and EVERY time step `t ∈ ℕ`** (`0` paradoxical rebound!). -/
theorem r47_quarantine_shunt_all_time_monotone_trajectory_suppression
    {N : ℕ} (G_raw : OneLawHypergraph N) (quar : Fin N → List (OneLawTerm N))
    (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hexc : ∀ i : Fin N, ∀ e ∈ G_raw.incoming i, e.sign = TermSign.pos)
    (hquar : ∀ i : Fin N, ∀ e ∈ quar i, e.sign = TermSign.zero)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hu : ∀ t i, 0 ≤ u t i) (hz0 : ∀ i, 0 ≤ z0 i) :
    let G_quar : OneLawHypergraph N := ⟨fun i => quar i ++ G_raw.incoming i⟩
    ∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1Iter g gL tau G_quar u z0 t i ∧
      ol1Iter g gL tau G_quar u z0 t i ≤ ol1Iter g gL tau G_raw u z0 t i := by
  dsimp only
  set G_quar : OneLawHypergraph N := ⟨fun i => quar i ++ G_raw.incoming i⟩
  have hpos_quar : ∀ i : Fin N, ∀ e ∈ G_quar.incoming i, e.sign ≠ TermSign.neg := by
    intro i e he
    rcases List.mem_append.1 he with hq | hr
    · rw [hquar i e hq]; decide
    · rw [hexc i e hr]; decide
  have hshunt_drop : ∀ (ut w : Fin N → ℝ), (∀ j, 0 ≤ ut j) → (∀ j, 0 ≤ w j) → ∀ i : Fin N,
      0 ≤ ol1Step g gL tau G_quar ut w i ∧
      ol1Step g gL tau G_quar ut w i ≤ ol1Step g gL tau G_raw ut w i := by
    intro ut w hut hw i
    have hstep_nn := (Arche.Calculus.SteeringFoundations3.r12_compiled_positive_cone_nonneg_invariance
      G_quar g gL tau ut w hg hgL htau hut hw hpos_quar i).1
    have hS_eq : G_quar.signedSum w i = G_raw.signedSum w i := by
      unfold OneLawHypergraph.signedSum
      simp only [G_quar, List.map_append, List.sum_append]
      have h0 : ((quar i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd w).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
        rw [hquar i e he, show TermSign.zero.toReal = 0 from rfl]; ring
      rw [h0, zero_add]
    have hD_ge : G_raw.denomSum w i ≤ G_quar.denomSum w i := by
      unfold OneLawHypergraph.denomSum
      simp only [G_quar, List.map_append, List.sum_append]
      have hq_d : 0 ≤ ((quar i).map fun e => (e.mult : ℝ) * |e.evalProd w|).sum :=
        List.sum_nonneg (fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      linarith
    have hS_raw_nn : 0 ≤ G_raw.signedSum w i := by
      unfold OneLawHypergraph.signedSum
      refine List.sum_nonneg (fun x hx => ?_)
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      rw [hexc i e he, show TermSign.pos.toReal = 1 from rfl, one_mul]
      exact mul_nonneg (Nat.cast_nonneg _)
        (List.prod_nonneg (fun y hy => by rcases List.mem_map.1 hy with ⟨j, _, rfl⟩; exact hw j))
    have hnum_nn : 0 ≤ ut i + g * G_raw.signedSum w i := add_nonneg (hut i) (mul_nonneg hg hS_raw_nn)
    have hD_raw_nn : 0 ≤ G_raw.denomSum w i := denomSum_nonneg G_raw w i
    have hden_raw : 0 < gL + |ut i| + g * G_raw.denomSum w i := by
      have : 0 ≤ |ut i| := abs_nonneg _; positivity
    have hden_le : gL + |ut i| + g * G_raw.denomSum w i ≤ gL + |ut i| + g * G_quar.denomSum w i := by
      have : g * G_raw.denomSum w i ≤ g * G_quar.denomSum w i := mul_le_mul_of_nonneg_left hD_ge hg
      linarith
    have htarg_le : ol1Target g gL G_quar ut w i ≤ ol1Target g gL G_raw ut w i := by
      unfold ol1Target
      rw [hS_eq]
      exact div_le_div_of_nonneg_left hnum_nn hden_raw hden_le
    refine ⟨hstep_nn, ?_⟩
    unfold ol1Step shrinkTau
    split_ifs <;> linarith
  intro t
  induction t with
  | zero => intro i; exact ⟨hz0 i, le_rfl⟩
  | succ t ih =>
    set zq := ol1Iter g gL tau G_quar u z0 t
    set zr := ol1Iter g gL tau G_raw u z0 t
    have hzq_nn : ∀ j, 0 ≤ zq j := fun j => (ih j).1
    have hzq_le_zr : ∀ j, zq j ≤ zr j := fun j => (ih j).2
    intro i
    simp only [ol1Iter]
    obtain ⟨hnn_next, hdrop⟩ := hshunt_drop (u t) zq (hu t) hzq_nn i
    have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
      G_raw g gL tau hg hgL htau (u t) (u t) zq zr i (hexc i) (hu t i) le_rfl hzq_nn hzq_le_zr).2
    exact ⟨hnn_next, le_trans hdrop hmono⟩

/-- **R47_06 (Surgical Border-Quarantine Cordon Sanitaire: Zero Infection & Zero Economic Collateral — Layer A).**
    On `OneLawHypergraph N` (`0 ≤ tau`), suppose an uninfected region `SafeInf` (`u t v = 0, z0 v = 0`)
    has all active incoming contagion edges gated by `SafeInf` (including closed border latches `z0 border = 0`),
    while an unquarantined healthy economic subcircuit `Econ` inside the safe region depends only on `Econ`
    (`∀ e ∈ G_quar.incoming c, ∀ j ∈ e.factors, Econ j`, `G_quar.incoming c = G_base.incoming c`).
    Then across **ALL `t ∈ ℕ`**, `SafeInf` stays at **exact `0.0` infection** AND `Econ` runs with
    **exact `0.0` trajectory collateral** relative to unquarantined `G_base`! -/
theorem r47_surgical_cordon_sanitaire_zero_infection_and_zero_economic_collateral
    {N : ℕ} (G_quar G_base : OneLawHypergraph N) (SafeInf Econ : Fin N → Prop)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (hsafe_gated : ∀ v : Fin N, SafeInf v → ∀ e ∈ G_quar.incoming v, e.sign ≠ TermSign.zero →
      ∃ b ∈ e.factors, SafeInf b)
    (hecon_closed : ∀ c : Fin N, Econ c →
      G_quar.incoming c = G_base.incoming c ∧
      ∀ e ∈ G_base.incoming c, ∀ j ∈ e.factors, Econ j)
    (u : ℕ → Fin N → ℝ) (z0_quar z0_base : Fin N → ℝ)
    (hu_safe : ∀ (t : ℕ) (v : Fin N), SafeInf v → u t v = 0)
    (hz0_safe : ∀ v : Fin N, SafeInf v → z0_quar v = 0)
    (hz0_econ : ∀ c : Fin N, Econ c → z0_quar c = z0_base c) :
    ∀ t : ℕ,
      (∀ v : Fin N, SafeInf v → ol1Iter g gL tau G_quar u z0_quar t v = 0) ∧
      (∀ c : Fin N, Econ c →
        ol1Iter g gL tau G_quar u z0_quar t c = ol1Iter g gL tau G_base u z0_base t c) := by
  have hinf0 :=
    Theia.Steering.Part07.r30_apical_basal_reality_firewall_all_time_arbitrary_pfc_drive
      G_quar SafeInf g gL tau htau hsafe_gated u z0_quar hu_safe hz0_safe
  have hecon_eq : ∀ (t : ℕ) (c : Fin N), Econ c →
      ol1Iter g gL tau G_quar u z0_quar t c = ol1Iter g gL tau G_base u z0_base t c := by
    intro t
    induction t with
    | zero => exact hz0_econ
    | succ t ih =>
      intro c hc
      simp only [ol1Iter]
      set zq := ol1Iter g gL tau G_quar u z0_quar t
      set zb := ol1Iter g gL tau G_base u z0_base t
      obtain ⟨hinc_eq, hclosed⟩ := hecon_closed c hc
      have heval : ∀ e ∈ G_base.incoming c, e.evalProd zq = e.evalProd zb :=
        fun e he => e.evalProd_congr (fun j hj => ih j (hclosed e he j hj))
      have hS : G_quar.signedSum zq c = G_base.signedSum zb c := by
        unfold OneLawHypergraph.signedSum; rw [hinc_eq]; congr 1
        exact List.map_congr_left (fun e he => by rw [heval e he])
      have hD : G_quar.denomSum zq c = G_base.denomSum zb c := by
        unfold OneLawHypergraph.denomSum; rw [hinc_eq]; congr 1
        exact List.map_congr_left (fun e he => by rw [heval e he])
      unfold ol1Step ol1Target
      rw [hS, hD]
  exact fun t => ⟨hinf0 t, hecon_eq t⟩

end Theia.Steering.Part11
