import Mathlib
import Arche.Core
import Arche.Seeds.MasterSeedLaws
import Arche.Calculus.StructuralMorphology

/-!
# THEIA ↔ ARCHĒ Cross-Pillar Bridge: Blind Forest Tomography, Two-Push Impedance & Wrong-Medicine

Live §3 consumer-owned bridge (`Theia.Bridges.Arche.TomographyAndImpedance`) lifting verbatim
pure `Mathlib + Arche` theorems backing `THEIA`'s blind tomography, single-port two-push
impedance, and wrong-medicine backfire engines:
- `ftm01`, `ftm03`, `ftm04` from `ForestTomographyMatchingAndHodgeCurlDefectLaws.lean`
  *(cross-pillar `ftm02`/`ftm05`/`ftm06` remain in `ATLAS-CORE` / future `EconomicNetworks`
  bridge because their statements reference `modalScore` and `mahlerProd`)*.
- `csl140` (two-push ego-local impedance) and `csl144` (wrong-medicine iatrogenic backfire)
  from `CoordinatorSynthesisPart24Laws.lean`.
-/

set_option autoImplicit false

namespace Theia.Bridges.Arche.TomographyAndImpedance

open scoped BigOperators Matrix
open Arche.Core
open Arche.Seeds.MasterSeedLaws
open Arche.Calculus.StructuralMorphology

private lemma succAbove_one_comp_succAbove_zero (n : ℕ) :
    (Fin.succAbove (1 : Fin (n + 2))) ∘ (Fin.succAbove (0 : Fin (n + 1))) =
      Fin.succ ∘ Fin.succ := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succAbove]
  split_ifs with h
  · exfalso
    have hv : (k.succ.castSucc : ℕ) < (1 : Fin (n + 2)) := h
    simp at hv
  · simp

private lemma det_leaf_peel {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (w0 γ : ℝ) (hw0 : M 0 0 = w0) (h01 : M 0 1 = γ) (h10 : M 1 0 = γ)
    (hleaf : ∀ j : Fin n, M 0 j.succ.succ = 0 ∧ M j.succ.succ 0 = 0) :
    M.det = w0 * (M.submatrix Fin.succ Fin.succ).det -
      γ ^ 2 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      ∑ j : Fin n, (-1 : ℝ) ^ (j.succ.succ : ℕ) * M 0 j.succ.succ *
        (M.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hleaf j).1, mul_zero, zero_mul]
  rw [htail, add_zero]
  have hterm0 :
      (-1 : ℝ) ^ ((0 : Fin (n + 2)) : ℕ) * M 0 0 *
        (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      w0 * (M.submatrix Fin.succ Fin.succ).det := by
    simp only [Fin.val_zero, pow_zero, one_mul, hw0, Fin.succAbove_zero]
  have hterm1 :
      (-1 : ℝ) ^ ((0 : Fin (n + 1)).succ : ℕ) * M 0 (0 : Fin (n + 1)).succ *
        (M.submatrix Fin.succ (0 : Fin (n + 1)).succ.succAbove).det =
      -(γ ^ 2 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det) := by
    have h1eq : ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 1 := rfl
    rw [h1eq, Matrix.det_succ_column_zero (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove),
      Fin.sum_univ_succ]
    have h01' : (1 : Fin (n + 2)).succAbove 0 = 0 := by
      apply Fin.ext
      simp [Fin.succAbove]
    have hctail :
        ∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) *
          (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 *
          ((M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove
            Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.submatrix_apply, h01', (hleaf i).2, mul_zero, zero_mul]
    rw [hctail, add_zero]
    have hsub :
        (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix (0 : Fin (n + 1)).succAbove
          Fin.succ = M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Function.comp_apply]
      have hb : (1 : Fin (n + 2)).succAbove b.succ = b.succ.succ := by
        have hcomp := congrFun (succAbove_one_comp_succAbove_zero n) b
        simp only [Function.comp_apply, Fin.succAbove_zero] at hcomp
        exact hcomp
      rw [hb]
    rw [hsub]
    simp only [Matrix.submatrix_apply, h01', Fin.val_one, pow_one, Fin.val_zero, pow_zero,
      one_mul, neg_mul, h01]
    have hsucc0 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := rfl
    rw [hsucc0, h10]
    ring
  rw [hterm0, hterm1, ← sub_eq_add_neg]

private def starMatrix {n : ℕ} (w : Fin (n + 1) → ℝ) (γ : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b : Fin (n + 1) =>
    if h : a = b then w a
    else if ha : a = 0 then γ (b.pred (fun hb => h (ha.trans hb.symm)))
    else if _ : b = 0 then γ (a.pred ha)
    else (0 : ℝ)

private lemma det_starMatrix :
    ∀ (n : ℕ) (w : Fin (n + 1) → ℝ) (γ : Fin n → ℝ),
      (starMatrix w γ).det =
        w 0 * (∏ j : Fin n, w j.succ) -
          ∑ j : Fin n, (γ j) ^ 2 * (∏ k ∈ Finset.univ.erase j, w k.succ)
  | 0, w, γ => by
      simp [starMatrix]
  | n + 1, w, γ => by
      let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
      let M' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
        (starMatrix w γ).submatrix σ σ
      have hdet_eq : (starMatrix w γ).det = M'.det := by
        exact (Matrix.det_reindex_self σ (starMatrix w γ)).symm
      have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
      have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
      have hσss : ∀ j : Fin n, σ j.succ.succ = j.succ.succ := fun j =>
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
          intro h
          have hv := congrArg Fin.val h
          simp at hv)
      have h1ne0 : (1 : Fin (n + 2)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have hw0 : M' 0 0 = w 1 := by
        simp [M', starMatrix, hσ0]
      have h01 : M' 0 1 = γ 0 := by
        simp only [M', Matrix.submatrix_apply, hσ0, hσ1, starMatrix, Matrix.of_apply]
        simp [h1ne0]
      have h10 : M' 1 0 = γ 0 := by
        simp only [M', Matrix.submatrix_apply, hσ0, hσ1, starMatrix, Matrix.of_apply]
        simp [h1ne0.symm]
      have hleaf : ∀ j : Fin n, M' 0 j.succ.succ = 0 ∧ M' j.succ.succ 0 = 0 := by
        intro j
        have hne1 : (1 : Fin (n + 2)) ≠ j.succ.succ := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        have hne0 : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        constructor <;>
          simp [M', starMatrix, hσ0, hσss j, hne1, hne1.symm, hne0, h1ne0]
      let w' : Fin (n + 1) → ℝ := Fin.cons (w 0) (fun j => w j.succ.succ)
      let γ' : Fin n → ℝ := fun j => γ j.succ
      have hsub1 : M'.submatrix Fin.succ Fin.succ = starMatrix w' γ' := by
        ext a b
        refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
        · simp [M', starMatrix, w', hσ1]
        · have hj0 : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hjs0 : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
          simp [M', starMatrix, γ', hσ1, hσss j, hj0.symm, hjs0.symm]
        · have hi0 : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have his0 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
          simp [M', starMatrix, γ', hσ1, hσss i, hi0, his0]
        · by_cases hij : i = j
          · subst hij
            simp [M', starMatrix, w', hσss i]
          · have hss : i.succ.succ ≠ j.succ.succ := fun h =>
              hij (Fin.succ_injective _ (Fin.succ_injective _ h))
            have hi0 : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
            have hj0 : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
            have his : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
            have hjs : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
            simp [M', starMatrix, hσss i, hσss j, hss, hi0, hj0, his, hjs,
              show i.succ ≠ j.succ from fun h => hij (Fin.succ_injective _ h)]
      have hsub2 :
          M'.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
            Matrix.diagonal (fun j : Fin n => w j.succ.succ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [M', starMatrix, hσss i]
        · have hss : i.succ.succ ≠ j.succ.succ := fun h =>
            hij (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hi0 : i.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hj0 : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          simp [M', starMatrix, hσss i, hσss j, hss, hi0, hj0, hij]
      rw [hdet_eq, det_leaf_peel M' (w 1) (γ 0) hw0 h01 h10 hleaf,
        hsub1, det_starMatrix n w' γ', hsub2, Matrix.det_diagonal]
      have hw'0 : w' 0 = w 0 := rfl
      have hw's : ∀ j : Fin n, w' j.succ = w j.succ.succ := fun _ => rfl
      simp only [hw'0, hw's, γ']
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      have herase0 :
          ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), w k.succ =
            ∏ j : Fin n, w j.succ.succ := by
        have hmap : Finset.univ.erase (0 : Fin (n + 1)) =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk, true_and]
          constructor
          · intro hx
            exact ⟨x.pred hx, Fin.succ_pred x hx⟩
          · rintro ⟨j, rfl⟩
            exact Fin.succ_ne_zero j
        rw [hmap, Finset.prod_map]
        rfl
      have herase_succ :
          ∀ j : Fin n,
            ∏ k ∈ Finset.univ.erase j.succ, w k.succ =
              w 1 * ∏ k ∈ Finset.univ.erase j, w k.succ.succ := by
        intro j
        have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase j.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ 0⟩
        rw [← Finset.mul_prod_erase _ _ h0mem]
        congr 1
        have hmap :
            (Finset.univ.erase j.succ).erase (0 : Fin (n + 1)) =
              (Finset.univ.erase j).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hx0, hxjs⟩
            refine ⟨x.pred hx0, fun h => hxjs ?_, Fin.succ_pred x hx0⟩
            rw [← Fin.succ_pred x hx0, h]
          · rintro ⟨k, hkj, rfl⟩
            exact ⟨Fin.succ_ne_zero k, fun h => hkj (Fin.succ_injective _ h)⟩
        rw [hmap, Finset.prod_map]
        rfl
      rw [herase0]
      simp_rw [herase_succ]
      rw [mul_sub, Finset.mul_sum]
      have hsum_eq :
          ∑ j : Fin n, w 1 * ((γ j.succ) ^ 2 * ∏ k ∈ Finset.univ.erase j, w k.succ.succ) =
            ∑ j : Fin n, (γ j.succ) ^ 2 * (w 1 * ∏ k ∈ Finset.univ.erase j, w k.succ.succ) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      have hw1eq : w (Fin.succ 0) = w 1 := rfl
      rw [hsum_eq, hw1eq]
      ring

private lemma det_add_single_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) (i : Fin n) :
    (M + Matrix.single i i (1 : ℝ)).det = M.det * (1 + M⁻¹ i i) := by
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ => M⁻¹ r i
  let V : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ c => if c = i then 1 else 0
  have hUV : U * V = M⁻¹ * Matrix.single i i (1 : ℝ) := by
    ext r c
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.single]
    by_cases hci : c = i
    · subst hci
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [hkc.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    · simp only [hci, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm hci]
  have hfac : M + Matrix.single i i (1 : ℝ) = M * (1 + U * V) := by
    rw [mul_add, mul_one, hUV, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hU, one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm U V]
  congr 1
  rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, U, V, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma det_add_two_single_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    (M + Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)).det =
      M.det * ((1 + M⁻¹ i i) * (1 + M⁻¹ j j) - M⁻¹ i j * M⁻¹ j i) := by
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let U : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun r k => if k = 0 then M⁻¹ r i else M⁻¹ r j
  let V : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k c =>
    if k = 0 then (if c = i then 1 else 0) else (if c = j then 1 else 0)
  have hUV : U * V = M⁻¹ * (Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)) := by
    ext r c
    rw [Matrix.mul_add, Matrix.add_apply]
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Matrix.single]
    have hsi : ∑ x : Fin n, M⁻¹ r x * (if i = x ∧ i = c then (1 : ℝ) else 0) =
        M⁻¹ r i * (if c = i then 1 else 0) := by
      by_cases hci : c = i
      · subst hci
        rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hkc; simp [hkc.symm]
        · intro h; exact absurd (Finset.mem_univ c) h
      · simp only [hci, Ne.symm hci, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hsj : ∑ x : Fin n, M⁻¹ r x * (if j = x ∧ j = c then (1 : ℝ) else 0) =
        M⁻¹ r j * (if c = j then 1 else 0) := by
      by_cases hcj : c = j
      · subst hcj
        rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hkc; simp [hkc.symm]
        · intro h; exact absurd (Finset.mem_univ c) h
      · simp only [hcj, Ne.symm hcj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [hsi, hsj]
  have hfac :
      M + Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ) = M * (1 + U * V) := by
    rw [mul_add, mul_one, hUV, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hU, one_mul, add_assoc]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm U V]
  congr 1
  rw [Matrix.det_fin_two]
  have h00 : (V * U) 0 0 = M⁻¹ i i := by
    simp only [V, U, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h01 : (V * U) 0 1 = M⁻¹ i j := by
    simp only [V, U, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h10 : (V * U) 1 0 = M⁻¹ j i := by
    simp only [V, U, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h11 : (V * U) 1 1 = M⁻¹ j j := by
    simp only [V, U, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have _ := hij
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    zero_add, h00, h01, h10, h11]

private lemma m_matrix_nonneg_of_mulVec_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hrow : ∀ i, 0 < ∑ j : Fin n, B i j)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ (B *ᵥ x) i) :
    ∀ i, 0 ≤ x i := by
  intro k
  by_contra hneg
  push Not at hneg
  obtain ⟨i0, _, hi0min⟩ := Finset.exists_min_image Finset.univ x ⟨k, Finset.mem_univ k⟩
  have hi0neg : x i0 < 0 := lt_of_le_of_lt (hi0min k (Finset.mem_univ k)) hneg
  have hbx : 0 ≤ (B *ᵥ x) i0 := hx i0
  have hle : (B *ᵥ x) i0 ≤ (∑ j : Fin n, B i0 j) * x i0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hji : j = i0
    · subst hji; exact le_rfl
    · have hB : B i0 j ≤ 0 := hoff i0 j (Ne.symm hji)
      have hxj : x i0 ≤ x j := hi0min j (Finset.mem_univ j)
      nlinarith
  have hstrict : (∑ j : Fin n, B i0 j) * x i0 < 0 :=
    mul_neg_of_pos_of_neg (hrow i0) hi0neg
  linarith

/-- **`FTM_01` (Leaf-Peeled Forest Determinant = Heilmann–Lieb Matching Polynomial & Null-Width
`MSL_1` $H^1$ Firewall):**
For any `(n + 2) × (n + 2)` matrix `M` with leaf vertex `0` of diagonal width `w0` coupled solely
to vertex `1` with symmetric strength `γ`, proves:
1. Exact all-`n` leaf-peeling recursion `M.det = w0 * M_{del0}.det - γ^2 * M_{del01}.det`;
2. Null-width leaf firewall (`w0 = 0 → M.det = -γ^2 * M_{del01}.det`, independent of `M 1 1`);
3. `2 × 2` null-width base case `det ![![0, γ], ![γ, w2]] = -γ^2` for every `w2 : ℝ`;
4. Exact all-`n` star Heilmann–Lieb matching polynomial closed form;
5. `MasterSeedLaws.msl1_zero_factor_step_firewall` zero-factor step firewall. -/
theorem ftm01_leaf_peeled_forest_det_star_matching_and_msl1_firewall
    {n N : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (w0 γ w2 : ℝ) (hw0 : M 0 0 = w0) (h01 : M 0 1 = γ) (h10 : M 1 0 = γ)
    (hleaf : ∀ j : Fin n, M 0 j.succ.succ = 0 ∧ M j.succ.succ 0 = 0)
    (w_star : Fin (n + 1) → ℝ) (γ_star : Fin n → ℝ)
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N)
    (hu : u i = 0)
    (hgated : ∀ e ∈ G.incoming i, e.sign ≠ .zero → ∃ j ∈ e.factors, z j = 0) :
    M.det = w0 * (M.submatrix Fin.succ Fin.succ).det -
        γ ^ 2 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det ∧
      (w0 = 0 →
        M.det = -(γ ^ 2) * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det) ∧
      (Matrix.of ![![(0 : ℝ), γ], ![γ, w2]]).det = -(γ ^ 2) ∧
      (Matrix.of (fun a b : Fin (n + 1) =>
        if h : a = b then w_star a
        else if ha : a = 0 then γ_star (b.pred (fun hb => h (ha.trans hb.symm)))
        else if _ : b = 0 then γ_star (a.pred ha)
        else (0 : ℝ))).det =
        w_star 0 * (∏ j : Fin n, w_star j.succ) -
          ∑ j : Fin n, (γ_star j) ^ 2 * (∏ k ∈ Finset.univ.erase j, w_star k.succ) ∧
      (G.signedSum z i = 0 ∧ ol1Step g gL tau G u z i = 0) := by
  have hpeel := det_leaf_peel M w0 γ hw0 h01 h10 hleaf
  refine ⟨hpeel, ?_, ?_, ?_, ?_⟩
  · intro hz
    rw [hpeel, hz, zero_mul, zero_sub, neg_mul]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · exact det_starMatrix n w_star γ_star
  · exact msl1_zero_factor_step_firewall g gL tau htau G u z i hu hgated

/-! ## §3. `FTM_03`: All-`n` Sylvester Determinant Tomography & `3 × 3` Jacobi Complementary Minor -/

/-- **`FTM_03` (All-`n` Sylvester Determinant Tomography & `3 × 3` Symmetric Jacobi
Complementary-Minor Identity):**
For any invertible symmetric `n × n` matrix `M` (`M.det ≠ 0`, `Mᵀ = M`) and distinct indices
`i ≠ j`, proves that scalar determinant increments `L = det M`, `Li = det(M + E_{ii})`,
`Lj = det(M + E_{jj})`, `Lij = det(M + E_{ii} + E_{jj})` recover exact diagonal entries
`Li / L - 1 = M⁻¹ i i` and squared off-diagonal inverse entries
`(Li * Lj - L * Lij) / L^2 = (M⁻¹ i j)^2`, alongside the exact `3 × 3` symmetric Jacobi
adjugate complementary-minor identity. -/
theorem ftm03_sylvester_determinant_tomography_and_jacobi_complementary_minor
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdet : M.det ≠ 0) (hsym : M.transpose = M)
    (i j : Fin n) (hij : i ≠ j)
    (M3 : Matrix (Fin 3) (Fin 3) ℝ) (hsym3 : M3.transpose = M3) :
    let L := M.det
    let Li := (M + Matrix.single i i (1 : ℝ)).det
    let Lj := (M + Matrix.single j j (1 : ℝ)).det
    let Lij := (M + Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)).det
    Li / L - 1 = M⁻¹ i i ∧
      (Li * Lj - L * Lij) / L ^ 2 = (M⁻¹ i j) ^ 2 ∧
      (M3.adjugate 0 1) ^ 2 =
        (M3 1 1 * M3 2 2 - M3 1 2 * M3 2 1) * (M3 0 0 * M3 2 2 - M3 0 2 * M3 2 0) -
          M3.det * M3 2 2 := by
  intro L Li Lj Lij
  have hLi : Li = L * (1 + M⁻¹ i i) := det_add_single_eq M hdet i
  have hLj : Lj = L * (1 + M⁻¹ j j) := det_add_single_eq M hdet j
  have hLij : Lij = L * ((1 + M⁻¹ i i) * (1 + M⁻¹ j j) - M⁻¹ i j * M⁻¹ j i) :=
    det_add_two_single_eq M hdet i j hij
  have hinv_sym : M⁻¹ j i = M⁻¹ i j := by
    have ht : M⁻¹.transpose = M⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsym]
    exact congrFun (congrFun ht i) j
  have hLne : L ≠ 0 := hdet
  refine ⟨?_, ?_, ?_⟩
  · rw [hLi]
    field_simp [hLne]
    ring
  · rw [hLi, hLj, hLij, hinv_sym]
    field_simp [hLne]
    ring
  · have h10 : M3 1 0 = M3 0 1 := congrFun (congrFun hsym3 0) 1
    have h20 : M3 2 0 = M3 0 2 := congrFun (congrFun hsym3 0) 2
    have h21 : M3 2 1 = M3 1 2 := congrFun (congrFun hsym3 1) 2
    have hadj : M3.adjugate 0 1 = -(M3 0 1 * M3 2 2 - M3 0 2 * M3 2 1) := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]
      simp only [Matrix.updateRow_apply, Pi.single_apply, Fin.isValue]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h20' : (2 : Fin 3) ≠ 0 := by decide
      have h21' : (2 : Fin 3) ≠ 1 := by decide
      simp only [h01, h01.symm, h20', h21', ↓reduceIte]
      ring
    rw [hadj, Matrix.det_fin_three, h10, h20, h21]
    ring

/-! ## §4. `FTM_04`: Bipartite 2-Coloring Sign-Conjugation Positivity & Bipartition-Free Recovery -/

/-- **`FTM_04` (Bipartite 2-Coloring Sign-Conjugation M-Matrix Positivity & Bipartition-Free
Inverse Tomography):**
For every strictly diagonally dominant symmetric 2-colorable matrix `M` with nonnegative
off-diagonals and sign-diagonal `D = diagonal s`, proves that `B = D * M * D` is an invertible
Z-matrix/M-matrix with `0 ≤ B⁻¹ i j`, `C := (|M⁻¹ i j|) = B⁻¹`, and `C⁻¹ = B`, reconstructing
every diagonal width `M i i = C⁻¹ i i` and off-diagonal coupling `M i j = -(C⁻¹ i j)` (`i ≠ j`)
without knowledge of the 2-coloring `s`. -/
theorem ftm04_bipartite_sign_conjugation_m_matrix_positivity_and_bipartition_free_recovery
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hnn : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hbip : ∀ i j, i ≠ j → M i j ≠ 0 → s i * s j = -1)
    (hdd : ∀ i, ∑ j ∈ Finset.univ.erase i, M i j < M i i) :
    let D := Matrix.diagonal s
    let B := D * M * D
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => |M⁻¹ i j|)
    (∀ i, B i i = M i i) ∧
      (∀ i j, i ≠ j → B i j = -M i j ∧ B i j ≤ 0) ∧
      IsUnit B.det ∧
      IsUnit M.det ∧
      (∀ i j, 0 ≤ B⁻¹ i j ∧ 0 ≤ (D * M⁻¹ * D) i j) ∧
      C = B⁻¹ ∧
      C⁻¹ = B ∧
      (∀ i, C⁻¹ i i = M i i) ∧
      (∀ i j, i ≠ j → -(C⁻¹ i j) = M i j) := by
  intro D B C
  have hs_sq : ∀ i, s i * s i = 1 := fun i => by
    rcases hs i with h | h <;> rw [h] <;> norm_num
  have hs_abs : ∀ i, |s i| = 1 := fun i => by
    rcases hs i with h | h <;> rw [h] <;> norm_num
  have hDD : D * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [hs_sq i]
    · simp [hij]
  have hB_entry : ∀ i j, B i j = s i * M i j * s j := fun i j => by
    simp only [B, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hB_diag : ∀ i, B i i = M i i := fun i => by
    rw [hB_entry]
    calc s i * M i i * s i = (s i * s i) * M i i := by ring
      _ = M i i := by rw [hs_sq i, one_mul]
  have hB_off : ∀ i j, i ≠ j → B i j = -M i j ∧ B i j ≤ 0 := fun i j hij => by
    have hge : 0 ≤ M i j := hnn i j hij
    by_cases h0 : M i j = 0
    · rw [hB_entry, h0]
      simp
    · have hprod : s i * s j = -1 := hbip i j hij h0
      have heq : B i j = -M i j := by
        rw [hB_entry]
        calc s i * M i j * s j = (s i * s j) * M i j := by ring
          _ = -M i j := by rw [hprod]; ring
      exact ⟨heq, by linarith⟩
  have hrow : ∀ i, 0 < ∑ j : Fin n, B i j := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hB_diag i]
    have hsum :
        ∑ j ∈ Finset.univ.erase i, B i j = -(∑ j ∈ Finset.univ.erase i, M i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => (hB_off i j (Finset.ne_of_mem_erase hj).symm).1
    rw [hsum]
    linarith [hdd i]
  have hB_inj : ∀ x : Fin n → ℝ, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have hpos : ∀ i, 0 ≤ x i :=
      m_matrix_nonneg_of_mulVec_nonneg B (fun i j hij => (hB_off i j hij).2) hrow
        (fun i => by rw [hx]; rfl)
    have hneg : ∀ i, 0 ≤ (-x) i :=
      m_matrix_nonneg_of_mulVec_nonneg B (fun i j hij => (hB_off i j hij).2) hrow
        (fun i => by rw [Matrix.mulVec_neg, hx]; simp)
    funext i
    exact le_antisymm (neg_nonneg.mp (hneg i)) (hpos i)
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hB_inj v hv_zero)
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det_ne
  have hD_det_ne : D.det ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ).det := Matrix.det_one.symm
        _ = (D * D).det := by rw [hDD]
        _ = D.det * D.det := Matrix.det_mul D D
        _ = 0 := by rw [h0, zero_mul]
    norm_num at h1
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    apply hB_det_ne
    simp [B, Matrix.det_mul, h0]
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  have hMinv : M⁻¹ = D * B⁻¹ * D := by
    have hright : M * (D * B⁻¹ * D) = 1 := by
      have hM_eq : M = D * B * D := by
        calc M = 1 * M * 1 := by simp
          _ = (D * D) * M * (D * D) := by rw [hDD]
          _ = D * (D * M * D) * D := by simp only [Matrix.mul_assoc]
      calc M * (D * B⁻¹ * D)
          = (D * B * D) * (D * B⁻¹ * D) := by rw [hM_eq]
        _ = D * B * (D * D) * B⁻¹ * D := by simp only [Matrix.mul_assoc]
        _ = D * (B * B⁻¹) * D := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D * 1 * D := by rw [Matrix.mul_nonsing_inv B hB_unit]
        _ = D * D := by rw [Matrix.mul_one]
        _ = 1 := hDD
    exact Matrix.inv_eq_right_inv hright
  have hDMinvD : D * M⁻¹ * D = B⁻¹ := by
    calc D * M⁻¹ * D = D * (D * B⁻¹ * D) * D := by rw [hMinv]
      _ = (D * D) * B⁻¹ * (D * D) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [hDD, Matrix.one_mul, Matrix.mul_one]
  have hBinv_nonneg : ∀ i j, 0 ≤ B⁻¹ i j := by
    intro i j
    let x : Fin n → ℝ := fun r => B⁻¹ r j
    have hBx : ∀ r, 0 ≤ (B *ᵥ x) r := fun r => by
      have hmul : (B *ᵥ x) r = (B * B⁻¹) r j := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
      rw [hmul, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_apply]
      split_ifs <;> norm_num
    exact m_matrix_nonneg_of_mulVec_nonneg B (fun a b hab => (hB_off a b hab).2) hrow hBx i
  have hC_eq : C = B⁻¹ := by
    ext i j
    simp only [C, Matrix.of_apply]
    have hentry : M⁻¹ i j = s i * B⁻¹ i j * s j := by
      rw [hMinv]
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hentry, abs_mul, abs_mul, hs_abs i, hs_abs j, one_mul, mul_one,
      abs_of_nonneg (hBinv_nonneg i j)]
  have hCinv_eq : C⁻¹ = B := by
    rw [hC_eq]
    exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul B hB_unit)
  refine ⟨hB_diag, hB_off, hB_unit, hM_unit, ?_, hC_eq, hCinv_eq, ?_, ?_⟩
  · intro i j
    rw [hDMinvD]
    exact ⟨hBinv_nonneg i j, hBinv_nonneg i j⟩
  · intro i
    rw [hCinv_eq, hB_diag i]
  · intro i j hij
    rw [hCinv_eq, (hB_off i j hij).1, neg_neg]

/-! ## §5. `CSL_140` & `CSL_144`: Ego-Local Two-Push Impedance & Wrong-Medicine Backfire -/

/-- **`CSL_140` — Single-Seat Two-Push Ego-Local Impedance Tomography vs. Single-Read Gauge-Ray
Blindness & Reduced Farkas Perverse-Weight Lower Bound:**
At a single boundary port (`0` internal graph visibility) with `0 ≤ g`, `0 < gL`, `0 ≤ D`, `|S| ≤ D`:
(1) any single reading `(u₁, y₁)` is invariant along the 1-D internal ray `(S + y₁ Δ_ray, D + Δ_ray)`;
(2) any two distinct pushes `0 ≤ u₁ < u₂` satisfy `y₁ < y₂ < 1` and recover `(g * D, g * S)` at
    exact residual `0`;
(3) paired with self-contained reduced Farkas exclusion and balanced perverse-weight certification. -/
theorem csl140_single_seat_two_push_ego_impedance_exact_strain_recovery_vs_single_read_blindness
    (g gL S D u₁ u₂ Δ_ray : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hD : 0 ≤ D) (hSD : |S| ≤ D)
    (hu₁ : 0 ≤ u₁) (hu_lt : u₁ < u₂) (hΔ_ray : 0 ≤ Δ_ray)
    {I_f J_f : Type} [Fintype I_f] [Fintype J_f] (K_fk : ℕ)
    (G_fk : Matrix (Fin K_fk) (Fin K_fk) ℝ) (b_fk lam_fk : Fin K_fk → ℝ)
    (hpos_fk : ∀ k, 0 ≤ lam_fk k) (hker_fk : Matrix.vecMul lam_fk G_fk = 0)
    (hneg_fk : lam_fk ⬝ᵥ b_fk < 0)
    (col_pi : J_f → I_f → ℝ) (u_pi e_pi g_pi w_pi : I_f → ℝ)
    (he_pi : ∀ i, 0 ≤ e_pi i) (hbal_pi : ∀ j, ∑ i, w_pi i * col_pi j i = 0)
    (hg_pi : 0 < ∑ i, w_pi i * g_pi i)
    (hviol_pi : ∑ i, |w_pi i| * e_pi i < ∑ i, w_pi i * u_pi i) :
    let y₁ := (u₁ + g * S) / (gL + u₁ + g * D)
    let y₂ := (u₂ + g * S) / (gL + u₂ + g * D)
    y₁ < y₂ ∧ y₂ < 1 ∧
    (u₂ * (1 - y₂) - u₁ * (1 - y₁)) / (y₂ - y₁) - gL = g * D ∧
    y₁ * (gL + u₁ + g * D) - u₁ = g * S ∧
    (u₁ + g * (S + y₁ * Δ_ray)) / (gL + u₁ + g * (D + Δ_ray)) = y₁ ∧
    (¬ ∃ z : Fin K_fk → ℝ, ∀ k, 0 ≤ G_fk.mulVec z k + b_fk k) ∧
    ((¬ ∃ θ : J_f → ℝ, ∀ i, |u_pi i - ∑ j, θ j * col_pi j i| ≤ e_pi i) ∧
      ∀ b_pv : ℝ,
        (∃ θ : J_f → ℝ, ∀ i, |(u_pi i - b_pv * g_pi i) - ∑ j, θ j * col_pi j i| ≤ e_pi i) →
        ((∑ i, w_pi i * u_pi i) - ∑ i, |w_pi i| * e_pi i) / (∑ i, w_pi i * g_pi i) ≤ b_pv ∧
          0 < b_pv) := by
  dsimp only
  set y₁ := (u₁ + g * S) / (gL + u₁ + g * D)
  set y₂ := (u₂ + g * S) / (gL + u₂ + g * D)
  have hd₁ : 0 < gL + u₁ + g * D := by positivity
  have hd₂ : 0 < gL + u₂ + g * D := by linarith
  have hS_le : S ≤ D := (abs_le.mp hSD).2
  have hgS_le : g * S ≤ g * D := mul_le_mul_of_nonneg_left hS_le hg
  have hgap : 0 < gL + g * D - g * S := by linarith
  have hy₁_eq : y₁ * (gL + u₁ + g * D) = u₁ + g * S := div_mul_cancel₀ _ hd₁.ne'
  have hy₂_eq : y₂ * (gL + u₂ + g * D) = u₂ + g * S := div_mul_cancel₀ _ hd₂.ne'
  have hsub_mul : (y₂ - y₁) * ((gL + u₁ + g * D) * (gL + u₂ + g * D)) =
      (u₂ - u₁) * (gL + g * D - g * S) := by
    linear_combination (gL + u₁ + g * D) * hy₂_eq - (gL + u₂ + g * D) * hy₁_eq
  have hy_diff_pos : 0 < y₂ - y₁ := by
    have hprod_pos : 0 < (u₂ - u₁) * (gL + g * D - g * S) := mul_pos (by linarith) hgap
    rw [← hsub_mul] at hprod_pos
    exact pos_of_mul_pos_left hprod_pos (mul_pos hd₁ hd₂).le
  have hy₁_lt_y₂ : y₁ < y₂ := sub_pos.mp hy_diff_pos
  have hy₂_lt_one : y₂ < 1 := (div_lt_one hd₂).mpr (by linarith)
  have hlin_D : u₂ * (1 - y₂) - u₁ * (1 - y₁) = (y₂ - y₁) * (gL + g * D) := by
    linear_combination hy₁_eq - hy₂_eq
  have hrec_D : (u₂ * (1 - y₂) - u₁ * (1 - y₁)) / (y₂ - y₁) - gL = g * D := by
    rw [hlin_D, mul_div_cancel_left₀ _ hy_diff_pos.ne']
    ring
  have hrec_S : y₁ * (gL + u₁ + g * D) - u₁ = g * S := by linarith [hy₁_eq]
  have hd_ray : 0 < gL + u₁ + g * (D + Δ_ray) := by nlinarith
  have hray : (u₁ + g * (S + y₁ * Δ_ray)) / (gL + u₁ + g * (D + Δ_ray)) = y₁ :=
    (div_eq_iff hd_ray.ne').mpr (by linear_combination -hy₁_eq)
  have hfarkas : ¬ ∃ z : Fin K_fk → ℝ, ∀ k, 0 ≤ G_fk.mulVec z k + b_fk k := by
    rintro ⟨z, hz⟩
    have hsum_nn : 0 ≤ ∑ k : Fin K_fk, lam_fk k * (G_fk.mulVec z k + b_fk k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hpos_fk k) (hz k)
    have hsplit : ∑ k : Fin K_fk, lam_fk k * (G_fk.mulVec z k + b_fk k) =
        lam_fk ⬝ᵥ G_fk.mulVec z + lam_fk ⬝ᵥ b_fk := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    have hzero : lam_fk ⬝ᵥ G_fk.mulVec z = 0 := by
      rw [Matrix.dotProduct_mulVec, hker_fk, zero_dotProduct]
    linarith
  have hbal_bound : ∀ (v : I_f → ℝ) (θ : J_f → ℝ),
      (∀ i, |v i - ∑ j, θ j * col_pi j i| ≤ e_pi i) →
      ∑ i, w_pi i * v i ≤ ∑ i, |w_pi i| * e_pi i := by
    intro v θ hfit
    have hcancel : ∑ i, w_pi i * (∑ j, θ j * col_pi j i) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpull : ∑ i, w_pi i * (θ j * col_pi j i) = θ j * ∑ i, w_pi i * col_pi j i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, hbal_pi j, mul_zero]
    have hsub_eq : ∑ i, w_pi i * (v i - ∑ j, θ j * col_pi j i) =
        (∑ i, w_pi i * v i) - ∑ i, w_pi i * (∑ j, θ j * col_pi j i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have heq : ∑ i, w_pi i * v i = ∑ i, w_pi i * (v i - ∑ j, θ j * col_pi j i) := by
      linarith [hsub_eq, hcancel]
    rw [heq]
    calc ∑ i, w_pi i * (v i - ∑ j, θ j * col_pi j i)
        ≤ ∑ i, |w_pi i * (v i - ∑ j, θ j * col_pi j i)| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ = ∑ i, |w_pi i| * |v i - ∑ j, θ j * col_pi j i| := by simp only [abs_mul]
      _ ≤ ∑ i, |w_pi i| * e_pi i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfit i) (abs_nonneg _)
  have hpi_block :
      (¬ ∃ θ : J_f → ℝ, ∀ i, |u_pi i - ∑ j, θ j * col_pi j i| ≤ e_pi i) ∧
      ∀ b_pv : ℝ,
        (∃ θ : J_f → ℝ, ∀ i, |(u_pi i - b_pv * g_pi i) - ∑ j, θ j * col_pi j i| ≤ e_pi i) →
        ((∑ i, w_pi i * u_pi i) - ∑ i, |w_pi i| * e_pi i) / (∑ i, w_pi i * g_pi i) ≤ b_pv ∧
          0 < b_pv := by
    refine ⟨?_, ?_⟩
    · rintro ⟨θ, hfit⟩
      linarith [hbal_bound u_pi θ hfit, hviol_pi]
    · rintro b_pv ⟨θ, hfit⟩
      have hle := hbal_bound (fun i => u_pi i - b_pv * g_pi i) θ hfit
      have hlin : ∑ i, w_pi i * (u_pi i - b_pv * g_pi i) =
          (∑ i, w_pi i * u_pi i) - b_pv * ∑ i, w_pi i * g_pi i := by
        have h1 : ∑ i, w_pi i * (u_pi i - b_pv * g_pi i) =
            (∑ i, w_pi i * u_pi i) - ∑ i, w_pi i * (b_pv * g_pi i) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        have h2 : ∑ i, w_pi i * (b_pv * g_pi i) = b_pv * ∑ i, w_pi i * g_pi i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hmul : (∑ i, w_pi i * u_pi i) - ∑ i, |w_pi i| * e_pi i ≤ b_pv * ∑ i, w_pi i * g_pi i :=
        by linarith
      have hdiv : ((∑ i, w_pi i * u_pi i) - ∑ i, |w_pi i| * e_pi i) / (∑ i, w_pi i * g_pi i) ≤ b_pv :=
        (div_le_iff₀ hg_pi).mpr hmul
      have hq_pos : 0 < ((∑ i, w_pi i * u_pi i) - ∑ i, |w_pi i| * e_pi i) / (∑ i, w_pi i * g_pi i) :=
        div_pos (by linarith) hg_pi
      exact ⟨hdiv, lt_of_lt_of_le hq_pos hdiv⟩
  have _ := he_pi
  exact ⟨hy₁_lt_y₂, hy₂_lt_one, hrec_D, hrec_S, hray, hfarkas, hpi_block⟩

/-- **`CSL_144` — `k`-Way Parallel Redundancy vs. Hollowed Monopoly Single-Failure Unmasking &
Wrong-Medicine Iatrogenic Backfire Divergence:**
Proves that `k ≥ 2` parallel carriers of strength `M_tot / k` match a `1`-carrier monopoly `M_tot`
identically in peacetime (`k * (M_tot / k) = M_tot`), yet under `1` carrier loss a monopoly collapses
to `0` while `k ≥ 2` retains `≥ (g (M_tot / 2)) / (gL + g (M_tot / 2)) > 0`, unified with coercive-audit
and fast-stimulus iatrogenic backfire laws (`SM_12`, `SM_13`, `PI_03`). -/
theorem csl144_wrong_medicine_iatrogenic_divergence_and_redundancy_hollowing_shock_unmasking
    {k_red : ℕ} (hk_red : 2 ≤ k_red) (g gL M_tot : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hM_tot : 0 < M_tot)
    (g11 gL12 tau_sm : ℝ) (hg11 : g11 = 11 / 32) (hgL12 : gL12 = 1 / 2)
    (htau0 : 0 ≤ tau_sm) (htau1 : tau_sm ≤ 1 / 1000) :
    let m_rem := ((k_red - 1 : ℕ) : ℝ) * (M_tot / (k_red : ℝ))
    let G_c : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then
        [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 6, [2]⟩] else []⟩
    let u0_3 : Fin 3 → ℝ := fun _ => 0
    let z_wrong_coerc : Fin 3 → ℝ :=
      fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 2 else 4 / 5
    let z_matched_split : Fin 3 → ℝ :=
      fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 5 else 0
    let G_s : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u0_2 : Fin 2 → ℝ := fun _ => 0
    let u_restore : Fin 2 → ℝ := fun k => if k = 0 then 1 / 2 else 0
    let z_eroded : Fin 2 → ℝ := fun k => if k = 0 then 1 / 4 else 0
    let z_wrong_stim : Fin 2 → ℝ := fun k => if k = 0 then 1 / 4 else 4 / 5
    let z_calm : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 0
    let z_shock_hollow : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
    (k_red : ℝ) * (M_tot / (k_red : ℝ)) = M_tot ∧
    (g * 0) / (gL + g * 0) = 0 ∧
    0 < (g * (M_tot / 2)) / (gL + g * (M_tot / 2)) ∧
    (g * (M_tot / 2)) / (gL + g * (M_tot / 2)) ≤ (g * m_rem) / (gL + g * m_rem) ∧
    (ol1Step g11 gL12 tau_sm G_c u0_3 z_wrong_coerc 0 < 4 / 11 ∧
      1 / 2 < ol1Step g11 gL12 tau_sm G_c u0_3 z_matched_split 0) ∧
    (ol1Step g11 gL12 tau_sm G_s u0_2 z_wrong_stim 0 < ol1Step g11 gL12 tau_sm G_s u0_2 z_eroded 0 ∧
      1 / 2 < ol1Step g11 gL12 tau_sm G_s u_restore z_eroded 0) ∧
    (7 / 10 < ol1Step g11 gL12 tau_sm G_s u0_2 z_calm 0 ∧
      ol1Step g11 gL12 tau_sm G_s u0_2 z_shock_hollow 0 < 4 / 11) := by
  dsimp only
  set m_rem := ((k_red - 1 : ℕ) : ℝ) * (M_tot / (k_red : ℝ))
  have hk_pos : (0 : ℝ) < (k_red : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k_red : ℝ) := Nat.ofNat_le_cast.mpr hk_red
  have hsum_eq : (k_red : ℝ) * (M_tot / (k_red : ℝ)) = M_tot := mul_div_cancel₀ M_tot hk_pos.ne'
  have hm_ge : M_tot / 2 ≤ m_rem := by
    dsimp only [m_rem]
    rw [Nat.cast_sub (by omega : 1 ≤ k_red), Nat.cast_one]
    have hdiff : ((k_red : ℝ) - 1) * (M_tot / (k_red : ℝ)) - M_tot / 2 =
        M_tot * ((k_red : ℝ) - 2) / (2 * (k_red : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    have hnn : 0 ≤ M_tot * ((k_red : ℝ) - 2) / (2 * (k_red : ℝ)) :=
      div_nonneg (mul_nonneg hM_tot.le (by linarith)) (by positivity)
    linarith
  have hm_pos : 0 < m_rem := lt_of_lt_of_le (by positivity) hm_ge
  have hdiv_mono : (g * (M_tot / 2)) / (gL + g * (M_tot / 2)) ≤ (g * m_rem) / (gL + g * m_rem) := by
    have hd1 : 0 < gL + g * (M_tot / 2) := by positivity
    have hd2 : 0 < gL + g * m_rem := by positivity
    have hsub : (g * m_rem) / (gL + g * m_rem) - (g * (M_tot / 2)) / (gL + g * (M_tot / 2)) =
        g * gL * (m_rem - M_tot / 2) / ((gL + g * m_rem) * (gL + g * (M_tot / 2))) := by
      field_simp [hd1.ne', hd2.ne']; ring
    have hnn : 0 ≤ g * gL * (m_rem - M_tot / 2) / ((gL + g * m_rem) * (gL + g * (M_tot / 2))) :=
      div_nonneg (mul_nonneg (mul_nonneg hg.le hgL.le) (by linarith)) (mul_pos hd2 hd1).le
    linarith
  have hsm12 := sm_wrong_medicine_coercive_audit_collapses_open_community_vs_load_split
    g11 gL12 tau_sm hg11 hgL12 htau0 htau1
  have hsm13 := sm_wrong_medicine_fast_stimulus_accelerates_slow_stock_collapse_vs_restoration
    g11 gL12 tau_sm hg11 hgL12 htau0 htau1
  set G_s : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u0_2 : Fin 2 → ℝ := fun _ => 0
  set z_calm : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 0
  set z_shock_hollow : Fin 2 → ℝ := fun k => if k = 0 then 7 / 10 else 4 / 5
  have hT_calm : ol1Target g11 gL12 G_s u0_2 z_calm 0 = (539 : ℝ) / 739 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG0 : G_s.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] := by simp [G_s]
    rw [hG0]; simp [OneLawTerm.evalProd, TermSign.toReal, u0_2, z_calm, hg11, hgL12]; norm_num
  have hT_hol : ol1Target g11 gL12 G_s u0_2 z_shock_hollow 0 = (539 : ℝ) / 1619 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hG0 : G_s.incoming 0 = [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] := by simp [G_s]
    rw [hG0]; simp [OneLawTerm.evalProd, TermSign.toReal, u0_2, z_shock_hollow, hg11, hgL12]; norm_num
  have hcalm_gt : 7 / 10 < ol1Step g11 gL12 tau_sm G_s u0_2 z_calm 0 := by
    change 7 / 10 < shrinkTau tau_sm (ol1Target g11 gL12 G_s u0_2 z_calm 0)
    rw [hT_calm]; unfold shrinkTau; split_ifs <;> linarith
  have hhol_lt : ol1Step g11 gL12 tau_sm G_s u0_2 z_shock_hollow 0 < 4 / 11 := by
    change shrinkTau tau_sm (ol1Target g11 gL12 G_s u0_2 z_shock_hollow 0) < 4 / 11
    rw [hT_hol]; unfold shrinkTau; split_ifs <;> linarith
  exact ⟨hsum_eq, by simp, div_pos (by positivity) (by positivity), hdiv_mono,
    ⟨hsm12.2.1, hsm12.2.2⟩, ⟨hsm13.1, hsm13.2.2⟩, ⟨hcalm_gt, hhol_lt⟩⟩

end Theia.Bridges.Arche.TomographyAndImpedance
