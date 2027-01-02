module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

open Matrix Finset
open scoped Matrix.Norms.L2Operator

private theorem card_le_of_zero_block {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.det ≠ 0) (I J : Finset (Fin n)) (hz : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    I.card + J.card ≤ n := by
  rw [det_apply'] at ha
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero ha
  have hj : J.card ≤ Iᶜ.card := by
    refine card_le_card_of_injOn σ ?_ σ.injective.injOn
    intro j hj
    exact mem_compl.mpr fun hi =>
      prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hσ).2 j (mem_univ _) (hz _ hi _ hj)
  calc
    _ ≤ I.card + Iᶜ.card := by gcongr
    _ = n := by rw [card_add_card_compl, Fintype.card_fin]

private theorem inverse_sub_bound {n : ℕ} {A E : Matrix (Fin n) (Fin n) ℝ}
    (ha : IsUnit A) (he : ‖A⁻¹ * E‖ ≤ 1 / 2) :
    IsUnit (A - E).det ∧ ‖(A - E)⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
  have hd := A.isUnit_iff_isUnit_det.mp ha
  have hu : IsUnit (A - E).det := by
    have h := ha.mul (IsUnit.one_sub_of_norm_lt_one (he.trans_lt (by norm_num)))
    rwa [mul_sub, mul_one, A.mul_nonsing_inv_cancel_left E hd, isUnit_iff_isUnit_det] at h
  have heq := congrArg (A⁻¹ * ·) ((A - E).mul_nonsing_inv hu)
  rw [← Matrix.mul_assoc, mul_sub, A.nonsing_inv_mul hd, sub_mul, one_mul,
    mul_one, sub_eq_iff_eq_add] at heq
  have hnorm := (congrArg norm heq).le.trans (norm_add_le _ _)
  have hmul := (norm_mul_le (A⁻¹ * E) (A - E)⁻¹).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  exact ⟨hu, by linarith only [hnorm, hmul]⟩

theorem exists_correction {n : ℕ} {R : ℝ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hR : 4 ≤ R) (hn : (n : ℝ) ≤ R) (hm : IsUnit M) (hl : IsUnit L)
    (hmi : ‖M⁻¹‖ ≤ R) (hli : ‖L⁻¹‖ ≤ R) (hL : ‖L‖ ≤ R)
    (I J : Finset (Fin n)) (h : ∀ i ∈ I, ∀ j ∈ J, |(Mᵀ * L) i j| ≤ (R ^ 8)⁻¹) :
    I.card + J.card ≤ n ∧ ∃ P : Matrix (Fin n) (Fin n) ℝ, ‖P‖ ≤ R ^ 4 ∧
      (∀ i ∈ I, ∀ k, (Mᵀ * P) i k = (1 : Matrix (Fin n) (Fin n) ℝ) i k) ∧
      (∀ i, (∀ j ∉ J, L i j = 0) → ∀ k, P i k = 0) := by
  have hR₀ : 0 < R := by linarith
  let A := Mᵀ * L
  let E := Matrix.of fun i j => if i ∈ I ∧ j ∈ J then A i j else 0
  have ha : IsUnit A := (M.isUnit_transpose.mpr hm).mul hl
  have hai : ‖A⁻¹‖ ≤ R ^ 2 := by
    unfold A
    rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, sq]
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_mul hli hmi (norm_nonneg _) hR₀.le
  have hE : ‖E‖ ≤ R * (R ^ 8)⁻¹ := by
    refine (l2_opNorm_le_sqrt_card_mul_norm E).trans ?_
    rw [Fintype.card_fin, Real.sqrt_mul_self (by positivity)]
    refine mul_le_mul hn ((Matrix.norm_le_iff (by positivity)).mpr ?_)
      (open scoped Matrix.Norms.Elementwise in norm_nonneg _) hR₀.le
    intro i j
    simp only [E, of_apply, Real.norm_eq_abs]
    split
    · rename_i hij
      exact h i hij.1 j hij.2
    · rw [abs_zero]
      positivity
  have hsmall : ‖A⁻¹ * E‖ ≤ 1 / 2 := by
    calc
      _ ≤ ‖A⁻¹‖ * ‖E‖ := norm_mul_le _ _
      _ ≤ R ^ 2 * (R * (R ^ 8)⁻¹) := by gcongr
      _ = (R ^ 5)⁻¹ := by field_simp
      _ ≤ ((4 : ℝ) ^ 5)⁻¹ := by gcongr
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨hb, hbi⟩ := inverse_sub_bound ha hsmall
  let D := diagonal fun j => if j ∈ J then (0 : ℝ) else 1
  have hD : ‖D‖ ≤ 1 := by
    simp only [D, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    split <;> simp
  refine ⟨card_le_of_zero_block hb.ne_zero I J ?_, L * D * (A - E)⁻¹, ?_, ?_, ?_⟩
  · intro i hi j hj
    simp [E, hi, hj]
  · calc
      _ ≤ ‖L * D‖ * ‖(A - E)⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖L‖ * ‖D‖ * (2 * ‖A⁻¹‖) :=
        mul_le_mul (norm_mul_le _ _) hbi (norm_nonneg _) (by positivity)
      _ ≤ R * 1 * (R * R ^ 2) := by gcongr; linarith
      _ = R ^ 4 := by ring
  · intro i hi k
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (A - E).mul_nonsing_inv hb,
      Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J <;> simp [D, E, A, hi, hj]
  · intro i hi k
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ J
    · simp [D, hj]
    · simp [D, hi j hj]

end Optimlib.PairedPivot
