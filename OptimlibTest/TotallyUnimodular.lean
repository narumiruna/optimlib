/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.TotallyUnimodular

open Matrix

theorem rectangular_selection (A : Matrix (Fin 2) (Fin 3) ℤ) (r : Fin 2 → Fin 2)
    (c : Fin 2 → Fin 3) :
    ((A.map (Int.castRingHom ℝ)).submatrix r c)ᵀ = (Aᵀ.submatrix c r).map (Int.castRingHom ℝ) ∧
      ((A.map (Int.castRingHom ℝ)).submatrix r c).det = ((A.submatrix r c).det : ℝ) :=
  ⟨rfl, ((Int.castRingHom ℝ).map_det_submatrix A r c).symm⟩

theorem empty_minor (A : Matrix (Fin 2) (Fin 3) ℤ) (r : Fin 0 → Fin 2) (c : Fin 0 → Fin 3) :
    (A.submatrix r c).det = 1 ∧ ((A.map (Int.castRingHom ℝ)).submatrix r c).det = 1 :=
  ⟨det_isEmpty, det_isEmpty⟩

theorem signed_box {m n : Type*} [DecidableEq n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) :
    let I : Matrix n n ℤ := 1
    (((A.fromRows (-A)).fromRows I).fromRows (-I)).IsTotallyUnimodular :=
  tu_fromRows_neg_one (tu_fromRows_neg hA).fromRows_one

theorem signed_rectangular_box :
    let A : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, -1; 0, 1, 0]
    let I : Matrix (Fin 3) (Fin 3) ℤ := 1
    (((A.fromRows (-A)).fromRows I).fromRows (-I)).IsTotallyUnimodular := by
  intro A I
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℤ).IsTotallyUnimodular :=
    (emptyRows_isTotallyUnimodular (0 : Matrix (Fin 0) (Fin 2) ℤ)).fromRows_one.submatrix
      Sum.inr id
  apply signed_box
  convert (tu_signedRows hI ![0, 1, 0] ![1, 1, -1]).transpose using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply]

theorem sign_matrix_det_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 1]
    A.det = 2 ∧ ¬ A.IsTotallyUnimodular := by
  intro A
  have hd : A.det = 2 := by norm_num [A, det_fin_two]
  refine ⟨hd, fun h => ?_⟩
  have ht := (isTotallyUnimodular_iff A).mp h 2 id id
  rw [submatrix_id_id, hd] at ht
  obtain ⟨s, hs⟩ := ht
  cases s <;> norm_num at hs

theorem unimodular_not_tu :
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 1, 1]
    D.det = -1 ∧ ¬ D.IsTotallyUnimodular ∧
      ∀ j, (D.map (Int.castRingHom ℝ))⁻¹ *ᵥ Pi.single j (1 : ℝ) ∈ Set.range integerPoint := by
  intro D
  have hd : D.det = -1 := by norm_num [D, det_fin_two]
  refine ⟨hd, ?_, (det_eq_one_or_neg_one_iff_inverse_columns (D := D) (by simp [hd])).mp (.inr hd)⟩
  intro h
  obtain ⟨s, hs⟩ := h.apply 0 1
  cases s <;> norm_num [D] at hs

theorem euclidean_inverse_columns {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℤ} (hD : D.det ≠ 0) :
    D.det = 1 ∨ D.det = -1 ↔ ∀ j : n,
      ((D.map (Int.castRingHom ℝ))⁻¹).toEuclideanLin (EuclideanSpace.single j 1) ∈
        Set.range (fun z : n → ℤ => WithLp.toLp 2 (integerPoint z)) := by
  rw [det_eq_one_or_neg_one_iff_inverse_columns hD]
  simp only [Set.mem_range, toEuclideanLin, toLpLin_apply, EuclideanSpace.single,
    PiLp.ofLp_single, (WithLp.toLp_injective 2).eq_iff]

theorem two_inverse_half :
    let D : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    let x := (D.map (Int.castRingHom ℝ))⁻¹ *ᵥ Pi.single 0 (1 : ℝ)
    x = ![1 / 2] ∧ x ∉ Set.range integerPoint := by
  intro D x
  have hd : D.det ≠ 0 := by norm_num [D, det_fin_one]
  have hu := isUnit_iff_ne_zero.mpr (det_intCast_ne_zero hd)
  constructor
  · apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hu)
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    funext i
    rw [Subsingleton.elim i 0, Pi.single_eq_same]
    norm_num [D, mulVec, dotProduct]
  · intro hx
    have h := det_eq_one_or_neg_one_iff_inverse_columns hd
    rw [Fin.forall_fin_one] at h
    have he := h.mpr hx
    norm_num [D, det_fin_one] at he

theorem singular_inverse_columns :
    let D : Matrix (Fin 1) (Fin 1) ℤ := 0
    D.det = 0 ∧
      ∀ j, (D.map (Int.castRingHom ℝ))⁻¹ *ᵥ Pi.single j (1 : ℝ) ∈ Set.range integerPoint := by
  intro D
  refine ⟨det_zero, fun j => ⟨0, ?_⟩⟩
  funext i
  simp [D, integerPoint]

end Optimlib.Examples.TotallyUnimodular

#print axioms Optimlib.tu_signedRows
#print axioms Optimlib.tu_fromRows_neg
#print axioms Optimlib.tu_fromRows_neg_one
#print axioms Optimlib.integerPoint_mulVec
#print axioms Optimlib.det_intCast_ne_zero
#print axioms Optimlib.integerPoint_of_unimodular
#print axioms Optimlib.det_eq_one_or_neg_one_iff_inverse_columns
#print axioms Optimlib.Examples.TotallyUnimodular.rectangular_selection
#print axioms Optimlib.Examples.TotallyUnimodular.empty_minor
#print axioms Optimlib.Examples.TotallyUnimodular.signed_box
#print axioms Optimlib.Examples.TotallyUnimodular.signed_rectangular_box
#print axioms Optimlib.Examples.TotallyUnimodular.sign_matrix_det_two
#print axioms Optimlib.Examples.TotallyUnimodular.unimodular_not_tu
#print axioms Optimlib.Examples.TotallyUnimodular.euclidean_inverse_columns
#print axioms Optimlib.Examples.TotallyUnimodular.two_inverse_half
#print axioms Optimlib.Examples.TotallyUnimodular.singular_inverse_columns
