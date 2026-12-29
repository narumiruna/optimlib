import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.LassoCoordinate

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def B : Plane →L[ℝ] ℝ := innerSL ℝ !₂[1, 2]

private noncomputable def w : Plane := !₂[5, -2]

private theorem B_apply (x : Plane) : B x = x 0 + 2 * x 1 := by
  norm_num [B, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply, mul_comm]

private theorem B_column (j : Fin 2) :
    B (EuclideanSpace.single j 1) = if j = 0 then 1 else 2 := by
  fin_cases j <;> norm_num [B_apply, EuclideanSpace.single, PiLp.single_apply]

private theorem B_adjoint (y : ℝ) (j : Fin 2) :
    B.adjoint y j = (if j = 0 then 1 else 2) * y := by
  simpa only [B_column, Real.inner_apply, EuclideanSpace.inner_single_left, map_one,
    one_mul] using B.adjoint_inner_right (EuclideanSpace.single j 1) y

theorem nonuniform_values (j : Fin 2) :
    lassoCoordinateValue B 3 1 w j = if j = 0 then 6 else -3 / 4 := by
  rw [lassoCoordinateValue_of_ne_zero B 3 w j (by rw [B_column]; split <;> norm_num)]
  fin_cases j <;> norm_num [B_column, B_apply, w, Real.inner_apply, Real.norm_eq_abs, softThreshold]

theorem nonuniform_exact (z : ℝ) :
    let x := lassoCoordinateStep B 3 1 w 1
    (IsMinOn (fun u => lassoObjective B 3 1 (blockReplace w 1 u)) univ z ↔ z = -3 / 4) ∧
      x = !₂[5, -3 / 4] ∧ B x - 3 = 1 / 2 ∧
      x = blockCoordinateStep (lassoSmooth B 3) (fun _ a => ↑(1 * |a|)) (1 / 4) w 1 := by
  intro x
  refine ⟨?_, PiLp.ext fun j => ?_, ?_, ?_⟩
  · rw [isMinOn_lassoCoordinate_iff B 3 w 1 zero_lt_one, nonuniform_values]
    norm_num
  · fin_cases j
    · norm_num [x, lassoCoordinateStep_apply_of_ne, w]
    · norm_num [x, nonuniform_values]
  · rw [lassoCoordinateStep_residual, lassoCoordinateStep_apply_same, nonuniform_values, B_column]
    norm_num [B_apply, w]
  · have h := lassoCoordinateStep_eq_blockCoordinateStep B 3 w 1 zero_lt_one
      (by norm_num [B_column])
    norm_num [B_column, Real.norm_eq_abs] at h
    simpa [x] using h

theorem nonuniform_common :
    let x := blockCoordinateStep (lassoSmooth B 3) (fun _ a => ↑(1 * |a|)) (1 / 5) w 1
    ‖B‖ ^ 2 * (1 / 5) ≤ 1 ∧ x 1 = -1 ∧
      ¬ IsMinOn (fun u => lassoObjective B 3 1 (blockReplace w 1 u)) univ (x 1) := by
  intro x
  have hx : x 1 = -1 := by
    unfold x
    rw [blockCoordinateStep_lasso B 3 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 5),
      blockReplace_apply_same, B_adjoint]
    norm_num [B_apply, w, softThreshold]
  refine ⟨?_, hx, ?_⟩
  · rw [B, innerSL_apply_norm]
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs]
  · rw [hx, (nonuniform_exact _).1]
    norm_num

theorem no_common_step :
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ j, lassoCoordinateStep B 3 1 w j =
      blockCoordinateStep (lassoSmooth B 3) (fun _ a => ↑(1 * |a|)) t w j := by
  rintro ⟨t, ht, h⟩
  have he (j : Fin 2) := congrArg (fun x : Plane => x j) (h j)
  simp only [lassoCoordinateStep_apply_same, nonuniform_values,
    blockCoordinateStep_lasso B 3 zero_lt_one ht, blockReplace_apply_same, B_adjoint] at he
  have h₀ := he 0
  norm_num [B_apply, w, softThreshold] at h₀
  have ht' : t = 1 := by split_ifs at h₀ <;> linarith
  have h₁ := he 1
  norm_num [ht', B_apply, w, softThreshold] at h₁

theorem zero_column (z : ℝ) :
    let A : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
    let x := lassoCoordinateStep A 3 1 w 1
    (IsMinOn (fun u => lassoObjective A 3 1 (blockReplace w 1 u)) univ z ↔ z = 0) ∧
      x = !₂[5, 0] ∧ A x - 3 = A w - 3 ∧
      x 1 ≠ softThreshold (1 / ‖A (EuclideanSpace.single 1 1)‖ ^ 2)
        (w 1 - ⟪A (EuclideanSpace.single 1 1), A w - 3⟫ / ‖A (EuclideanSpace.single 1 1)‖ ^ 2) := by
  intro A x
  have h : A (EuclideanSpace.single 1 1) = 0 := by
    change (EuclideanSpace.single 1 (1 : ℝ) : Plane) 0 = 0
    norm_num [EuclideanSpace.single, PiLp.single_apply]
  have hv := lassoCoordinateValue_of_eq_zero A 3 (r := 1) w 1 h
  refine ⟨?_, PiLp.ext fun j => ?_, ?_, ?_⟩
  · rw [isMinOn_lassoCoordinate_iff A 3 w 1 zero_lt_one, hv]
  · fin_cases j
    · norm_num [x, lassoCoordinateStep_apply_of_ne, w]
    · norm_num [x, hv]
  · rw [lassoCoordinateStep_residual, h, smul_zero, add_zero]
  · rw [lassoCoordinateStep_apply_same, hv, h]
    norm_num [w, softThreshold]

end Optimlib.Examples.LassoCoordinate

#print axioms Optimlib.lassoCoordinateValue
#print axioms Optimlib.lassoCoordinateStep
#print axioms Optimlib.lassoCoordinateStep_apply_same
#print axioms Optimlib.lassoCoordinateStep_apply_of_ne
#print axioms Optimlib.lassoCoordinateValue_of_eq_zero
#print axioms Optimlib.lassoCoordinateValue_of_ne_zero
#print axioms Optimlib.lasso_residual_blockReplace
#print axioms Optimlib.lassoCoordinateStep_residual
#print axioms Optimlib.isMinOn_lassoCoordinate_iff
#print axioms Optimlib.lassoCoordinateStep_eq_blockCoordinateStep
#print axioms Optimlib.Examples.LassoCoordinate.nonuniform_values
#print axioms Optimlib.Examples.LassoCoordinate.nonuniform_exact
#print axioms Optimlib.Examples.LassoCoordinate.nonuniform_common
#print axioms Optimlib.Examples.LassoCoordinate.no_common_step
#print axioms Optimlib.Examples.LassoCoordinate.zero_column
