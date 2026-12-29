import Optimlib

set_option autoImplicit false

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples.NuclearNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem transpose_invariance (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :
    nuclearNorm ((frobeniusEquiv κ ι).symm A.adjoint) = nuclearNorm ((frobeniusEquiv ι κ).symm A) :=
  (thinSVD A).adjoint.nuclearNorm_symm_eq_sum.trans (thinSVD A).nuclearNorm_symm_eq_sum.symm

theorem empty_domain (X : EuclideanSpace ℝ (ι × Fin 0)) :
    nuclearNorm X = 0 ∧ ‖frobeniusEquiv ι (Fin 0) X‖ = 0 := by
  have hx : X = 0 := by ext i; exact i.2.elim0
  simp [hx]

theorem repeated_rectangular_norms (a : ℝ) :
    let u := EuclideanSpace.basisFun (Fin 3) ℝ
    let v := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := ∑ i : Fin 2, rankOne ℝ (u i.succ) (v i)
    let X := (frobeniusEquiv _ _).symm (a • A)
    nuclearNorm X = 2 * |a| ∧ ‖frobeniusEquiv _ _ X‖ = |a| := by
  intro u v A X
  let D : ThinSVD A (Fin 2) := ⟨u ∘ Fin.succ, v, fun _ => 1,
    u.orthonormal.comp Fin.succ (Fin.succ_injective _), v.orthonormal, fun _ => zero_lt_one,
    by simp [A]⟩
  have hn : ‖A‖ = 1 := by
    have hp : operatorPolar A = A := D.operatorPolar_eq_sum
    have h := A.le_opNorm (D.right 0)
    rw [D.apply_right, D.right_orthonormal.norm_eq_one, mul_one] at h
    change ‖(1 : ℝ) • D.left 0‖ ≤ _ at h
    rw [one_smul, D.left_orthonormal.norm_eq_one] at h
    exact le_antisymm (hp ▸ norm_operatorPolar_le_one A) h
  dsimp only [X]
  rw [ContinuousLinearEquiv.apply_symm_apply, norm_smul, hn, mul_one, Real.norm_eq_abs,
    map_smul, nuclearNorm_smul, D.nuclearNorm_symm_eq_sum]
  simp [D, mul_comm]

theorem orthogonal_invariance {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι')
    (V : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ') (X : EuclideanSpace ℝ (ι × κ)) :
    let Y := (frobeniusEquiv ι' κ').symm (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((frobeniusEquiv ι κ X).comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap))
    supportFunction {Z | ‖frobeniusEquiv ι' κ' Z‖ ≤ 1} Y =
      supportFunction {Z | ‖frobeniusEquiv ι κ Z‖ ≤ 1} X := by
  intro Y
  rw [supportFunction_opNorm_unitBall, supportFunction_opNorm_unitBall, nuclearNorm_rebase]

theorem attained_reverse_duality (Z : EuclideanSpace ℝ (ι × κ)) :
    ∃ X, nuclearNorm X ≤ 1 ∧ ⟪Z, X⟫ = ‖frobeniusEquiv ι κ Z‖ := by
  obtain ⟨X, hx, he⟩ := exists_inner_eq_dualNorm (dualNorm (VectorNorm.operator ι κ)) Z
  rw [dualNorm_dualNorm] at he
  exact ⟨X, (nuclearNorm_eq_dualNorm X).le.trans hx, he⟩

end Optimlib.Examples.NuclearNorm

#print axioms Optimlib.VectorNorm.operator
#print axioms Optimlib.VectorNorm.operator_apply
#print axioms Optimlib.nuclearNorm
#print axioms Optimlib.nuclearNorm_eq_sum_singularValues
#print axioms Optimlib.ThinSVD.inner_eq_sum
#print axioms Optimlib.ThinSVD.inner_operatorPolar_eq_sum
#print axioms Optimlib.nuclearNorm_eq_inner_operatorPolar
#print axioms Optimlib.ThinSVD.nuclearNorm_eq_sum
#print axioms Optimlib.ThinSVD.nuclearNorm_symm_eq_sum
#print axioms Optimlib.ThinSVD.inner_le_one
#print axioms Optimlib.inner_le_nuclearNorm
#print axioms Optimlib.nuclearNorm_eq_dualNorm
#print axioms Optimlib.supportFunction_opNorm_unitBall
#print axioms Optimlib.supportFunction_nuclearNorm_unitBall
#print axioms Optimlib.abs_inner_le_opNorm_mul_nuclearNorm
#print axioms Optimlib.opNorm_le_one_iff_inner_le_nuclearNorm
#print axioms Optimlib.nuclearNorm_nonneg
#print axioms Optimlib.nuclearNorm_zero
#print axioms Optimlib.nuclearNorm_eq_zero
#print axioms Optimlib.nuclearNorm_smul
#print axioms Optimlib.nuclearNorm_add_le
#print axioms Optimlib.convexOn_nuclearNorm
#print axioms Optimlib.continuous_nuclearNorm
#print axioms Optimlib.nuclearNorm_rebase
#print axioms Optimlib.Examples.NuclearNorm.transpose_invariance
#print axioms Optimlib.Examples.NuclearNorm.empty_domain
#print axioms Optimlib.Examples.NuclearNorm.repeated_rectangular_norms
#print axioms Optimlib.Examples.NuclearNorm.orthogonal_invariance
#print axioms Optimlib.Examples.NuclearNorm.attained_reverse_duality
