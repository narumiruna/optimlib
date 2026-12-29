module

public import Optimlib.Analysis.Frobenius
public import Optimlib.Convex.DualNorm
public import Optimlib.Convex.ThinSVD
import Mathlib.Analysis.Convex.Continuous

@[expose] public section

set_option autoImplicit false

open Module InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib

noncomputable def VectorNorm.operator (ι κ : Type*) [Fintype ι] [Fintype κ] :
    VectorNorm (EuclideanSpace ℝ (ι × κ)) where
  toSeminorm := (normSeminorm ℝ _).comp (frobeniusEquiv ι κ).toLinearEquiv.toLinearMap
  eq_zero_of_map_eq_zero' _ h := (frobeniusEquiv ι κ).map_eq_zero_iff.mp (norm_eq_zero.mp h)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X Z : EuclideanSpace ℝ (ι × κ)} {α : Type*} [Fintype α]

theorem VectorNorm.operator_apply (Z : EuclideanSpace ℝ (ι × κ)) :
    VectorNorm.operator ι κ Z = ‖frobeniusEquiv ι κ Z‖ := rfl

noncomputable def nuclearNorm (X : EuclideanSpace ℝ (ι × κ)) : ℝ :=
  let A := (frobeniusEquiv ι κ X).toLinearMap
  ∑ i : Fin (finrank ℝ A.range), A.singularValues i

theorem nuclearNorm_eq_sum_singularValues (X : EuclideanSpace ℝ (ι × κ)) :
    nuclearNorm X = (frobeniusEquiv ι κ X).toLinearMap.singularValues.sum (fun _ s => s) := by
  rw [Finsupp.sum, LinearMap.support_singularValues, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem ThinSVD.inner_eq_sum (D : ThinSVD (frobeniusEquiv ι κ X) α)
    (Z : EuclideanSpace ℝ (ι × κ)) :
    ⟪Z, X⟫ = ∑ i, D.value i * ⟪frobeniusEquiv ι κ Z (D.right i), D.left i⟫ := by
  conv_lhs => rw [← (frobeniusEquiv ι κ).symm_apply_apply X, D.expansion]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, frobenius_inner_rankOne]

theorem ThinSVD.inner_operatorPolar_eq_sum (D : ThinSVD (frobeniusEquiv ι κ X) α) :
    ⟪(frobeniusEquiv ι κ).symm (operatorPolar (frobeniusEquiv ι κ X)), X⟫ = ∑ i, D.value i := by
  rw [D.inner_eq_sum, ContinuousLinearEquiv.apply_symm_apply]
  simp only [D.operatorPolar_right, real_inner_self_eq_norm_sq, D.left_orthonormal.norm_eq_one,
    one_pow, mul_one]

theorem nuclearNorm_eq_inner_operatorPolar (X : EuclideanSpace ℝ (ι × κ)) :
    nuclearNorm X = ⟪(frobeniusEquiv ι κ).symm (operatorPolar (frobeniusEquiv ι κ X)), X⟫ :=
  (thinSVD (frobeniusEquiv ι κ X)).inner_operatorPolar_eq_sum.symm

theorem ThinSVD.nuclearNorm_eq_sum (D : ThinSVD (frobeniusEquiv ι κ X) α) :
    nuclearNorm X = ∑ i, D.value i :=
  (nuclearNorm_eq_inner_operatorPolar X).trans D.inner_operatorPolar_eq_sum

theorem ThinSVD.nuclearNorm_symm_eq_sum {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (D : ThinSVD A α) : nuclearNorm ((frobeniusEquiv ι κ).symm A) = ∑ i, D.value i := by
  generalize hx : (frobeniusEquiv ι κ).symm A = X
  have he := (frobeniusEquiv ι κ).symm_apply_eq.mp hx
  subst A
  exact D.nuclearNorm_eq_sum

theorem ThinSVD.inner_le_one (D : ThinSVD (frobeniusEquiv ι κ X) α)
    (hz : ‖frobeniusEquiv ι κ Z‖ ≤ 1) (i : α) :
    ⟪frobeniusEquiv ι κ Z (D.right i), D.left i⟫ ≤ 1 := by
  apply (le_abs_self _).trans
  apply (abs_real_inner_le_norm _ _).trans
  rw [D.left_orthonormal.norm_eq_one, mul_one]
  simpa only [D.right_orthonormal.norm_eq_one, mul_one] using
    (frobeniusEquiv ι κ Z).le_of_opNorm_le hz (D.right i)

theorem inner_le_nuclearNorm (hz : ‖frobeniusEquiv ι κ Z‖ ≤ 1) (X : EuclideanSpace ℝ (ι × κ)) :
    ⟪Z, X⟫ ≤ nuclearNorm X := by
  let D := thinSVD (frobeniusEquiv ι κ X)
  rw [D.inner_eq_sum, D.nuclearNorm_eq_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (D.pos i).le (D.inner_le_one hz i)

theorem nuclearNorm_eq_dualNorm (X : EuclideanSpace ℝ (ι × κ)) :
    nuclearNorm X = dualNorm (VectorNorm.operator ι κ) X := by
  apply le_antisymm
  · rw [nuclearNorm_eq_inner_operatorPolar, real_inner_comm]
    apply (dualNorm_le_iff _).mp le_rfl
    rw [VectorNorm.operator_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact norm_operatorPolar_le_one _
  · apply (dualNorm_le_iff _).mpr
    intro Z hz
    rw [real_inner_comm]
    exact inner_le_nuclearNorm hz X

theorem supportFunction_opNorm_unitBall (X : EuclideanSpace ℝ (ι × κ)) :
    supportFunction {Z | ‖frobeniusEquiv ι κ Z‖ ≤ 1} X = (nuclearNorm X : EReal) := by
  rw [nuclearNorm_eq_dualNorm]
  exact supportFunction_unitBall_eq_dualNorm (VectorNorm.operator ι κ) X

theorem supportFunction_nuclearNorm_unitBall (Z : EuclideanSpace ℝ (ι × κ)) :
    supportFunction {X | nuclearNorm X ≤ 1} Z = (‖frobeniusEquiv ι κ Z‖ : EReal) := by
  simp_rw [nuclearNorm_eq_dualNorm, supportFunction_unitBall_eq_dualNorm, dualNorm_dualNorm]
  rfl

theorem abs_inner_le_opNorm_mul_nuclearNorm (Z X : EuclideanSpace ℝ (ι × κ)) :
    |⟪Z, X⟫| ≤ ‖frobeniusEquiv ι κ Z‖ * nuclearNorm X := by
  rw [nuclearNorm_eq_dualNorm, real_inner_comm, mul_comm]
  exact abs_inner_le_dualNorm_mul (VectorNorm.operator ι κ) X Z

theorem opNorm_le_one_iff_inner_le_nuclearNorm :
    ‖frobeniusEquiv ι κ Z‖ ≤ 1 ↔ ∀ X, ⟪Z, X⟫ ≤ nuclearNorm X := by
  refine ⟨inner_le_nuclearNorm, fun h => ?_⟩
  rw [← VectorNorm.operator_apply, ← dualNorm_dualNorm (VectorNorm.operator ι κ), dualNorm_le_iff]
  exact fun X hx => (h X).trans ((nuclearNorm_eq_dualNorm X).le.trans hx)

theorem nuclearNorm_nonneg (X : EuclideanSpace ℝ (ι × κ)) : 0 ≤ nuclearNorm X := by
  rw [nuclearNorm_eq_dualNorm]
  exact apply_nonneg _ _

@[simp] theorem nuclearNorm_zero : nuclearNorm (0 : EuclideanSpace ℝ (ι × κ)) = 0 := by
  rw [nuclearNorm_eq_dualNorm, map_zero]

@[simp] theorem nuclearNorm_eq_zero : nuclearNorm X = 0 ↔ X = 0 := by
  rw [nuclearNorm_eq_dualNorm]
  exact ⟨fun h => (dualNorm (VectorNorm.operator ι κ)).eq_zero_of_map_eq_zero' _ h,
    fun h => h ▸ map_zero _⟩

theorem nuclearNorm_smul (t : ℝ) (X : EuclideanSpace ℝ (ι × κ)) :
    nuclearNorm (t • X) = |t| * nuclearNorm X := by
  rw [nuclearNorm_eq_dualNorm, map_smul_eq_mul, Real.norm_eq_abs, nuclearNorm_eq_dualNorm]

theorem nuclearNorm_add_le (X Y : EuclideanSpace ℝ (ι × κ)) :
    nuclearNorm (X + Y) ≤ nuclearNorm X + nuclearNorm Y := by
  simp only [nuclearNorm_eq_dualNorm]
  exact map_add_le_add _ _ _

theorem convexOn_nuclearNorm :
    ConvexOn ℝ Set.univ (nuclearNorm : EuclideanSpace ℝ (ι × κ) → ℝ) := by
  rw [show (nuclearNorm : EuclideanSpace ℝ (ι × κ) → ℝ) =
    ⇑(dualNorm (VectorNorm.operator ι κ)).toSeminorm from funext nuclearNorm_eq_dualNorm]
  exact Seminorm.convexOn _

theorem continuous_nuclearNorm :
    Continuous (nuclearNorm : EuclideanSpace ℝ (ι × κ) → ℝ) :=
  continuousOn_univ.mp (convexOn_nuclearNorm.continuousOn isOpen_univ)

theorem nuclearNorm_rebase {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι')
    (V : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ') (X : EuclideanSpace ℝ (ι × κ)) :
    nuclearNorm ((frobeniusEquiv ι' κ').symm (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((frobeniusEquiv ι κ X).comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap))) =
      nuclearNorm X := by
  let D := thinSVD (frobeniusEquiv ι κ X)
  exact (D.rebase U V).nuclearNorm_symm_eq_sum.trans D.nuclearNorm_eq_sum.symm

end Optimlib
