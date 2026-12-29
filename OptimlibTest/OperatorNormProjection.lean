import Optimlib

set_option autoImplicit false

open InnerProductSpace

namespace Optimlib.Examples.OperatorNormProjection

private abbrev H := EuclideanSpace ℝ (Fin 2 × Fin 2)

private noncomputable def diag (a b : ℝ) : H :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then ![a, b] p.1 else 0

private noncomputable def svd : ThinSVD (frobeniusEquiv (Fin 2) (Fin 2) (diag 3 1)) (Fin 2) where
  left := EuclideanSpace.basisFun (Fin 2) ℝ
  right := EuclideanSpace.basisFun (Fin 2) ℝ
  value := ![3, 1]
  left_orthonormal := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  right_orthonormal := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  pos := by intro i; fin_cases i <;> norm_num
  expansion := by
    ext x i
    fin_cases i <;>
      simp [frobeniusEquiv_apply, diag, Fin.sum_univ_two, rankOne_apply,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem clipping :
    metricProjection (operatorNormBall_nonempty (Fin 2) (Fin 2) (by norm_num : (0 : ℝ) ≤ 2))
      isClosed_operatorNormBall convex_operatorNormBall (diag 3 1) = diag 2 1 := by
  have hθ : (0 : ℝ) ≤ 2 := by norm_num
  rw [metricProjection_operatorNormBall hθ, svd.singularValueThreshold_eq hθ]
  apply (frobeniusEquiv (Fin 2) (Fin 2)).injective
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  ext x i
  fin_cases i <;>
    norm_num [svd, ThinSVD.threshold, Fin.sum_univ_two, frobeniusEquiv_apply, diag,
      rankOne_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  ring

theorem not_radial (c : ℝ) :
    c • diag 3 1 ∉ minimizers (fun Z => ‖Z - diag 3 1‖) (operatorNormBall (Fin 2) (Fin 2) 2) := by
  have hc : Convex ℝ (operatorNormBall (Fin 2) (Fin 2) 2) := convex_operatorNormBall
  have hn := operatorNormBall_nonempty (Fin 2) (Fin 2) (by norm_num : (0 : ℝ) ≤ 2)
  rw [mem_minimizers_norm_sub_iff _ hc,
    ← metricProjection_eq_iff hn isClosed_operatorNormBall hc, clipping]
  intro he
  have h₀ := congrArg (fun X : H => X (0, 0)) he
  have h₁ := congrArg (fun X : H => X (1, 1)) he
  norm_num [diag] at h₀ h₁
  linarith

theorem zero_radius {ι κ : Type*} [Fintype ι] [Fintype κ] (X : EuclideanSpace ℝ (ι × κ)) :
    metricProjection (operatorNormBall_nonempty ι κ (le_refl 0))
      isClosed_operatorNormBall convex_operatorNormBall X = 0 := by
  rw [metricProjection_operatorNormBall (le_refl 0), singularValueThreshold_zero, sub_self]

#print axioms operatorNormBall
#print axioms operatorNormBall_nonempty
#print axioms isClosed_operatorNormBall
#print axioms convex_operatorNormBall
#print axioms supportFunction_operatorNormBall
#print axioms fenchelConjugate_nuclearPenalty
#print axioms metricProjection_operatorNormBall
#print axioms clipping
#print axioms not_radial
#print axioms zero_radius

end Optimlib.Examples.OperatorNormProjection
