module

public import Optimlib.Algorithm.MoreauEnvelope
public import Optimlib.Algorithm.SingularValueThresholding
public import Optimlib.Convex.SupportFunction
public import Optimlib.Variational.NaturalResidual

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

def operatorNormBall (ι κ : Type*) [Fintype ι] [Fintype κ] (θ : ℝ) :
    Set (EuclideanSpace ℝ (ι × κ)) :=
  {Z | ‖frobeniusEquiv ι κ Z‖ ≤ θ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {θ : ℝ}

variable (ι κ) in
theorem operatorNormBall_nonempty (hθ : 0 ≤ θ) : (operatorNormBall ι κ θ).Nonempty :=
  ⟨0, by simpa [operatorNormBall]⟩

theorem isClosed_operatorNormBall : IsClosed (operatorNormBall ι κ θ) :=
  isClosed_le (frobeniusEquiv ι κ).continuous.norm continuous_const

theorem convex_operatorNormBall : Convex ℝ (operatorNormBall ι κ θ) := by
  have hc := (VectorNorm.operator ι κ).toSeminorm.convexOn.convex_le θ
  simp only [Set.mem_univ, true_and] at hc
  exact hc

theorem supportFunction_operatorNormBall (hθ : 0 ≤ θ) (X : EuclideanSpace ℝ (ι × κ)) :
    supportFunction (operatorNormBall ι κ θ) X = ↑(θ * nuclearNorm X) := by
  refine le_antisymm (supportFunction_le_coe_iff.mpr fun Z hZ => ?_) ?_
  · exact (le_abs_self _).trans ((abs_inner_le_opNorm_mul_nuclearNorm Z X).trans
      (mul_le_mul_of_nonneg_right hZ (nuclearNorm_nonneg X)))
  · let Z := (frobeniusEquiv ι κ).symm (operatorPolar (frobeniusEquiv ι κ X))
    have hZ : θ • Z ∈ operatorNormBall ι κ θ := by
      change ‖frobeniusEquiv ι κ (θ • Z)‖ ≤ θ
      rw [map_smul, norm_smul, Real.norm_of_nonneg hθ, ContinuousLinearEquiv.apply_symm_apply]
      exact mul_le_of_le_one_right hθ (norm_operatorPolar_le_one _)
    have h := inner_le_supportFunction hZ X
    rw [real_inner_comm, real_inner_smul_left, ← nuclearNorm_eq_inner_operatorPolar] at h
    exact h

theorem fenchelConjugate_nuclearPenalty (hθ : 0 ≤ θ) :
    fenchelConjugate (nuclearPenalty θ) = convexIndicator (operatorNormBall ι κ θ) := by
  have he : nuclearPenalty θ = fenchelConjugate (convexIndicator (operatorNormBall ι κ θ)) := by
    rw [fenchelConjugate_convexIndicator]
    exact funext fun X => (supportFunction_operatorNormBall hθ X).symm
  rw [he]
  have hn : (operatorNormBall ι κ θ).Nonempty := operatorNormBall_nonempty ι κ hθ
  have hc : Convex ℝ (operatorNormBall ι κ θ) := convex_operatorNormBall
  refine fenchelMoreau (isProperFunction_convexIndicator_iff.mpr hn)
    (convex_realEpigraph_convexIndicator hc) ?_
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
  exact isClosed_operatorNormBall.prod isClosed_Ici

theorem metricProjection_operatorNormBall (hθ : 0 ≤ θ) (X : EuclideanSpace ℝ (ι × κ)) :
    metricProjection (operatorNormBall_nonempty ι κ hθ) isClosed_operatorNormBall
      convex_operatorNormBall X = X - singularValueThreshold θ X := by
  rcases hθ.eq_or_lt with rfl | hθ
  · rw [singularValueThreshold_zero, sub_self]
    have hm := metricProjection_mem (operatorNormBall_nonempty ι κ (le_refl 0))
      isClosed_operatorNormBall convex_operatorNormBall X
    exact (frobeniusEquiv ι κ).map_eq_zero_iff.mp (norm_eq_zero.mp (le_antisymm hm (norm_nonneg _)))
  have h := prox_add_smul_prox_fenchelConjugate (isProperFunction_nuclearPenalty ι κ θ)
    (convex_realEpigraph_nuclearPenalty ι κ hθ.le) (lowerSemicontinuous_nuclearPenalty ι κ θ)
    zero_lt_one X
  rw [fenchelConjugate_nuclearPenalty hθ.le, inv_one, one_smul, one_smul,
    prox_nuclearPenalty hθ zero_lt_one, one_mul] at h
  rw [metricProjection, ExistsUnique.choose_eq_iff,
    ← prox_convexIndicator_eq_iff (operatorNormBall_nonempty ι κ hθ.le)
      isClosed_operatorNormBall convex_operatorNormBall zero_lt_one]
  exact eq_sub_of_add_eq' h

end Optimlib
