module

public import Optimlib.Problem.QuadraticControl

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (Ω : Finset (ι × κ))

noncomputable def observationMask :
    EuclideanSpace ℝ (ι × κ) →L[ℝ] EuclideanSpace ℝ (ι × κ) := by
  classical
  refine LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 (fun i => if i ∈ Ω then X i else 0)
      map_add' := ?_
      map_smul' := ?_ }
  · intro X Y
    ext i
    by_cases hi : i ∈ Ω <;> simp [hi]
  · intro a X
    ext i
    by_cases hi : i ∈ Ω <;> simp [hi]

theorem observationMask_apply [DecidableEq ι] [DecidableEq κ]
    (X : EuclideanSpace ℝ (ι × κ)) (i : ι × κ) :
    observationMask Ω X i = if i ∈ Ω then X i else 0 := by
  by_cases hi : i ∈ Ω <;> simp [observationMask, hi]

theorem observationMask_idempotent (X : EuclideanSpace ℝ (ι × κ)) :
    observationMask Ω (observationMask Ω X) = observationMask Ω X := by
  classical
  ext i
  by_cases hi : i ∈ Ω <;> simp [observationMask_apply, hi]

theorem adjoint_observationMask : (observationMask Ω).adjoint = observationMask Ω := by
  classical
  refine ContinuousLinearMap.ext fun X => ext_inner_right ℝ fun Y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Ω <;> simp [observationMask_apply, hi]

theorem norm_observationMask_le_one : ‖observationMask Ω‖ ≤ 1 := by
  have h := (observationMask Ω).norm_adjoint_comp_self
  rw [adjoint_observationMask, show observationMask Ω ∘L observationMask Ω = observationMask Ω
    from ContinuousLinearMap.ext (observationMask_idempotent Ω)] at h
  nlinarith

theorem lipschitzWith_observationMask : LipschitzWith 1 (observationMask Ω) :=
  (observationMask Ω).lipschitzWith.weaken (norm_observationMask_le_one Ω)

theorem observationMask_empty (X : EuclideanSpace ℝ (ι × κ)) : observationMask ∅ X = 0 := by
  classical
  ext i
  simp [observationMask_apply]

theorem observationMask_univ (X : EuclideanSpace ℝ (ι × κ)) :
    observationMask Finset.univ X = X := by
  classical
  ext i
  simp [observationMask_apply]

variable (D : EuclideanSpace ℝ (ι × κ))

noncomputable def matrixCompletionSmooth (X : EuclideanSpace ℝ (ι × κ)) : ℝ :=
  ‖observationMask Ω (X - D)‖ ^ 2 / 2

theorem matrixCompletionSmooth_congr {D D' : EuclideanSpace ℝ (ι × κ)}
    (h : observationMask Ω D = observationMask Ω D') :
    matrixCompletionSmooth Ω D = matrixCompletionSmooth Ω D' := by
  funext X
  simp only [matrixCompletionSmooth, map_sub, h]

private theorem matrixCompletionSmooth_eq_tikhonov :
    matrixCompletionSmooth Ω D = tikhonov (observationMask Ω) (observationMask Ω D) 0 := by
  funext X
  simp [matrixCompletionSmooth, map_sub, tikhonov, quadraticTracking, halfSquaredDist]

theorem convexOn_matrixCompletionSmooth : ConvexOn ℝ Set.univ (matrixCompletionSmooth Ω D) := by
  rw [matrixCompletionSmooth_eq_tikhonov]
  exact strongConvexOn_zero.mp (strongConvexOn_tikhonov _ _ _)

theorem hasGradientAt_matrixCompletionSmooth (X : EuclideanSpace ℝ (ι × κ)) :
    HasGradientAt (matrixCompletionSmooth Ω D) (observationMask Ω (X - D)) X := by
  rw [matrixCompletionSmooth_eq_tikhonov, map_sub]
  simpa only [adjoint_observationMask, observationMask_idempotent, zero_smul, add_zero] using
    hasGradientAt_tikhonov (observationMask Ω) (observationMask Ω D) 0 X

theorem differentiable_matrixCompletionSmooth : Differentiable ℝ (matrixCompletionSmooth Ω D) :=
  fun X => (hasGradientAt_matrixCompletionSmooth Ω D X).differentiableAt

theorem gradient_matrixCompletionSmooth (X : EuclideanSpace ℝ (ι × κ)) :
    gradient (matrixCompletionSmooth Ω D) X = observationMask Ω (X - D) :=
  (hasGradientAt_matrixCompletionSmooth Ω D X).gradient

theorem lipschitzWith_gradient_matrixCompletionSmooth :
    LipschitzWith 1 (gradient (matrixCompletionSmooth Ω D)) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [gradient_matrixCompletionSmooth, gradient_matrixCompletionSmooth]
  simpa only [dist_sub_right] using (lipschitzWith_observationMask Ω).dist_le_mul (X - D) (Y - D)

end Optimlib
