/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.TrustRegion

/-- The negative identity gives negative curvature in every nonzero direction.
The Cauchy point lies on the boundary and satisfies the decrease bound. -/
theorem negative_identity_boundary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H} {Δ : ℝ} (hg : g ≠ 0) (hΔ : 0 < Δ) :
    let B := -ContinuousLinearMap.id ℝ H
    let p := cauchyPoint B g Δ
    ‖p‖ = Δ ∧ ‖g‖ * min Δ ‖g‖ / 2 ≤ -quadraticObjective B (-g) p := by
  intro B p
  have hB : ‖B‖ ≤ 1 := by
    unfold B
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  refine ⟨norm_cauchyPoint_of_nonpos hg hΔ ?_, ?_⟩
  · change ⟪-NormedSpace.normalize g, NormedSpace.normalize g⟫ ≤ 0
    rw [inner_neg_left, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  · simpa only [div_one] using (cauchy_decrease hB zero_lt_one hg hΔ).2

/-- Positive curvature: a wide radius gives the unconstrained minimizer,
whereas a smaller radius truncates the ray. -/
theorem positive_curvature_truncation :
    let B := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    cauchyPoint B 1 3 = -(1 / 2) ∧ cauchyPoint B 1 (1 / 4) = -(1 / 4) ∧
      -quadraticObjective B (-1) (cauchyPoint B 1 3) = 1 / 4 := by
  intro B
  have he (x : ℝ) : B x = 2 * x := rfl
  norm_num [cauchyPoint, cauchyLength, NormedSpace.normalize, quadraticObjective,
    Real.inner_apply, he, min_def]

/-- The gradient used in both trials for the scalar half square. -/
theorem half_square_gradient (x : ℝ) : HasGradientAt (fun y : ℝ => y ^ 2 / 2) x x := by
  apply HasDerivAt.hasGradientAt'
  refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
  ring

/-- At radius three, the linear model predicts a decrease of three but the
objective increases. -/
theorem oversized_trial_rejected :
    let f := fun x : ℝ => x ^ 2 / 2
    let p := cauchyPoint 0 (gradient f 1) 3
    let predicted := -quadraticObjective 0 (-gradient f 1) p
    DifferentiableAt ℝ f 1 ∧ p = -3 ∧ predicted = 3 ∧ f 1 < f (1 + p) ∧
      ¬ TrustRegionAccepts (f 1 - f (1 + p)) predicted (1 / 2) := by
  intro f p predicted
  have hg : gradient f 1 = 1 := (half_square_gradient 1).gradient
  have hp : p = -3 := by norm_num [p, hg, cauchyPoint, cauchyLength, NormedSpace.normalize]
  have hq : predicted = 3 := by norm_num [predicted, hg, hp, quadraticObjective, Real.inner_apply]
  refine ⟨(half_square_gradient 1).differentiableAt, hp, hq, ?_⟩
  norm_num [TrustRegionAccepts, hp, hq, f]

/-- At radius one the ratio is exactly the threshold, so the step is accepted. -/
theorem unit_trial_accepted :
    let f := fun x : ℝ => x ^ 2 / 2
    let p := cauchyPoint 0 (gradient f 1) 1
    let predicted := -quadraticObjective 0 (-gradient f 1) p
    DifferentiableAt ℝ f 1 ∧ p = -1 ∧ predicted = 1 ∧ f 1 - f (1 + p) = 1 / 2 ∧
      TrustRegionAccepts (f 1 - f (1 + p)) predicted (1 / 2) := by
  intro f p predicted
  have hg : gradient f 1 = 1 := (half_square_gradient 1).gradient
  have hp : p = -1 := by norm_num [p, hg, cauchyPoint, cauchyLength, NormedSpace.normalize]
  have hq : predicted = 1 := by norm_num [predicted, hg, hp, quadraticObjective, Real.inner_apply]
  refine ⟨(half_square_gradient 1).differentiableAt, hp, hq, ?_⟩
  norm_num [TrustRegionAccepts, hp, hq, f]

/-- Even a nonzero step can predict zero decrease. No threshold permits using
this prediction in a ratio test. -/
theorem zero_prediction_invalid :
    let predicted := -quadraticObjective (ContinuousLinearMap.id ℝ ℝ) (-1) (-2)
    predicted = 0 ∧ ∀ actual η, ¬ TrustRegionAccepts actual predicted η := by
  intro predicted
  have hz : predicted = 0 := by norm_num [predicted, quadraticObjective, Real.inner_apply]
  exact ⟨hz, fun _ _ h => (ne_of_gt h.1) hz⟩

/-- Repeatedly dividing the initial radius three by three eventually accepts
all Cauchy trials. This combines feasibility, sufficient decrease and the ratio test. -/
theorem geometric_cauchy_trials :
    let f := fun x : ℝ => x ^ 2 / 2
    Differentiable ℝ f ∧ ∀ᶠ n : ℕ in atTop,
      let p := cauchyPoint 0 (gradient f 1) (3 * (1 / 3) ^ n)
      TrustRegionAccepts (f 1 - f (1 + p)) (-quadraticObjective 0 (-gradient f 1) p) (1 / 2) ∧
        f (1 + p) < f 1 := by
  intro f
  have hd : Differentiable ℝ f := fun x => (half_square_gradient x).differentiableAt
  have hg : gradient f = id := funext fun x => (half_square_gradient x).gradient
  have hL : LipschitzWith 1 (gradient f) := hg.symm ▸ LipschitzWith.id
  have hne : gradient f 1 ≠ 0 := by simp [hg]
  have hB : ‖(0 : ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
  have ha := eventually_accept_trustRegion (s := univ) (κ := 1) (η := 1 / 2) (Δ := 3)
    (β := 1 / 3) univ_mem (fun z _ => hd z) hL.lipschitzOnWith hne hB zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hd, ?_⟩
  filter_upwards [ha] with n hn
  have hΔ : 0 < (3 : ℝ) * (1 / 3) ^ n := by positivity
  obtain ⟨hp, hq⟩ := cauchy_decrease hB zero_lt_one hne hΔ
  exact hn _ hp (by rw [one_mul]; exact hq)

end Optimlib.Examples.TrustRegion

#print axioms Optimlib.cauchyLength
#print axioms Optimlib.cauchyPoint
#print axioms Optimlib.cauchyPoint_isMinOn
#print axioms Optimlib.norm_cauchyPoint_of_nonpos
#print axioms Optimlib.cauchy_decrease
#print axioms Optimlib.TrustRegionAccepts
#print axioms Optimlib.TrustRegionAccepts.decrease
#print axioms Optimlib.trustRegion_model_error
#print axioms Optimlib.eventually_accept_trustRegion
#print axioms Optimlib.Examples.TrustRegion.negative_identity_boundary
#print axioms Optimlib.Examples.TrustRegion.positive_curvature_truncation
#print axioms Optimlib.Examples.TrustRegion.half_square_gradient
#print axioms Optimlib.Examples.TrustRegion.oversized_trial_rejected
#print axioms Optimlib.Examples.TrustRegion.unit_trial_accepted
#print axioms Optimlib.Examples.TrustRegion.zero_prediction_invalid
#print axioms Optimlib.Examples.TrustRegion.geometric_cauchy_trials
