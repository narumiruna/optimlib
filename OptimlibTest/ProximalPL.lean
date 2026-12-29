import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.ProximalPL

theorem smooth_case {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {f : H → ℝ} {t m μ : ℝ} (ht : 0 < t) :
    HasPL f m μ ↔ HasProximalPLOn f (fun _ => 0) t m μ univ :=
  (hasProximalPLOn_zero_iff ht).symm

local notation "F" => (fun _ : ℝ => (0 : ℝ))
local notation "G" => (fun x : ℝ => ((|x| : ℝ) : EReal))

theorem infeasible_not_sublevel :
    let g := convexIndicator ({0} : Set ℝ)
    compositeObjective F g 1 = ⊤ ∧ (1 : ℝ) ∉ compositeSublevel F g 0 := by
  simp [compositeObjective, compositeSublevel, effectiveDomain_convexIndicator]

theorem abs_step {x : ℝ} (hx : |x| ≤ 1) : proximalGradientStep F G 1 x = 0 := by
  rw [proximalGradientStep, (hasGradientAt_const x (0 : ℝ)).gradient, smul_zero, sub_zero,
    prox_abs one_pos, softThreshold, ite_eq_right (not_lt.mpr (abs_le.mp hx).1),
    ite_eq_right (not_lt.mpr (abs_le.mp hx).2)]

theorem abs_local_model : HasProximalPLOn F G 1 0 (1 / 2) (compositeSublevel F G 1) := by
  intro x hx _
  have h : |x| ≤ 1 := by simpa [compositeValue] using hx.2
  simp [proximalModelDecrease, proximalModel, compositeValue, abs_step h,
    (hasGradientAt_const x (0 : ℝ)).gradient, Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg x), sq_abs x]

theorem abs_no_local_same_point_bound {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    ∃ x ∈ compositeSublevel F G r, dist x 0 < r ∧
      ‖gradientMapping F G 1 x‖ ^ 2 < 2 * μ * (compositeValue F G x - compositeValue F G 0) := by
  let x := min 1 (min (r / 2) μ)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : |x| ≤ 1 := (abs_of_pos hx).trans_le (min_le_left _ _)
  have hxr : x < r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hxμ : x ≤ μ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, ⟨EReal.coe_ne_top _, by simpa [compositeValue, abs_of_pos hx] using hxr.le⟩,
    by simpa [Real.norm_eq_abs, abs_of_pos hx] using hxr, ?_⟩
  simp [gradientMapping, abs_step hx1, compositeValue, Real.norm_eq_abs, abs_of_pos hx]
  nlinarith only [mul_le_mul_of_nonneg_left hxμ hx.le, sq_pos_of_pos hx]

end Optimlib.Examples.ProximalPL

#print axioms Optimlib.compositeSublevel
#print axioms Optimlib.proximalModel
#print axioms Optimlib.proximalModelDecrease
#print axioms Optimlib.HasProximalPLOn
#print axioms Optimlib.exists_nearest_composite_minimizer
#print axioms Optimlib.compositeValue_le_proximalModel
#print axioms Optimlib.HasProximalPLOn.step_le
#print axioms Optimlib.proximalModel_proximalGradientStep_le
#print axioms Optimlib.norm_gradientMapping_sq_le_proximalModelDecrease
#print axioms Optimlib.proximalModelDecrease_zero
#print axioms Optimlib.hasProximalPLOn_zero_iff
#print axioms Optimlib.proximalGradientStep_mem_compositeSublevel
#print axioms Optimlib.proximalGradient_mem_compositeSublevel
#print axioms Optimlib.HasProximalPLOn.proximalGradient_gap_le
#print axioms Optimlib.Examples.ProximalPL.smooth_case
#print axioms Optimlib.Examples.ProximalPL.infeasible_not_sublevel
#print axioms Optimlib.Examples.ProximalPL.abs_step
#print axioms Optimlib.Examples.ProximalPL.abs_local_model
#print axioms Optimlib.Examples.ProximalPL.abs_no_local_same_point_bound
