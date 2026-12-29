/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

private theorem lasso_abs_data :
    IsProperFunction (fun y : ℝ => (↑|y| : EReal)) ∧
    Convex ℝ (realEpigraph (fun y : ℝ => (↑|y| : EReal))) ∧
    LowerSemicontinuous (fun y : ℝ => (↑|y| : EReal)) := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_,
    (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous⟩
  simpa only [realEpigraph, Set.mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
    using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph

/-- Soft thresholding gives the unique minimizer of scalar Lasso with penalty `t`. -/
theorem lasso_minimizer_iff {t : ℝ} (ht : 0 < t) (z p : ℝ) :
    p ∈ minimizers (fun y => halfSquaredDist z y + t * |y|) Set.univ ↔
      p = softThreshold t z := by
  obtain ⟨hg, hc, hl⟩ := lasso_abs_data
  rw [← prox_abs ht, eq_comm, prox_eq_iff_isMinOn hg hc hl ht]
  simp only [mem_minimizers_iff, Set.mem_univ, true_and, isMinOn_univ_iff]
  refine forall_congr' fun y => ?_
  rw [proxObjective, proxObjective, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← mul_le_mul_iff_right₀ (b := |p| + _) ht, mul_add, mul_add, mul_inv_cancel_left₀ ht.ne',
    mul_inv_cancel_left₀ ht.ne', add_comm, add_comm (halfSquaredDist z y)]

/-- Dividing the Lasso objective by `t` leaves `|y|` as the backward term. One step
of length `t` reaches the solution from every starting point. -/
theorem lasso_proximalGradient_step {t : ℝ} (ht : 0 < t) (z a : ℝ) :
    prox (fun y : ℝ => (↑|y| : EReal)) t
        (a - t • gradient (fun y => halfSquaredDist z y / t) a) ∈
      minimizers (fun y => halfSquaredDist z y + t * |y|) Set.univ := by
  have hd := ((hasGradientAt_halfSquaredDist z a).hasDerivAt'.div_const t).hasGradientAt'
  rw [lasso_minimizer_iff ht, hd.gradient, smul_eq_mul, mul_div_cancel₀ _ ht.ne',
    sub_sub_cancel, prox_abs ht]

/-- For the absolute value alone, the proximal point estimate bounds the final
soft-thresholded iterate, not just the best iterate. -/
theorem softThreshold_last_gap {t : ℝ} (ht : 0 < t) {x : ℕ → ℝ}
    (hx : ∀ i, x (i + 1) = softThreshold t (x i)) {k : ℕ} (hk : 0 < k) :
    |x k| ≤ (x 0) ^ 2 / (2 * t * k) := by
  obtain ⟨hg, hc, hl⟩ := lasso_abs_data
  have hp : IsMinOn (fun y : ℝ => (↑|y| : EReal)) Set.univ 0 :=
    isMinOn_univ_iff.mpr fun _ => EReal.coe_le_coe (by simp)
  simpa [Real.norm_eq_abs] using proximalPoint_gap_le hg hc hl ht hp (x := x)
    (fun i => by rw [prox_abs ht, hx]) hk

/-- The real value at an infeasible comparison point cannot be used in the potential
bound: the indicator of `{0}` projects the starting point `1` to `0`. -/
theorem proximalGradient_infeasible_comparison :
    let g := convexIndicator ({0} : Set ℝ)
    let f := fun _ : ℝ => (0 : ℝ)
    let b := prox g 1 (1 - (1 : ℝ) • gradient f 1)
    (1 : ℝ) ∉ effectiveDomain g ∧
      ¬ compositeValue f g b - compositeValue f g 1 ≤ (‖(1 : ℝ) - 1‖ ^ 2 - ‖b - 1‖ ^ 2) / (2 * 1) := by
  intro g f b
  have hb : b = 0 := by
    apply (prox_convexIndicator_eq_iff (Set.singleton_nonempty _) isClosed_singleton
      (convex_singleton _) zero_lt_one _ _).mpr
    simp [mem_minimizers_iff, isMinOn_iff]
  rw [hb]
  norm_num [g, f, compositeValue, Real.norm_eq_abs]

/-- At twice the reciprocal smoothness constant the smooth step reflects `1` to `-1`;
the one-step potential bound against the minimizer fails. -/
theorem proximalGradient_large_step :
    let f := halfSquaredDist (0 : ℝ)
    let b := prox (fun _ : ℝ => 0) 2 (1 - (2 : ℝ) • gradient f 1)
    ¬ f b - f 0 ≤ (‖(1 : ℝ) - 0‖ ^ 2 - ‖b - 0‖ ^ 2) / (2 * 2) := by
  intro f b
  have hb : b = -1 := by
    unfold b f
    rw [prox_zero (by norm_num), (hasGradientAt_halfSquaredDist _ _).gradient]
    norm_num
  rw [hb]
  norm_num [f, halfSquaredDist, Real.norm_eq_abs]

end Optimlib.Examples

#print axioms Optimlib.compositeValue
#print axioms Optimlib.convexOn_compositeValue
#print axioms Optimlib.proximalGradient_step_le
#print axioms Optimlib.proximalGradient_mem
#print axioms Optimlib.proximalGradient_gap_le
#print axioms Optimlib.proximalPoint_step_le
#print axioms Optimlib.proximalPoint_gap_le
#print axioms Optimlib.isProperFunction_zero
#print axioms Optimlib.convex_realEpigraph_zero
#print axioms Optimlib.prox_zero
#print axioms Optimlib.gradientDescent_step_le
#print axioms Optimlib.gradientDescent_gap_le_of_mul_le_one
#print axioms Optimlib.Examples.lasso_minimizer_iff
#print axioms Optimlib.Examples.lasso_proximalGradient_step
#print axioms Optimlib.Examples.softThreshold_last_gap
#print axioms Optimlib.Examples.proximalGradient_infeasible_comparison
#print axioms Optimlib.Examples.proximalGradient_large_step
