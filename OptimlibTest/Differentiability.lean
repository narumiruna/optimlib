import Optimlib

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Optimlib.Examples.Differentiability

private theorem square_convex : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) :=
  even_two.convexOn_pow

theorem square_subdiff (x : ℝ) :
    convexSubdiff (fun y : ℝ => ↑(y ^ 2 : ℝ)) x = {2 * x} := by
  apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton square_convex).mp
  simpa using (hasDerivAt_pow 2 x).hasGradientAt'

theorem square_gradient_from_support (x : ℝ) :
    HasGradientAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton square_convex).mpr
  refine eq_singleton_iff_unique_mem.mpr ⟨?_, fun u hu => ?_⟩
  · apply mem_convexSubdiff_coe_iff.mpr
    intro y
    rw [Real.inner_apply]
    nlinarith [sq_nonneg (y - x)]
  · have h := mem_convexSubdiff_coe_iff.mp hu (u / 2)
    rw [Real.inner_apply] at h
    nlinarith [sq_nonneg (u - 2 * x)]

theorem abs_not_singleton : ¬ ∃ u, convexSubdiff (fun x : ℝ => ↑|x|) 0 = {u} := by
  have h₀ : (0 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) 0 := by
    simp [mem_convexSubdiff_coe_iff, abs_nonneg]
  have h₁ : (1 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) 0 := by
    simp [mem_convexSubdiff_coe_iff, le_abs_self]
  rintro ⟨u, hu⟩
  rw [hu, mem_singleton_iff] at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)

theorem abs_not_differentiable : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  have h := differentiableAt_iff_convexSubdiff_eq_singleton (isProperFunction_coe _)
    (convex_realEpigraph_coe_iff.mpr hc) (x := 0) (by simp)
  simpa only [EReal.toReal_coe] using h.not.mpr abs_not_singleton

theorem abs_ae_differentiable :
    ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1), DifferentiableAt ℝ (fun y : ℝ => |y|) x :=
  ae_differentiableAt_of_convexOn isOpen_Ioo (convexOn_norm (convex_Ioo _ _))

theorem abs_gradient_not_continuous :
    ¬ ContinuousOn (gradient (fun x : ℝ => |x|)) (Ioo (-1) 1) := by
  intro h
  have ht : Tendsto (gradient (fun x : ℝ => |x|)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ := h.continuousAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num))
    simpa only [gradient_eq_zero_of_not_differentiableAt abs_not_differentiable] using
      h₀.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply zero_ne_one (tendsto_nhds_unique ht (b := 1) ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hd : HasGradientAt (fun y : ℝ => |y|) 1 x := by
    apply (hasDerivAt_id' x).hasGradientAt'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using abs_of_pos hy
  exact hd.gradient.symm

private theorem neg_log_convex : ConvexOn ℝ (Ioo 0 1) (-Real.log) :=
  strictConcaveOn_log_Ioi.concaveOn.neg.subset Ioo_subset_Ioi_self (convex_Ioo _ _)

theorem neg_log_continuous_gradient : ContinuousOn (gradient (-Real.log)) (Ioo 0 1) :=
  continuousOn_gradient_of_convexOn isOpen_Ioo neg_log_convex fun _ hx =>
    (Real.differentiableAt_log hx.1.ne').neg.differentiableWithinAt

theorem neg_log_ae_differentiable :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), DifferentiableAt ℝ (-Real.log) x :=
  ae_differentiableAt_of_convexOn isOpen_Ioo neg_log_convex

theorem neg_log_not_lipschitz (K : ℝ≥0) : ¬ LipschitzOnWith K (-Real.log) (Ioo 0 1) := by
  intro h
  have ht := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (Real.log (1 / 2) - K))
  obtain ⟨x, hx, hlog⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and ht).exists
  have hb := h.dist_le_mul x hx (1 / 2) (by norm_num)
  rw [Real.dist_eq, Real.dist_eq, Pi.neg_apply, Pi.neg_apply] at hb
  have hd : |x - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hle := (le_abs_self _).trans (hb.trans (mul_le_of_le_one_right K.coe_nonneg hd))
  linarith

end Optimlib.Examples.Differentiability

#print axioms Optimlib.hasGradientAt_iff_convexSubdiff_eq_singleton
#print axioms Optimlib.differentiableAt_iff_convexSubdiff_eq_singleton
#print axioms Optimlib.hasGradientAt_iff_convexSubdiff_coe_eq_singleton
#print axioms Optimlib.continuousOn_gradient_of_convexOn
#print axioms Optimlib.ae_differentiableAt_of_convexOn
#print axioms Optimlib.Examples.Differentiability.square_subdiff
#print axioms Optimlib.Examples.Differentiability.square_gradient_from_support
#print axioms Optimlib.Examples.Differentiability.abs_not_singleton
#print axioms Optimlib.Examples.Differentiability.abs_not_differentiable
#print axioms Optimlib.Examples.Differentiability.abs_ae_differentiable
#print axioms Optimlib.Examples.Differentiability.abs_gradient_not_continuous
#print axioms Optimlib.Examples.Differentiability.neg_log_continuous_gradient
#print axioms Optimlib.Examples.Differentiability.neg_log_ae_differentiable
#print axioms Optimlib.Examples.Differentiability.neg_log_not_lipschitz
