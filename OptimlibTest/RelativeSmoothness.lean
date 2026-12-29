import Optimlib

set_option autoImplicit false

open Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples.RelativeSmoothness

theorem quadratic_criteria {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} (hc : ConvexOn ℝ univ f) (df : Differentiable ℝ f)
    {L : ℝ≥0} (hL : 0 < L) (μ : ℝ) :
    let h := fun x : H => ‖x‖ ^ 2 / 2
    (ConvexOn ℝ univ (fun x => (L : ℝ) * h x - f x) ↔ LipschitzWith L (gradient f)) ∧
      (ConvexOn ℝ univ (fun x => f x - μ * h x) ↔ StrongConvexOn univ μ f) := by
  intro h
  have dh (x : H) : HasGradientAt h x x := by
    have he : halfSquaredDist (0 : H) = h := by ext; simp [halfSquaredDist, h]
    simpa only [he, sub_zero] using hasGradientAt_halfSquaredDist 0 x
  have hd : DifferentiableOn ℝ h univ := fun x _ => (dh x).differentiableAt.differentiableWithinAt
  have hg : gradient h = id := funext fun x => (dh x).gradient
  have hh : ConvexOn ℝ univ h := by
    rw [convexOn_iff_gradient_monotone isOpen_univ convex_univ hd, hg]
    exact fun _ _ _ _ => real_inner_self_nonneg
  rw [convexOn_sub_iff_relativeSmooth isOpen_univ hh hd df.differentiableOn,
    convexOn_sub_iff_relativeStrongConvex isOpen_univ hh hd df.differentiableOn, hg,
    lipschitzWith_gradient_iff_quadratic_upper hc df hL,
    strongConvexOn_iff_gradient_support isOpen_univ convex_univ df.differentiableOn]
  simp only [mem_univ, forall_const, h, bregman_quadratic]
  unfold bregman
  constructor <;> refine forall_congr' fun x => forall_congr' fun y => ?_ <;>
    constructor <;> intro hle <;> linarith only [hle]

theorem negLog_relative_not_lipschitz :
    let h := fun x : ℝ => -Real.log x
    (∀ x ∈ Ioi (0 : ℝ), negLog x = ↑(h x)) ∧ HasRelativeBoundsOn (Ioi 0) (Ioi 0) h h 1 1 ∧
      ∀ K : ℝ≥0, ¬ LipschitzOnWith K (gradient h) (Ioi 0) := by
  intro h
  have hc : ConvexOn ℝ (Ioi 0) h := strictConcaveOn_log_Ioi.concaveOn.neg
  have hd : DifferentiableOn ℝ h (Ioi 0) := fun x hx =>
    (Real.hasDerivAt_log (mem_Ioi.mp hx).ne').fun_neg.differentiableAt.differentiableWithinAt
  refine ⟨fun x hx => ite_eq_left (mem_Ioi.mp hx),
    HasRelativeBoundsOn.of_convexOn isOpen_Ioi hc hd hd zero_le_one le_rfl zero_lt_one ?_ ?_,
    fun K hK => ?_⟩
  · simpa only [one_mul, sub_self] using convexOn_const (0 : ℝ) hc.1
  · simpa only [one_mul, sub_self] using convexOn_const (0 : ℝ) hc.1
  let x := ((K : ℝ) + 2)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [K.coe_nonneg])
  have hl := hK.norm_sub_le (mem_Ioi.mpr hx) (mem_Ioi.mpr zero_lt_one)
  rw [gradient_negLog hx, gradient_negLog zero_lt_one, inv_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx1)] at hl
  have hub := hl.trans (mul_le_of_le_one_right K.coe_nonneg (by linarith only [hx]))
  rw [show x⁻¹ = (K : ℝ) + 2 by simp [x]] at hub
  linarith only [hub, neg_le_abs (-((K : ℝ) + 2) - -1)]

theorem interior_bound_does_not_cover_boundary :
    let f := fun x : ℝ => if 0 < x then (0 : ℝ) else 1
    let h := fun _ : ℝ => (0 : ℝ)
    HasRelativeBoundsOn (Ioi 0) (Ioi 0) f h 0 1 ∧
      ¬ HasRelativeBoundsOn (Ici 0) (Ioi 0) f h 0 1 := by
  intro f h
  have he (x : ℝ) (hx : 0 < x) : HasDerivAt f 0 x := by
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with y hy using
      ite_eq_left (mem_Ioi.mp hy)
  have dh (x : ℝ) : HasDerivAt h 0 x := hasDerivAt_const x _
  have hb (x : ℝ) (hx : 0 < x) (y : ℝ) :
      bregman f (gradient f) y x = f y ∧ bregman h (gradient h) y x = 0 := by
    simp [bregman, (he x hx).hasGradientAt'.gradient, (dh x).hasGradientAt'.gradient, h,
      show f x = 0 from ite_eq_left hx]
  constructor
  · refine ⟨Subset.rfl, convexOn_const 0 (convex_Ioi _), fun x _ => (dh x).differentiableAt,
      fun x hx => (he x hx).differentiableAt, le_rfl, zero_le_one, zero_lt_one, ?_, ?_⟩
    all_goals
      intro x hx y hy
      rw [(hb x hx y).1, (hb x hx y).2, show f y = 0 from ite_eq_left (mem_Ioi.mp hy), mul_zero]
  · intro hr
    have hu := hr.upper 1 (mem_Ioi.mpr zero_lt_one) 0 (mem_Ici.mpr le_rfl)
    rw [(hb 1 zero_lt_one 0).1, (hb 1 zero_lt_one 0).2] at hu
    norm_num [f] at hu

end Optimlib.Examples.RelativeSmoothness

#print axioms Optimlib.convexOn_sub_iff_relativeSmooth
#print axioms Optimlib.convexOn_sub_iff_relativeStrongConvex
#print axioms Optimlib.HasRelativeBoundsOn
#print axioms Optimlib.HasRelativeBoundsOn.of_convexOn
#print axioms Optimlib.Examples.RelativeSmoothness.quadratic_criteria
#print axioms Optimlib.Examples.RelativeSmoothness.negLog_relative_not_lipschitz
#print axioms Optimlib.Examples.RelativeSmoothness.interior_bound_does_not_cover_boundary
