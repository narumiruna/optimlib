import Optimlib

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem scaled_quadratic_cocoercivity_eq {L : ℝ≥0} (hL : 0 < L) (x y : H) :
    let f := fun z : H => (L : ℝ) / 2 * ‖z‖ ^ 2
    LipschitzWith L (gradient f) ∧
      f y = f x + ⟪gradient f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 ∧
      ‖gradient f x - gradient f y‖ ^ 2 = (L : ℝ) * ⟪gradient f x - gradient f y, x - y⟫ := by
  intro f
  have hc : StrongConvexOn univ (L : ℝ) f := by
    rw [strongConvexOn_iff_convex]
    simpa [f] using (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H)))
  have hf : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hc.mono L.coe_nonneg)
  have hg (z : H) : HasGradientAt f ((L : ℝ) • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul ((L : ℝ) / 2)).congr_fderiv ?_
    ext v
    simp [two_smul]
    ring
  have hd : Differentiable ℝ f := fun z => (hg z).differentiableAt
  have he (u v : H) : ‖gradient f u - gradient f v‖ ^ 2 =
      (L : ℝ) * ⟪gradient f u - gradient f v, u - v⟫ := by
    rw [(hg u).gradient, (hg v).gradient, ← smul_sub, norm_smul, Real.norm_of_nonneg L.coe_nonneg,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hl := (lipschitzWith_gradient_iff_cocoercive hf hd hL).mpr fun u v => (he u v).le
  exact ⟨hl, le_antisymm ((lipschitzWith_gradient_iff_quadratic_upper hf hd hL).mp hl x y)
    (add_inner_gradient_add_sq_le_of_strongConvexOn hc (mem_univ x) (mem_univ y) (hd x)), he x y⟩

theorem neg_square_lipschitz_not_cocoercive :
    let f := fun z : ℝ => -(z ^ 2)
    Differentiable ℝ f ∧ LipschitzWith 2 (gradient f) ∧ ¬ ConvexOn ℝ univ f ∧
      ¬ ∀ x y, ‖gradient f x - gradient f y‖ ^ 2 ≤ 2 * ⟪gradient f x - gradient f y, x - y⟫ := by
  intro f
  have hd : Differentiable ℝ f := fun x => (hasDerivAt_pow 2 x).fun_neg.differentiableAt
  have hg (x : ℝ) : gradient f x = -2 * x := by
    rw [gradient_eq_deriv', (hasDerivAt_pow 2 x).fun_neg.deriv]
    norm_num
  have hl : LipschitzWith 2 (gradient f) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    rw [hg, hg, ← mul_sub, norm_mul]
    norm_num
  have hbad : ¬ ∀ x y, ‖gradient f x - gradient f y‖ ^ 2 ≤
      2 * ⟪gradient f x - gradient f y, x - y⟫ := by
    intro h
    have := h 1 0
    norm_num [hg, Real.inner_apply] at this
  refine ⟨hd, hl, fun hc => hbad ?_, hbad⟩
  simpa using gradient_cocoercive_of_convexOn hc hd (by norm_num) hl

end Optimlib.Examples

#print axioms Optimlib.gradient_cocoercive_of_convexOn
#print axioms Optimlib.lipschitzWith_gradient_iff_cocoercive
#print axioms Optimlib.lipschitzWith_gradient_iff_quadratic_upper
#print axioms Optimlib.Examples.scaled_quadratic_cocoercivity_eq
#print axioms Optimlib.Examples.neg_square_lipschitz_not_cocoercive
