/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The supporting affine function recovers the linear objective everywhere. -/
theorem linear_gradient_support_eq (ℓ : H →L[ℝ] ℝ) (x y : H) :
    ℓ x + ⟪gradient ℓ x, y - x⟫ = ℓ y := by
  have hc : ConvexOn ℝ univ ℓ := ℓ.toLinearMap.convexOn convex_univ
  refine le_antisymm (add_inner_gradient_le_of_convexOn hc (mem_univ _) (mem_univ _)
    ℓ.differentiableAt) ?_
  rw [inner_gradient_left, ℓ.hasFDerivAt.fderiv, map_sub]
  exact (add_sub_cancel _ _).ge

/-- The positive definite quadratic with Hessian `m I` attains the strong convexity bound. -/
theorem norm_sq_strong_support_eq {m : ℝ} (hm : 0 < m) (x y : H) :
    let f := fun z : H => m / 2 * ‖z‖ ^ 2
    (∀ z ≠ 0, 0 < f z) ∧ f x + ⟪gradient f x, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 = f y := by
  intro f
  have hc : StrongConvexOn univ m f := by
    rw [strongConvexOn_iff_convex]
    simpa [f] using (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H)))
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m / 2)
  refine ⟨fun z hz => mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hz) 2),
    le_antisymm (add_inner_gradient_add_sq_le_of_strongConvexOn hc (mem_univ _)
      (mem_univ _) hd.differentiableAt) ?_⟩
  rw [inner_gradient_left, hd.fderiv]
  simp [f, two_smul, inner_sub_right, norm_sub_sq_real, real_inner_comm x y]
  exact le_of_eq (by ring)

/-- The derivative of `L x² / 2` is multiplication by `L`, with Lipschitz constant `L`. -/
theorem scalar_quadratic_gradient (L : ℝ≥0) :
    let f := fun z : ℝ => (L : ℝ) * z ^ 2 / 2
    (∀ z, HasGradientAt f ((L : ℝ) * z) z) ∧ LipschitzWith L (gradient f) := by
  intro f
  have hd (z : ℝ) : HasGradientAt f ((L : ℝ) * z) z := by
    apply HasDerivAt.hasGradientAt'
    refine ((((hasDerivAt_id' z).fun_pow 2).const_mul (L : ℝ)).div_const 2).congr_deriv ?_
    ring
  refine ⟨hd, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [(hd x).gradient, (hd y).gradient, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
    Real.norm_of_nonneg L.coe_nonneg]

/-- Every segment attains the upper bound, including nontrivial segments with `L > 0`. -/
theorem scalar_quadratic_descent_eq (L : ℝ≥0) (x y : ℝ) :
    let f := fun z : ℝ => (L : ℝ) * z ^ 2 / 2
    f y = f x + ⟪gradient f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  intro f
  obtain ⟨hd, hL⟩ := scalar_quadratic_gradient L
  refine le_antisymm (descent_lemma (fun z _ => (hd z).differentiableAt)
    hL.lipschitzOnWith) ?_
  rw [(hd x).gradient, Real.inner_apply, Real.norm_eq_abs, sq_abs]
  unfold f
  exact le_of_eq (by ring)

/-- Replacing `L / 2` by any smaller coefficient fails already from `0` to `1`. -/
theorem scalar_quadratic_not_smaller {L : ℝ≥0} {c : ℝ} (hc : c < (L : ℝ) / 2) :
    let f := fun z : ℝ => (L : ℝ) * z ^ 2 / 2
    ¬ f 1 ≤ f 0 + ⟪gradient f 0, 1 - 0⟫ + c * ‖(1 : ℝ) - 0‖ ^ 2 := by
  intro f
  refine not_le.mpr (lt_of_lt_of_eq ?_ (scalar_quadratic_descent_eq L 0 1).symm)
  simpa [f] using hc

/-- The general step bound is exact for the scalar quadratic at every step size. -/
theorem scalar_quadratic_step_eq (L : ℝ≥0) (x t : ℝ) :
    let f := fun z : ℝ => (L : ℝ) * z ^ 2 / 2
    f (x - t • gradient f x) = f x - t * (1 - (L : ℝ) * t / 2) * ‖gradient f x‖ ^ 2 := by
  intro f
  obtain ⟨hd, hL⟩ := scalar_quadratic_gradient L
  refine le_antisymm (gradient_step_le (fun z _ => (hd z).differentiableAt)
    hL.lipschitzOnWith) ?_
  rw [(hd x).gradient, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  unfold f
  exact le_of_eq (by ring)

/-- At `2 / L` any nonzero start produces a two-cycle with no objective decrease. -/
theorem scalar_quadratic_critical_step {L : ℝ≥0} (hL : 0 < L) {x : ℝ} (hx : x ≠ 0) :
    let f := fun z : ℝ => (L : ℝ) * z ^ 2 / 2
    let step := fun z : ℝ => z - (2 / (L : ℝ)) • gradient f z
    step x = -x ∧ step x ≠ x ∧ step (step x) = x ∧ ¬ f (step x) < f x := by
  intro f step
  have hpos := NNReal.coe_pos.mpr hL
  have hs (z : ℝ) : step z = -z := by
    unfold step
    rw [((scalar_quadratic_gradient L).1 z).gradient, smul_eq_mul]
    field_simp
    ring
  rw [hs, hs, neg_neg]
  simp [f]
  exact fun h => hx (by linarith)

end Optimlib.Examples

#print axioms Optimlib.add_fderiv_le_of_convexOn
#print axioms Optimlib.add_inner_gradient_le_of_convexOn
#print axioms Optimlib.add_inner_gradient_add_sq_le_of_strongConvexOn
#print axioms Optimlib.descent_lemma
#print axioms Optimlib.gradient_step_le
#print axioms Optimlib.Examples.linear_gradient_support_eq
#print axioms Optimlib.Examples.norm_sq_strong_support_eq
#print axioms Optimlib.Examples.scalar_quadratic_gradient
#print axioms Optimlib.Examples.scalar_quadratic_descent_eq
#print axioms Optimlib.Examples.scalar_quadratic_not_smaller
#print axioms Optimlib.Examples.scalar_quadratic_step_eq
#print axioms Optimlib.Examples.scalar_quadratic_critical_step
