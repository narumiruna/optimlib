/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-order bounds and gradient descent

Convexity gives a lower bound from the derivative at one point. The descent lemma gives
an upper bound using only differentiability and a Lipschitz gradient on the segment.
-/

public section

set_option autoImplicit false

open AffineMap Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

/-- The Fréchet derivative at a point of a convex domain gives a supporting affine function. -/
theorem add_fderiv_le_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {x y : E} {f' : E →L[ℝ] ℝ}
    (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasFDerivAt f f' x) :
    f x + f' (y - x) ≤ f y := by
  have h := (hc.comp_affineMap (lineMap x y)).le_slope_of_hasDerivAt
    (by simpa using hx) (by simpa using hy) zero_lt_one
    (hd.comp_hasDerivAt_of_eq 0 hasDerivAt_lineMap (by simp))
  simpa [slope_def_field, le_sub_iff_add_le'] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {s : Set H} {f : H → ℝ} {x y : H}

/-- The supporting affine function written using the gradient. -/
theorem add_inner_gradient_le_of_convexOn (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : DifferentiableAt ℝ f x) :
    f x + ⟪gradient f x, y - x⟫ ≤ f y := by
  rw [inner_gradient_left]
  exact add_fderiv_le_of_convexOn hc hx hy hd.hasFDerivAt

/-- Strong convexity adds a quadratic term to the first-order lower bound. -/
theorem add_inner_gradient_add_sq_le_of_strongConvexOn {m : ℝ} (hc : StrongConvexOn s m f)
    (hx : x ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ f x) :
    f x + ⟪gradient f x, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := add_fderiv_le_of_convexOn (strongConvexOn_iff_convex.mp hc) hx hy
    (hd.hasFDerivAt.fun_sub ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m / 2)))
  simp [two_smul, inner_sub_right] at h
  simp [norm_sub_sq_real, real_inner_comm x y]
  linarith only [h]

variable {L : ℝ≥0}

/-- A Lipschitz gradient on the segment from `x` to `y` gives a quadratic upper bound.
The function need not be convex. -/
theorem descent_lemma (hd : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hL : LipschitzOnWith L (gradient f) (segment ℝ x y)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  -- Subtract the quadratic term before applying the mean value theorem.
  let g (t : ℝ) := f (lineMap x y t) - (L : ℝ) / 2 * ‖y - x‖ ^ 2 * t ^ 2
  let g' (t : ℝ) := ⟪gradient f (lineMap x y t), y - x⟫ - (L : ℝ) * ‖y - x‖ ^ 2 * t
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hf := (hd _ (lineMap_mem_segment ℝ x y ht)).hasFDerivAt.comp_hasDerivAt t
      hasDerivAt_lineMap
    unfold g g'
    rw [inner_gradient_left]
    refine (hf.fun_sub (((hasDerivAt_id' t).fun_pow 2).const_mul
      ((L : ℝ) / 2 * ‖y - x‖ ^ 2))).congr_deriv ?_
    ring
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have h := hL.norm_sub_le (lineMap_mem_segment ℝ x y (Ioo_subset_Icc_self ht))
    (left_mem_segment ℝ x y)
  rw [lineMap_apply_module', add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.1.le] at h
  have hb := (real_inner_le_norm _ (y - x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [inner_sub_left] at hb
  simp [g, g', lineMap_apply_module', -inner_gradient_left] at heq
  linarith only [hb, heq]

/-- One gradient step with arbitrary real step size `t`. For a positive step with
`L * t < 2`, the bound gives strict descent whenever the gradient is nonzero. -/
theorem gradient_step_le {t : ℝ}
    (hd : ∀ z ∈ segment ℝ x (x - t • gradient f x), DifferentiableAt ℝ f z)
    (hL : LipschitzOnWith L (gradient f) (segment ℝ x (x - t • gradient f x))) :
    f (x - t • gradient f x) ≤ f x - t * (1 - (L : ℝ) * t / 2) * ‖gradient f x‖ ^ 2 := by
  refine (descent_lemma hd hL).trans_eq ?_
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end Optimlib
