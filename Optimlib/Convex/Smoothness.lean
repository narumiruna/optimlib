module

public import Optimlib.Analysis.Descent

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → ℝ} {L : ℝ≥0}

private theorem gradient_cocoercive_of_quadratic_upper (hf : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) (hL : 0 < L)
    (hu : ∀ x y, f y ≤ f x + ⟪gradient f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2)
    (x y : H) : ‖gradient f x - gradient f y‖ ^ 2 ≤
      (L : ℝ) * ⟪gradient f x - gradient f y, x - y⟫ := by
  have hp : 0 < (L : ℝ) := hL
  have bound (u v : H) : ‖gradient f u - gradient f v‖ ^ 2 ≤
      2 * (L : ℝ) * (f u - f v - ⟪gradient f v, u - v⟫) := by
    let d := gradient f u - gradient f v
    let z := u - (L : ℝ)⁻¹ • d
    have h := (add_inner_gradient_le_of_convexOn hf (mem_univ v) (mem_univ z) (hd v)).trans
      (hu u z)
    rw [show z - v = u - v - (L : ℝ)⁻¹ • d from sub_right_comm _ _ _,
      show z - u = -((L : ℝ)⁻¹ • d) by simp [z], inner_sub_right, inner_neg_right,
      real_inner_smul_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at h
    have he : ⟪gradient f u, d⟫ - ⟪gradient f v, d⟫ = ‖d‖ ^ 2 := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_sq d
    field_simp at h
    change ‖d‖ ^ 2 ≤ _
    linarith only [h, he]
  have h := bound y x
  rw [norm_sub_rev, ← neg_sub x y, inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [bound x y, h]

theorem gradient_cocoercive_of_convexOn (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hL : 0 < L) (hl : LipschitzWith L (gradient f)) (x y : H) :
    ‖gradient f x - gradient f y‖ ^ 2 ≤ (L : ℝ) * ⟪gradient f x - gradient f y, x - y⟫ :=
  gradient_cocoercive_of_quadratic_upper hf hd hL
    (fun _ _ => descent_lemma (fun z _ => hd z) hl.lipschitzOnWith) x y

theorem lipschitzWith_gradient_iff_cocoercive (hf : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) (hL : 0 < L) :
    LipschitzWith L (gradient f) ↔ ∀ x y, ‖gradient f x - gradient f y‖ ^ 2 ≤
      (L : ℝ) * ⟪gradient f x - gradient f y, x - y⟫ := by
  refine ⟨gradient_cocoercive_of_convexOn hf hd hL, fun hc => ?_⟩
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rcases (norm_nonneg (gradient f x - gradient f y)).eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_left _ h
  rw [← sq, mul_left_comm]
  exact (hc x y).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) L.coe_nonneg)

theorem lipschitzWith_gradient_iff_quadratic_upper (hf : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) (hL : 0 < L) :
    LipschitzWith L (gradient f) ↔
      ∀ x y, f y ≤ f x + ⟪gradient f x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  refine ⟨fun hl _ _ => descent_lemma (fun z _ => hd z) hl.lipschitzOnWith, fun hu => ?_⟩
  exact (lipschitzWith_gradient_iff_cocoercive hf hd hL).mpr
    (gradient_cocoercive_of_quadratic_upper hf hd hL hu)

end Optimlib
