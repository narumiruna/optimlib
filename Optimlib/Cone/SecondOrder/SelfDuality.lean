/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Cone.SecondOrder.Basic

public section

open scoped RealInnerProductSpace

namespace Optimlib

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise self-duality, as in Nguyen, Alcantara, Hao and Chen (2025),
Proposition 2.1(c), without a completeness or finite-dimensionality assumption. -/
theorem mem_secondOrderCone_iff_inner_nonneg (x : WithLp 2 (ℝ × E)) :
    x ∈ secondOrderCone E ↔ ∀ y ∈ secondOrderCone E, 0 ≤ ⟪x, y⟫ := by
  rw [mem_secondOrderCone]
  constructor
  · intro hx y hy
    rw [mem_secondOrderCone] at hy
    rw [WithLp.prod_inner_apply, Real.inner_apply, ← neg_le_iff_add_nonneg']
    exact neg_le_of_abs_le ((abs_real_inner_le_norm x.snd y.snd).trans
      (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)))
  · intro h
    by_cases hu : x.snd = 0
    · have ht := h (WithLp.toLp 2 (1, (0 : E))) (by simp)
      simpa [hu, WithLp.prod_inner_apply, Real.inner_apply] using ht
    · have ht := h (WithLp.toLp 2 (‖x.snd‖, -x.snd)) (by simp)
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
      simpa [WithLp.prod_inner_apply, pow_two, ← sub_eq_add_neg] using ht

/-- The second-order cone equals its positive dual for the product inner product. -/
theorem innerDual_secondOrderCone [CompleteSpace E] :
    ProperCone.innerDual (secondOrderCone E : Set (WithLp 2 (ℝ × E))) = secondOrderCone E := by
  apply ProperCone.ext
  intro x
  rw [ProperCone.mem_innerDual, mem_secondOrderCone_iff_inner_nonneg E x]
  simp only [SetLike.mem_coe, real_inner_comm _ x]

end Optimlib
