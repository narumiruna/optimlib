module

public import Optimlib.Analysis.TranslationProjection
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

/-- Tang and Lim, arXiv:2612.27844, Appendix C.3, (109). -/
theorem cross_error {E : Submodule ℝ (ι → ℝ)} {F : Submodule ℝ (κ → ℝ)} {A D : Y →L[ℝ] X}
    {x : X} {y : Y} {M R r k : ℝ}
    (hA : A ∈ annihilator E F) (hm : ‖A‖ ≤ M)
    (hx : PenalizedMinimizer.distance x E ≤ r) (hy : PenalizedMinimizer.distance y F ≤ k)
    (hD : ‖D.adjoint x‖ ≤ R) (hD' : ‖D y‖ ≤ R) (x' : X) (y' : Y) :
    |⟪x', (D + A) y⟫ - ⟪x, (D + A) y'⟫| ≤
      R * (‖x - x'‖ + ‖y - y'‖) + M * (k * ‖x - x'‖ + r * ‖y - y'‖) := by
  have he := hA.1 _ (sub_residual_mem E x)
  have hf := hA.2 _ (sub_residual_mem F y)
  rw [map_sub, sub_eq_zero] at he hf
  rw [← norm_residual] at hx hy
  have hM := (norm_nonneg A).trans hm
  have hAx : ‖A.adjoint x‖ ≤ M * r := by
    rw [he]
    refine (A.adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul hm hx (norm_nonneg _) hM
  have hAy : ‖A y‖ ≤ M * k := by
    rw [hf]
    exact (A.le_opNorm _).trans (mul_le_mul hm hy (norm_nonneg _) hM)
  calc
    _ ≤ ‖x - x'‖ * (R + M * k) + (R + M * r) * ‖y - y'‖ := by
      refine (abs_sub_le _ ⟪x, (D + A) y⟫ _).trans (add_le_add ?_ ?_)
      · rw [abs_sub_comm, ← inner_sub_left]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_add_le_of_le hD' hAy) (norm_nonneg _))
      · rw [← inner_sub_right, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left, map_add]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_add_le_of_le hD hAx) (norm_nonneg _))
    _ = _ := by ring

end Optimlib.TranslationCount
