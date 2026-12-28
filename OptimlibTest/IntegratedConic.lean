/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section IntegratedSOCP

local notation "K" => secondOrderCone ℝ
local notation "A" => innerSL ℝ (WithLp.toLp 2 ((2 : ℝ), (1 : ℝ)))
local notation "C" => WithLp.toLp 2 ((1 : ℝ), (2 : ℝ))

/-- Minimize `t + 2u` on `2t + u = 3`, `|u| ≤ t`. The multiplier `-1` certifies value `-3`. -/
theorem integrated_socp_optimal :
    let x := WithLp.toLp 2 ((3 : ℝ), (-3 : ℝ))
    x ∈ minimizers (fun z => ⟪C, z⟫) (conicFeasible K A 3) ∧
      (-1 : ℝ) ∈ minimizers (fun w => -⟪(3 : ℝ), w⟫) (conicDualFeasible K A C) := by
  intro x
  apply conic_optimal_of_eq
  · norm_num [conicFeasible, x, WithLp.prod_inner_apply]
  · rw [mem_conicDualFeasible_soc, ContinuousLinearMap.adjoint_innerSL_apply]
    norm_num
  · norm_num [x, WithLp.prod_inner_apply]

/-- At the opposite endpoint, both objectives equal `3`. The slack is outside the cone
and the feasible endpoint is not a minimizer. -/
theorem integrated_socp_invalid_dual :
    let x := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
    x ∈ conicFeasible K A 3 ∧ ⟪C, x⟫ = ⟪(3 : ℝ), (1 : ℝ)⟫ ∧
      (1 : ℝ) ∉ conicDualFeasible K A C ∧
      x ∉ minimizers (fun z => ⟪C, z⟫) (conicFeasible K A 3) := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [conicFeasible, x, WithLp.prod_inner_apply]
  · norm_num [x, WithLp.prod_inner_apply]
  · rw [mem_conicDualFeasible_soc, ContinuousLinearMap.adjoint_innerSL_apply]
    norm_num
  · intro hx
    have h := isMinOn_iff.mp hx.2 (WithLp.toLp 2 (3, -3))
    norm_num [conicFeasible, x, WithLp.prod_inner_apply] at h

end IntegratedSOCP

section IntegratedSDP

open SymmetricMatrix

local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "A" => innerSL ℝ (ofMatrix _ (Matrix.isHermitian_diagonal ![(3 : ℝ), 1]))
local notation "C" => ofMatrix _ (Matrix.isHermitian_diagonal ![(3 : ℝ), -1])

/-- With `t = X₀₀ + X₁₁` and `u = X₀₀ - X₁₁`, minimize `3X₀₀ - X₁₁` on
`3X₀₀ + X₁₁ = 3`, `X ⪰ 0`. The same multiplier certifies the same value. -/
theorem integrated_sdp_optimal :
    let x := ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 3])
    x ∈ minimizers (fun z => ⟪C, z⟫) (conicFeasible K A 3) ∧
      (-1 : ℝ) ∈ minimizers (fun w => -⟪(3 : ℝ), w⟫) (conicDualFeasible K A C) := by
  intro x
  apply conic_optimal_of_eq
  · rw [mem_sdpFeasible_iff]
    norm_num [x, inner_eq_trace, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  · rw [mem_sdpDualFeasible_iff, ContinuousLinearMap.adjoint_innerSL_apply]
    norm_num [Matrix.diagonal_add, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  · norm_num [x, inner_eq_trace, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two]

end IntegratedSDP

end Optimlib.Examples

#print axioms Optimlib.Examples.integrated_socp_optimal
#print axioms Optimlib.Examples.integrated_socp_invalid_dual
#print axioms Optimlib.Examples.integrated_sdp_optimal
