/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section NormEpigraph

local notation "P" => WithLp.sndL 2 ℝ ℝ ℝ
local notation "e" => WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))

/-- At the origin zero is an optimal multiplier; no unit vector is needed. -/
theorem socNorm_zero :
    WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ minimizers (fun z => ⟪e, z⟫)
        (conicFeasible (secondOrderCone ℝ) P 0) ∧
      (0 : ℝ) ∈ minimizers (fun y => -⟪(0 : ℝ), y⟫)
        (conicDualFeasible (secondOrderCone ℝ) P e) := by
  simpa only [norm_zero, NormedSpace.normalize_zero_eq_zero] using socNorm_optimal (0 : ℝ)

/-- For a negative input the multiplier points left, not right. -/
theorem socNorm_neg_two :
    (2 : ℝ) ∈ minimizers id {t : ℝ | WithLp.toLp 2 (t, (-2 : ℝ)) ∈ secondOrderCone ℝ} ∧
      (-1 : ℝ) ∈ minimizers (fun y => -⟪(-2 : ℝ), y⟫) {y : ℝ | ‖y‖ ≤ 1} := by
  have h := socNorm_scalar_optimal (-2 : ℝ)
  norm_num [NormedSpace.normalize, Real.norm_eq_abs] at h ⊢
  exact h

/-- The dual is a maximum, so negate the infimum of its negative objective. -/
theorem socNorm_values_two :
    optimalValue (fun z => ⟪e, z⟫) (conicFeasible (secondOrderCone ℝ) P (-2)) = (2 : ℝ) ∧
      -optimalValue (fun y => -⟪(-2 : ℝ), y⟫)
        (conicDualFeasible (secondOrderCone ℝ) P e) = (2 : ℝ) := by
  simpa [Real.norm_eq_abs] using socNorm_optimalValue (-2 : ℝ)

/-- An oversized multiplier is not a lower-bound certificate. -/
theorem socNorm_bad_dual :
    (2 : ℝ) ∉ conicDualFeasible (secondOrderCone ℝ) P e := by
  rw [mem_socNorm_dualFeasible]
  norm_num

end NormEpigraph

section Blocks

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "B" => PiLp 2 (fun _ : Fin 2 => V)
local notation "K" => productCone (fun _ : Fin 2 => secondOrderCone ℝ)

/-- A nonzero point and its reflected slack form a one-block certificate. -/
theorem socp_reflected_slack :
    let x : V := WithLp.toLp 2 (1, -1)
    let c : V := WithLp.toLp 2 (2, 0)
    let A := ContinuousLinearMap.id ℝ V
    x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible (secondOrderCone ℝ) A x) ∧
      x ∈ minimizers (fun w => -⟪x, w⟫) (conicDualFeasible (secondOrderCone ℝ) A c) := by
  dsimp only
  apply socp_optimal_of_complementary rfl
  norm_num [socComplementaritySet, WithLp.prod_inner_apply]

/-- Minimize the sum of the two scalar coordinates when the vector coordinates
sum to three. Both blocks are active at this split. -/
theorem socp_two_blocks :
    let u : B := WithLp.toLp 2 (fun _ => WithLp.toLp 2 (0, 1))
    let A := innerSL ℝ u
    let x : B := WithLp.toLp 2 ![WithLp.toLp 2 (1, 1), WithLp.toLp 2 (2, 2)]
    let c : B := WithLp.toLp 2 (fun _ => WithLp.toLp 2 (1, 0))
    x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A 3) ∧
      (1 : ℝ) ∈ minimizers (fun w => -⟪(3 : ℝ), w⟫) (conicDualFeasible K A c) := by
  intro u A x c
  have ha : A.adjoint 1 = u := by
    apply ext_inner_left ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right, Real.inner_apply, mul_one]
    change ⟪u, z⟫ = ⟪z, u⟫
    rw [real_inner_comm]
  apply socpBlocks_optimal_of_complementary
  · change ⟪u, x⟫ = 3
    norm_num [u, x, PiLp.inner_apply, Fin.sum_univ_two, WithLp.prod_inner_apply]
  · rw [ha, Fin.forall_fin_two]
    norm_num [socComplementaritySet, c, x, u, WithLp.prod_inner_apply]

/-- Violating only the second block still makes the dual point infeasible. -/
theorem socp_bad_second_slack :
    let c : B := WithLp.toLp 2 ![WithLp.toLp 2 (1, 0), WithLp.toLp 2 (1, 2)]
    (0 : ℝ) ∉ conicDualFeasible K 0 c := by
  intro c h
  have h₁ := mem_conicDualFeasible_socBlocks.mp h 1
  norm_num [c] at h₁

end Blocks

section Rotated

local notation "K" => secondOrderCone (WithLp 2 (ℝ × ℝ))

/-- The squared norm of two reaches the bound four, but exceeds three. -/
theorem socp_quadratic_threshold :
    WithLp.toLp 2 (5, WithLp.toLp 2 (3, (4 : ℝ))) ∈ K ∧
      WithLp.toLp 2 (4, WithLp.toLp 2 (2, (4 : ℝ))) ∉ K := by
  have h₄ := norm_sq_le_iff_mem_secondOrderCone (2 : ℝ) 4
  have h₃ := norm_sq_le_iff_mem_secondOrderCone (2 : ℝ) 3
  norm_num [-mem_secondOrderCone, smul_eq_mul] at h₄ h₃
  exact ⟨h₄, h₃⟩

/-- A zero factor is allowed at zero. Two negative factors are not, even if
their product bounds the squared norm. -/
theorem socp_rotated_signs :
    WithLp.toLp 2 (2, WithLp.toLp 2 (-2, (0 : ℝ))) ∈ K ∧
      WithLp.toLp 2 (-2, WithLp.toLp 2 (0, (0 : ℝ))) ∉ K := by
  have hz := rotated_norm_sq_iff_mem_secondOrderCone (0 : ℝ) 0 2
  have hn := rotated_norm_sq_iff_mem_secondOrderCone (0 : ℝ) (-1) (-1)
  norm_num [-mem_secondOrderCone, smul_eq_mul] at hz hn
  exact ⟨hz, hn⟩

end Rotated

end Optimlib.Examples

#print axioms Optimlib.mem_conicDualFeasible_soc
#print axioms Optimlib.socp_optimal_of_complementary
#print axioms Optimlib.mem_conicDualFeasible_socBlocks
#print axioms Optimlib.socpBlocks_optimal_of_complementary
#print axioms Optimlib.mem_socNorm_dualFeasible
#print axioms Optimlib.socNorm_optimal
#print axioms Optimlib.socNorm_scalar_optimal
#print axioms Optimlib.socNorm_optimalValue
#print axioms Optimlib.rotated_norm_sq_iff_mem_secondOrderCone
#print axioms Optimlib.norm_sq_le_iff_mem_secondOrderCone
#print axioms Optimlib.Examples.socNorm_zero
#print axioms Optimlib.Examples.socNorm_neg_two
#print axioms Optimlib.Examples.socNorm_values_two
#print axioms Optimlib.Examples.socNorm_bad_dual
#print axioms Optimlib.Examples.socp_reflected_slack
#print axioms Optimlib.Examples.socp_two_blocks
#print axioms Optimlib.Examples.socp_bad_second_slack
#print axioms Optimlib.Examples.socp_quadratic_threshold
#print axioms Optimlib.Examples.socp_rotated_signs
