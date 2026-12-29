/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "K" => ProperCone.nonneg ℝ ℝ
local notation "A" => ContinuousLinearMap.id ℝ ℝ

private theorem dual_ray : ProperCone.innerDual (K : Set ℝ) = K := by
  apply ProperCone.ext
  intro y
  rw [ProperCone.mem_innerDual, ProperCone.mem_nonneg]
  constructor
  · intro h
    simpa [Real.inner_apply] using h (x := 1) (show (0 : ℝ) ≤ 1 by norm_num)
  · intro hy x hx
    rw [Real.inner_apply]
    exact mul_nonneg hx hy

private theorem ray_values :
    optimalValue (fun x => ⟪(2 : ℝ), x⟫) (conicFeasible K A 1) = ((2 : ℝ) : EReal) ∧
    optimalValue (fun y => -⟪(1 : ℝ), y⟫) (conicDualFeasible K A 2) = ((-2 : ℝ) : EReal) := by
  have hp : (1 : ℝ) ∈ conicFeasible K A 1 := ⟨rfl, by simp [ProperCone.mem_nonneg]⟩
  have hd : (2 : ℝ) ∈ conicDualFeasible K A 2 := by
    simp [conicDualFeasible]
  obtain ⟨hx, hy⟩ := conic_optimal_of_eq hp hd (by norm_num [Real.inner_apply])
  have hl := (mem_minimizers_iff_optimalValue.mp hx).2
  have hr := (mem_minimizers_iff_optimalValue.mp hy).2
  simpa [Real.inner_apply] using And.intro hl hr

theorem conic_strict_primal :
    ∃ y ∈ conicDualFeasible K A 2, ⟪(1 : ℝ), y⟫ = 2 ∧
      IsMaxOn (fun w => ⟪(1 : ℝ), w⟫) (conicDualFeasible K A 2) y := by
  refine conic_dual_attainment ⟨1, rfl, ?_⟩ ray_values.1
  change (1 : ℝ) ∈ interior (Set.Ici 0)
  simp

theorem conic_strict_dual :
    ∃ x ∈ minimizers (fun z => ⟪(2 : ℝ), z⟫) (conicFeasible K A 1), ⟪(2 : ℝ), x⟫ = 2 := by
  refine conic_primal_attainment ⟨0, ?_⟩ ray_values.2
  rw [dual_ray, map_zero, sub_zero]
  change (2 : ℝ) ∈ interior (Set.Ici 0)
  norm_num [interior_Ici]

/-- Reversing the slack sign accepts a spurious upper bound on the minimum. -/
theorem conic_wrong_slack :
    (A).adjoint 3 - 2 ∈ ProperCone.innerDual (K : Set ℝ) ∧ (3 : ℝ) ∉ conicDualFeasible K A 2 ∧
      ⟪(2 : ℝ), (1 : ℝ)⟫ < ⟪(1 : ℝ), (3 : ℝ)⟫ := by
  change _ ∈ _ ∧ ¬ (_ - (A).adjoint 3 ∈ ProperCone.innerDual (K : Set ℝ)) ∧ _
  rw [dual_ray]
  norm_num [ProperCone.mem_nonneg, Real.inner_apply]

end Optimlib.Examples

#print axioms Optimlib.conicFeasible
#print axioms Optimlib.conicDualFeasible
#print axioms Optimlib.conic_gap_eq
#print axioms Optimlib.conic_weak_duality
#print axioms Optimlib.conic_optimal_of_eq
#print axioms Optimlib.conic_optimal_of_complementary
#print axioms Optimlib.conic_dual_attainment
#print axioms Optimlib.conic_primal_attainment
#print axioms Optimlib.conicFeasible_nonnegOrthant
#print axioms Optimlib.conicDualFeasible_nonnegOrthant
#print axioms Optimlib.Examples.conic_strict_primal
#print axioms Optimlib.Examples.conic_strict_dual
#print axioms Optimlib.Examples.conic_wrong_slack
