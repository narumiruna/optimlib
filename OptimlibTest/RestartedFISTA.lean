import Optimlib

set_option autoImplicit false

open Metric Set

namespace Optimlib.Examples.RestartedFISTA

local notation "F" => (fun _ : ℝ => (0 : ℝ))
local notation "G" => (fun x : ℝ => ((|x| : ℝ) : EReal))

theorem abs_growth : HasCompositeQuadraticGrowth F G 0 2 1 := by
  have hp : 0 ∈ minimizers (compositeValue F G) (effectiveDomain G) := by
    refine ⟨EReal.coe_ne_top _, isMinOn_iff.mpr fun x _ => ?_⟩
    simp [compositeValue]
  refine ⟨hp, fun x hx => ?_⟩
  have h : |x| ≤ 1 := by simpa [compositeValue] using hx.2
  have hs := pow_le_pow_left₀ (infDist_nonneg (x := x)) (infDist_le_dist_of_mem hp) 2
  rw [dist_zero_right, Real.norm_eq_abs] at hs
  simp only [compositeValue, EReal.toReal_coe, zero_add, abs_zero, sub_zero]
  nlinarith only [hs, mul_le_mul_of_nonneg_left h (abs_nonneg x)]

theorem half_length :
    4 / (2 * (1 / 4) * ((2 : ℝ) + 1) ^ 2) > 1 / 2 ∧
      4 / (2 * (1 / 4) * ((3 : ℝ) + 1) ^ 2) = 1 / 2 := by norm_num

theorem abs_half (k : ℕ) : |restartedFISTA F G (1 / 4) 3 1 k| ≤ (1 / 2) ^ k := by
  have hl : LipschitzWith 0 (gradient F) := by
    rw [show gradient F = fun _ => 0 from funext fun x => (hasGradientAt_const x (0 : ℝ)).gradient]
    exact LipschitzWith.const _
  have hgc : Convex ℝ (realEpigraph G) := convex_realEpigraph_coe_iff.mpr (convexOn_norm convex_univ)
  have hgl : LowerSemicontinuous G :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hx : 1 ∈ compositeSublevel F G 1 := ⟨EReal.coe_ne_top _, by norm_num [compositeValue]⟩
  simpa [compositeValue] using abs_growth.restartedFISTA_half (convexOn_const 0 convex_univ)
    (differentiable_const _) hl (isProperFunction_coe _) hgc hgl
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) two_pos (by decide : 0 < 3) (by norm_num) hx k

theorem infeasible_guard :
    let f := fun x : ℝ => (x - 1) ^ 2
    let g := convexIndicator ({0} : Set ℝ)
    compositeObjective f g 1 = ⊤ ∧ compositeObjective f g 0 = 1 ∧ fistaRestartStep f g 1 1 1 = 0 := by
  intro f g
  have hz : acceleratedProximalGradient f g 1 1 1 = 0 := by
    change acceleratedProximalGradient f g 1 1 (0 + 1) = 0
    rw [acceleratedProximalGradient_succ]
    exact (prox_convexIndicator_eq_iff (singleton_nonempty _) isClosed_singleton
      (convex_singleton _) one_pos _ _).mpr (by simp [mem_minimizers_iff, isMinOn_iff])
  norm_num [fistaRestartStep, hz, compositeObjective, f, g]

end Optimlib.Examples.RestartedFISTA

#print axioms Optimlib.fistaRestartStep
#print axioms Optimlib.restartedFISTA
#print axioms Optimlib.restartedFISTA_succ
#print axioms Optimlib.fista_block_objective_le_iff
#print axioms Optimlib.fistaRestartStep_value
#print axioms Optimlib.restartedFISTA_mem_compositeSublevel
#print axioms Optimlib.acceleratedProximalGradient_gap_le_infDist
#print axioms Optimlib.HasCompositeQuadraticGrowth.fista_block_gap_le
#print axioms Optimlib.HasCompositeQuadraticGrowth.restartedFISTA_gap_le
#print axioms Optimlib.HasCompositeQuadraticGrowth.restartedFISTA_half
#print axioms Optimlib.fista_fixed_restart_gap_le
#print axioms Optimlib.Examples.RestartedFISTA.abs_growth
#print axioms Optimlib.Examples.RestartedFISTA.half_length
#print axioms Optimlib.Examples.RestartedFISTA.abs_half
#print axioms Optimlib.Examples.RestartedFISTA.infeasible_guard
