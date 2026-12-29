import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.PrimalDualSplitting

local notation "Q" => (fun z : ℝ => ((‖z‖ ^ 2 / 2 : ℝ) : EReal))
local notation "Z" => (fun _ : ℝ => (0 : EReal))
local notation "I" => ContinuousLinearMap.id ℝ ℝ

private theorem quadratic_subdiff (y : ℝ) : convexSubdiff Q y = {y} := by
  apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton
    (convex_realEpigraph_coe_iff.mp (isLegendre_halfNormSq ℝ).convex)).mp
  simpa [Real.norm_eq_abs, sq_abs] using ((hasDerivAt_pow 2 y).div_const 2).hasGradientAt'

theorem pdhg_nonunit :
    IsPrimalDualStep Z Q (fun _ => 0) I (1 / 3) 2 3 3 2 (5 / 3) ∧
      prox Q (1 / 2) (5 / 2) = 5 / 3 ∧
      ¬ IsPrimalDualStep Z Q (fun _ => 0) I (1 / 3) 2 3 3 2 (7 / 3) := by
  have hq := isLegendre_halfNormSq ℝ
  have hs : IsPrimalDualStep Z Q (fun _ => 0) I (1 / 3) 2 3 3 2 (5 / 3) := by
    rw [isPrimalDualStep_zero_iff, prox_zero (by norm_num), fenchelConjugate_halfNormSq,
      eq_comm (a := 5 / 3), prox_eq_iff hq.proper hq.convex hq.closed (by norm_num),
      quadratic_subdiff]
    norm_num
  refine ⟨hs, ?_, fun hh => ?_⟩
  · have he := hs.dual_eq_moreau hq.proper hq.convex hq.closed (by norm_num)
    norm_num at he ⊢
    linarith only [he]
  · linarith only [hs.2.trans hh.2.symm]

theorem zero_map_gradient :
    IsPrimalDualStep Z Q (halfSquaredDist 0) 0 (1 / 2) 3 2 0 1 0 ∧
      gradientMapping (halfSquaredDist 0) Z (1 / 2) 2 = 2 := by
  have hq := isLegendre_halfNormSq ℝ
  rw [isPrimalDualStep_zero_map_iff, proximalGradientStep, prox_zero (by norm_num),
    gradientMapping_zero (by norm_num), (hasGradientAt_halfSquaredDist _ _).gradient,
    fenchelConjugate_halfNormSq, eq_comm (a := (0 : ℝ)),
    prox_eq_iff hq.proper hq.convex hq.closed (by norm_num), quadratic_subdiff]
  norm_num

theorem signed_fixed_point :
    IsPrimalDualStep Z Q id I 2 3 (-1) (-1) (-1) (-1) ∧ IsFenchelSaddle Z Q id I (-1) (-1) := by
  have hq := isLegendre_halfNormSq ℝ
  have hs : IsPrimalDualStep Z Q id I 2 3 (-1) (-1) (-1) (-1) := by
    rw [isPrimalDualStep_iff (isProperFunction_zero ℝ) (convex_realEpigraph_zero ℝ)
      lowerSemicontinuous_const hq.proper hq.convex hq.closed (by norm_num) (by norm_num),
      (hasDerivAt_id _).hasGradientAt'.gradient, fenchelConjugate_halfNormSq, quadratic_subdiff]
    norm_num
    exact (zero_mem_convexSubdiff_iff (isProperFunction_zero ℝ) _).mpr
      (isMinOn_univ_iff.mpr fun _ => le_rfl)
  exact ⟨hs, (isPrimalDualStep_self_iff (isProperFunction_zero ℝ) (convex_realEpigraph_zero ℝ)
    lowerSemicontinuous_const hq.proper hq.convex hq.closed (convexOn_id convex_univ)
    differentiable_id (by norm_num) (by norm_num)).mp hs⟩

end Optimlib.Examples.PrimalDualSplitting

#print axioms Optimlib.IsPrimalDualStep
#print axioms Optimlib.IsPrimalDualOrbit
#print axioms Optimlib.isPrimalDualStep_iff
#print axioms Optimlib.isPrimalDualStep_self_iff
#print axioms Optimlib.isPrimalDualStep_zero_iff
#print axioms Optimlib.isPrimalDualStep_zero_map_iff
#print axioms Optimlib.IsPrimalDualStep.dual_eq_moreau
#print axioms Optimlib.Examples.PrimalDualSplitting.pdhg_nonunit
#print axioms Optimlib.Examples.PrimalDualSplitting.zero_map_gradient
#print axioms Optimlib.Examples.PrimalDualSplitting.signed_fixed_point
