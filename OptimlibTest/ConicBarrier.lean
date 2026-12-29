/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! The Newton multiplier is the negative of the scaled conic multiplier. -/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "row" => innerSL ℝ (!₂[1, 1] : V)
local notation "cost" => (!₂[1, 0] : V)
local notation "start" => (!₂[1, 2] : V)
local notation "K" => nonnegOrthant (Fin 2)

/-- The near-center certificate is dual feasible with gap 17/5, not the
central gap 10/3. Reversing the computed multiplier makes coordinate 1 negative. -/
theorem near_center_sign :
    let t : ℝ := 3 / 5
    let p := pathPair row cost lpLogBarrier lpBarrierHessian t start
    let y := pathDual row cost lpLogBarrier lpBarrierHessian t start
    p = (!₂[-2 / 25, 2 / 25], 12 / 25) ∧
    0 < pathDecrement row cost lpLogBarrier lpBarrierHessian t start ∧
    y = -4 / 5 ∧ y ∈ conicDualFeasible K row cost ∧ -y ∉ conicDualFeasible K row cost ∧
    ⟪cost, start⟫ - ⟪(3 : ℝ), y⟫ = 17 / 5 := by
  intro t p y
  have hA : Function.Surjective row := by
    intro z
    exact ⟨!₂[z, 0], by simp [PiLp.inner_apply, Fin.sum_univ_two]⟩
  have hpos : ∀ i, 0 < start i := by intro i; fin_cases i <;> norm_num
  have hx := (mem_interior_nonnegOrthant _).mpr hpos
  have h := orthantBarrier (Fin 2)
  have he : p = (!₂[-2 / 25, 2 / 25], 12 / 25) := by
    apply h.pair_eq hA hx
    constructor
    · rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]
      refine PiLp.ext fun i => ?_
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        lpBarrierHessian_apply, gradient_lpLogBarrier_apply hpos]
      fin_cases i <;> norm_num [t]
    · norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  have hy : y = -4 / 5 := by
    change -(t⁻¹ • p.2) = _
    rw [he]
    norm_num [t]
  have hl : pathDecrement row cost lpLogBarrier lpBarrierHessian t start ^ 2 = 1 / 125 := by
    change localNorm (lpBarrierHessian start) p.1 ^ 2 = _
    rw [he, localNorm_lpBarrierHessian_sq]
    norm_num [Fin.sum_univ_two]
  have hd : 0 < pathDecrement row cost lpLogBarrier lpBarrierHessian t start := by
    refine h.pos.localNorm_pos hx ?_
    change p.1 ≠ 0
    rw [he]
    intro hzero
    have h0 := congrArg (fun z : V => z 0) hzero
    norm_num at h0
  refine ⟨he, hd, hy, h.dual_feasible hA hx (by norm_num [t]) (by nlinarith [hl]), ?_, ?_⟩
  · rw [hy, conicDualFeasible_nonnegOrthant]
    intro hbad
    have hn := hbad 1
    rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply] at hn
    norm_num at hn
  · rw [hy]
    norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

end Optimlib.Examples

#print axioms Optimlib.ConicBarrier
#print axioms Optimlib.pathPair
#print axioms Optimlib.pathDecrement
#print axioms Optimlib.pathDual
#print axioms Optimlib.ConicBarrier.pair_spec
#print axioms Optimlib.ConicBarrier.pair_eq
#print axioms Optimlib.ConicBarrier.radial_norm
#print axioms Optimlib.ConicBarrier.gradient_bound
#print axioms Optimlib.ConicBarrier.slack
#print axioms Optimlib.ConicBarrier.dual_feasible
#print axioms Optimlib.ConicBarrier.gap_eq
#print axioms Optimlib.ConicBarrier.gap_bounds
#print axioms Optimlib.ConicBarrier.suboptimality
#print axioms Optimlib.ConicBarrier.exact_center
#print axioms Optimlib.Examples.near_center_sign
