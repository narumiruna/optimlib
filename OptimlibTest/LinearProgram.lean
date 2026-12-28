/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- For `min x₁ + 2x₂` with `x₁ + x₂ = 1`, the pair `(1, 0)` and `1` has zero gap. -/
theorem lp_zero_gap_certificate :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let A := innerSL ℝ v
    let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ⟪c, x⟫ = ⟪(1 : ℝ), (1 : ℝ)⟫ ∧
      x ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A 1) ∧
      (1 : ℝ) ∈ minimizers (fun w => -⟪(1 : ℝ), w⟫) (lpDualFeasible A c) := by
  intro v A c x
  have hx : x ∈ lpFeasible A 1 := by
    rw [mem_lpFeasible_iff]
    constructor
    · norm_num [A, v, x, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    · intro i
      change 0 ≤ x i
      fin_cases i <;> norm_num [x]
  have hy : (1 : ℝ) ∈ lpDualFeasible A c := by
    unfold A
    rw [mem_lpDualFeasible_iff, ContinuousLinearMap.adjoint_innerSL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    intro i
    change 0 ≤ c i - v i
    fin_cases i <;> norm_num [c, v]
  have heq : ⟪c, x⟫ = ⟪(1 : ℝ), (1 : ℝ)⟫ := by
    norm_num [c, x, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  exact ⟨heq, lp_optimal_of_eq hx hy heq⟩

/-- The scalar `1` certifies that `x₁ + x₂ = -1` is infeasible in the orthant. -/
theorem lp_infeasible_certificate :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let A := innerSL ℝ v
    (0 ≤ A.adjoint 1 ∧ ⟪(-1 : ℝ), (1 : ℝ)⟫ < 0) ∧ lpFeasible A (-1) = ∅ := by
  intro v A
  have hy : 0 ≤ A.adjoint 1 ∧ ⟪(-1 : ℝ), (1 : ℝ)⟫ < 0 := by
    constructor
    · unfold A
      rw [ContinuousLinearMap.adjoint_innerSL_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      intro i
      change 0 ≤ v i
      fin_cases i <;> norm_num [v]
    · norm_num [Real.inner_apply]
  refine ⟨hy, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  rw [mem_lpFeasible_iff] at hx
  exact hy.2.not_ge ((farkas_iff A (-1)).mp ⟨x, hx.2, hx.1⟩ 1 hy.1)

/-- Along the feasible ray `t(1, 1)` for `x₁ - x₂ = 0`, the cost `-x₁` tends to `-∞`. -/
theorem lp_unbounded_ray :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let A := innerSL ℝ v
    let c : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let d : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    (∀ t : ℝ, 0 ≤ t → t • d ∈ lpFeasible A 0 ∧ ⟪c, t • d⟫ = -t) ∧
      optimalValue (fun x => ⟪c, x⟫) (lpFeasible A 0) = ⊥ := by
  intro v A c d
  have hray (t : ℝ) (ht : 0 ≤ t) : t • d ∈ lpFeasible A 0 ∧ ⟪c, t • d⟫ = -t := by
    rw [mem_lpFeasible_iff, map_smul, real_inner_smul_right]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · norm_num [A, v, d, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    · intro i
      change 0 ≤ t * d i
      fin_cases i <;> simpa [d] using ht
    · norm_num [c, d, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  refine ⟨hray, eq_bot_iff.mpr ?_⟩
  by_contra! h
  obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨hx, heq⟩ := hray |r| (abs_nonneg r)
  have hle := optimalValue_le (fun x => ⟪c, x⟫) hx
  rw [heq] at hle
  exact hr.not_ge (hle.trans (EReal.coe_le_coe (neg_abs_le r)))

/-- Neither side can be strictly feasible: the first primal coordinate and the
second slack coordinate vanish. Strong duality still gives both optimizers. -/
theorem lp_no_strict_feasibility :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let A := innerSL ℝ v
    (∀ x ∈ lpFeasible A 0, x 0 = 0) ∧ (∀ y : ℝ, (v - A.adjoint y) 1 = 0) ∧
      ∃ x ∈ minimizers (fun z => ⟪v, z⟫) (lpFeasible A 0),
        ∃ y ∈ minimizers (fun w => -⟪(0 : ℝ), w⟫) (lpDualFeasible A v),
          ⟪v, x⟫ = 0 ∧ ⟪(0 : ℝ), y⟫ = 0 := by
  intro v A
  refine ⟨?_, ?_, lp_strong_duality_of_optimalValue ?_⟩
  · intro x hx
    rw [mem_lpFeasible_iff] at hx
    simpa [A, v, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two] using hx.1
  · intro y
    unfold A
    rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]
    change v 1 - y * v 1 = 0
    simp [v]
  · have hm : 0 ∈ minimizers (fun z => ⟪v, z⟫) (lpFeasible A 0) := by
      refine ⟨mem_lpFeasible_iff.mpr ⟨map_zero A, le_rfl⟩, fun z hz => ?_⟩
      rw [mem_lpFeasible_iff] at hz
      exact (map_zero A).le.trans hz.1.ge
    simpa using (mem_minimizers_iff_optimalValue.mp hm).2

end Optimlib.Examples

#print axioms Optimlib.lpFeasible
#print axioms Optimlib.lpDualFeasible
#print axioms Optimlib.mem_lpFeasible_iff
#print axioms Optimlib.mem_lpDualFeasible_iff
#print axioms Optimlib.lp_gap_eq
#print axioms Optimlib.lp_weak_duality
#print axioms Optimlib.lp_optimal_of_eq
#print axioms Optimlib.isClosed_lp_values
#print axioms Optimlib.lp_minimizers_nonempty
#print axioms Optimlib.lp_exists_dual_of_mem_minimizers
#print axioms Optimlib.lp_strong_duality
#print axioms Optimlib.lp_strong_duality_of_optimalValue
#print axioms Optimlib.Examples.lp_zero_gap_certificate
#print axioms Optimlib.Examples.lp_infeasible_certificate
#print axioms Optimlib.Examples.lp_unbounded_ray
#print axioms Optimlib.Examples.lp_no_strict_feasibility
