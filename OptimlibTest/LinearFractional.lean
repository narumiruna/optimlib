/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples

open LinearFractional

private noncomputable def fracInterval : LinearFractional ℝ Bool Empty where
  G i := if i then LinearMap.id else -LinearMap.id
  h i := if i then 2 else 0
  A := 0
  b := 0
  c := 0
  d := 1
  e := LinearMap.id
  f := 1

/-- Minimize `1 / (x + 1)` on `[0,2]`. The normalized rows force `z ≥ 1/3`. -/
theorem fractional_interval :
    fracInterval.feasible = Icc 0 2 ∧
    ((2 / 3, 1 / 3) : ℝ × ℝ) ∈ minimizers fracInterval.scaledObjective
      fracInterval.positiveFeasible ∧
    recover ((2 / 3, 1 / 3) : ℝ × ℝ) = 2 ∧
    (2 : ℝ) ∈ minimizers fracInterval.objective fracInterval.feasible ∧
    optimalValue fracInterval.objective fracInterval.feasible = (↑(1 / 3 : ℝ) : EReal) := by
  have hs : fracInterval.feasible = Icc 0 2 := by
    ext x
    simp [feasible, fracInterval]
    intro hx _
    linarith
  have hp : ((2 / 3, 1 / 3) : ℝ × ℝ) ∈ minimizers fracInterval.scaledObjective
      fracInterval.positiveFeasible := by
    refine ⟨by norm_num [positiveFeasible, scaledFeasible, fracInterval], fun p h => ?_⟩
    have hrow := h.1.1 true
    have hnorm := h.1.2.2.1
    norm_num [scaledObjective_apply, fracInterval] at hrow hnorm ⊢
    linarith
  have hr : recover ((2 / 3, 1 / 3) : ℝ × ℝ) = 2 := by norm_num [recover]
  have hx := (fracInterval.mem_minimizers_positiveFeasible_iff.mp hp).2
  rw [hr] at hx
  refine ⟨hs, hp, hr, hx, ?_⟩
  rw [(mem_minimizers_iff_optimalValue.mp hx).2]
  norm_num [objective, fracInterval]

private noncomputable def fracEquality : LinearFractional ℝ Empty Unit where
  G := 0
  h := 0
  A _ := LinearMap.id
  b _ := 2
  c := LinearMap.id
  d := 1
  e := LinearMap.id
  f := 3

/-- A nonzero equality right side scales along with both affine constants. -/
theorem fractional_affine_equality :
    fracEquality.feasible = {2} ∧
    fracEquality.lift 2 = (2 / 5, 1 / 5) ∧
    ((2 / 5, 1 / 5) : ℝ × ℝ) ∈ minimizers fracEquality.scaledObjective
      fracEquality.scaledFeasible ∧
    fracEquality.scaledObjective (2 / 5, 1 / 5) = 3 / 5 := by
  have hs : fracEquality.feasible = {2} := by
    ext x
    simp [fracEquality, feasible]
    intro hx
    norm_num [hx]
  have hl : fracEquality.lift 2 = (2 / 5, 1 / 5) := by norm_num [lift, fracEquality]
  have hx : (2 : ℝ) ∈ minimizers fracEquality.objective fracEquality.feasible := by
    simp [hs, mem_minimizers_iff, isMinOn_iff]
  refine ⟨hs, hl, hl ▸ fracEquality.lift_mem_minimizers hx, ?_⟩
  norm_num [scaledObjective_apply, fracEquality]

private noncomputable def fracNoRows : LinearFractional ℝ Empty Empty where
  G := 0
  h := 0
  A := 0
  b := 0
  c := 0
  d := -1
  e := LinearMap.id
  f := 0

/-- With no rows, `-1 / x` still excludes `x = 0`, despite totalized division.
The nonnegative-scale LP has the same infinite infimum as the original problem. -/
theorem fractional_zero_denominator :
    fracNoRows.objective 0 = 0 ∧ fracNoRows.feasible = Ioi 0 ∧
    (0 : ℝ) ∉ fracNoRows.feasible ∧
    optimalValue fracNoRows.objective fracNoRows.feasible = ⊥ ∧
    optimalValue fracNoRows.scaledObjective fracNoRows.scaledFeasible = ⊥ := by
  have hs : fracNoRows.feasible = Ioi 0 := by ext; simp [fracNoRows, feasible]
  have hne : fracNoRows.feasible.Nonempty := ⟨1, by simp [hs]⟩
  have hval : optimalValue fracNoRows.scaledObjective fracNoRows.scaledFeasible = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra! h
    obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hp : (1, max (-r) 0) ∈ fracNoRows.scaledFeasible := by
      simp [scaledFeasible, fracNoRows]
    have hlt := EReal.coe_lt_coe_iff.mp (hr.trans_le (optimalValue_le _ hp))
    simp [scaledObjective_apply, fracNoRows] at hlt
    linarith [le_max_left (-r) 0]
  exact ⟨by simp [fracNoRows, objective], hs, by simp [hs],
    (fracNoRows.optimalValue_scaledFeasible hne).symm.trans hval, hval⟩

private noncomputable def fracRay : LinearFractional ℝ Unit Empty where
  G _ := -LinearMap.id
  h := 0
  A := 0
  b := 0
  c := 0
  d := 1
  e := LinearMap.id
  f := 1

/-- The infimum of `1 / (x + 1)` on the nonnegative ray is not attained. The LP
attains zero, but dividing its optimizer by zero does not preserve the objective. -/
theorem fractional_zero_scale :
    fracRay.feasible = Ici 0 ∧
    fracRay.scaledFeasible = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} ∧
    (1, 0) ∈ minimizers fracRay.scaledObjective fracRay.scaledFeasible ∧
    fracRay.scaledObjective (1, 0) = 0 ∧ fracRay.objective (recover (1, 0)) = 1 ∧
    optimalValue fracRay.objective fracRay.feasible = 0 ∧
    minimizers fracRay.objective fracRay.feasible = ∅ := by
  have hs : fracRay.feasible = Ici 0 := by
    ext x
    simp [fracRay, feasible]
    intro hx
    linarith
  have ht : fracRay.scaledFeasible = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} := by
    ext p
    simp [fracRay, scaledFeasible, and_comm]
  have hp : (1, 0) ∈ minimizers fracRay.scaledObjective fracRay.scaledFeasible := by
    refine ⟨by simp [ht], fun p h => ?_⟩
    simpa [scaledObjective_apply, fracRay] using h.2.2.2
  have hz : fracRay.scaledObjective (1, 0) = 0 := by simp [scaledObjective_apply, fracRay]
  have hval : optimalValue fracRay.objective fracRay.feasible = 0 := by
    rw [← fracRay.optimalValue_scaledFeasible ⟨0, by simp [hs]⟩,
      (mem_minimizers_iff_optimalValue.mp hp).2, hz, EReal.coe_zero]
  refine ⟨hs, ht, hp, hz, by simp [fracRay, objective, recover], hval,
    eq_empty_of_forall_notMem fun x hx => ?_⟩
  have hpos : 0 < fracRay.objective x :=
    div_pos (by simp [fracRay]) hx.1.2.2
  have hzero := (mem_minimizers_iff_optimalValue.mp hx).2
  rw [hval, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hzero
  exact hpos.ne hzero

private noncomputable def fracImpossible : LinearFractional ℝ Unit Empty where
  G := 0
  h _ := -1
  A := 0
  b := 0
  c := 0
  d := 1
  e := LinearMap.id
  f := 0

/-- For `1 / x` with the impossible row `0 ≤ -1`, scale zero erases the
contradiction. The original feasibility hypothesis cannot be removed. -/
theorem fractional_infeasible :
    fracImpossible.feasible = ∅ ∧ fracImpossible.positiveFeasible = ∅ ∧
    (1, 0) ∈ fracImpossible.scaledFeasible ∧
    optimalValue fracImpossible.objective fracImpossible.feasible = ⊤ ∧
    optimalValue fracImpossible.scaledObjective fracImpossible.scaledFeasible = 0 := by
  have hs : fracImpossible.feasible = ∅ := by ext; norm_num [fracImpossible, feasible]
  have ht : fracImpossible.positiveFeasible = ∅ := by
    rw [← not_nonempty_iff_eq_empty, fracImpossible.positiveFeasible_nonempty_iff, hs]
    simp
  have hp : (1, 0) ∈ fracImpossible.scaledFeasible := by simp [fracImpossible, scaledFeasible]
  refine ⟨hs, ht, hp, by simp [hs], le_antisymm ?_ ?_⟩
  · simpa [fracImpossible, scaledObjective_apply] using
      optimalValue_le fracImpossible.scaledObjective hp
  · refine le_optimalValue_iff.mpr fun p h => ?_
    simpa [scaledObjective_apply, fracImpossible] using h.2.2.2

end Optimlib.Examples

#print axioms Optimlib.LinearFractional
#print axioms Optimlib.LinearFractional.feasible
#print axioms Optimlib.LinearFractional.objective
#print axioms Optimlib.LinearFractional.scaledFeasible
#print axioms Optimlib.LinearFractional.positiveFeasible
#print axioms Optimlib.LinearFractional.scaledObjective
#print axioms Optimlib.LinearFractional.scaledObjective_apply
#print axioms Optimlib.LinearFractional.convex_scaledFeasible
#print axioms Optimlib.LinearFractional.lift
#print axioms Optimlib.LinearFractional.recover
#print axioms Optimlib.LinearFractional.lift_mem_positiveFeasible
#print axioms Optimlib.LinearFractional.recover_lift
#print axioms Optimlib.LinearFractional.scaledObjective_lift
#print axioms Optimlib.LinearFractional.recover_mem_feasible
#print axioms Optimlib.LinearFractional.lift_recover
#print axioms Optimlib.LinearFractional.objective_recover
#print axioms Optimlib.LinearFractional.recover_image
#print axioms Optimlib.LinearFractional.positiveFeasible_nonempty_iff
#print axioms Optimlib.LinearFractional.values_positiveFeasible
#print axioms Optimlib.LinearFractional.optimalValue_positiveFeasible
#print axioms Optimlib.LinearFractional.mem_minimizers_positiveFeasible_iff
#print axioms Optimlib.LinearFractional.scaledObjective_segment
#print axioms Optimlib.LinearFractional.optimalValue_scaledFeasible_eq_positive
#print axioms Optimlib.LinearFractional.optimalValue_scaledFeasible
#print axioms Optimlib.LinearFractional.mem_minimizers_scaledFeasible_iff
#print axioms Optimlib.LinearFractional.lift_mem_minimizers
#print axioms Optimlib.LinearFractional.minimizers_nonempty_iff
#print axioms Optimlib.Examples.fractional_interval
#print axioms Optimlib.Examples.fractional_affine_equality
#print axioms Optimlib.Examples.fractional_zero_denominator
#print axioms Optimlib.Examples.fractional_zero_scale
#print axioms Optimlib.Examples.fractional_infeasible
