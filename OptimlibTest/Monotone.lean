/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

/-- The one-pair graph is monotone but has no resolvent value at `1`. -/
theorem monotone_resolvent_can_be_empty :
    let A := fun x : ℝ => {u : ℝ | x = 0 ∧ u = 0}
    IsMonotoneGraph A ∧ 0 ∈ A 0 ∧ resolvent A 1 1 = ∅ := by
  intro A
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · rintro x y u v ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp
  · ext x
    simp [resolvent, A]
    rintro rfl
    exact one_ne_zero

/-- For the constant graph `{1}` and the normal cone to `{0}`, the step length `2`
lifts the solution `0` to the fixed point `2`. The two resolvents are different. -/
theorem douglasRachford_translation_projection :
    let J := fun z : ℝ => z - 2
    let K := fun _ : ℝ => (0 : ℝ)
    douglasRachford J K 2 = 2 ∧ J 2 = 0 := by
  intro J K
  let A := fun _ : ℝ => ({1} : Set ℝ)
  let B := fun x : ℝ => {_u : ℝ | x = 0}
  have ht : (0 : ℝ) < 2 := by norm_num
  have hJ (z : ℝ) : resolvent A 2 z = {J z} := by
    ext x
    simp only [mem_resolvent_iff ht, A, J, Set.mem_singleton_iff, smul_eq_mul]
    constructor <;> intro h <;> linarith
  have hK (z : ℝ) : resolvent B 2 z = {K z} := by
    ext x
    rw [mem_resolvent_iff ht]
    rfl
  apply (douglasRachford_fixedPoint_iff ht hJ hK 2 0).mpr
  norm_num [A, B]

local notation "absE" => (fun y : ℝ => Real.toEReal |y|)

private theorem absE_proper : IsProperFunction absE :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private theorem absE_convex : Convex ℝ (realEpigraph absE) := by
  simpa only [realEpigraph, Set.mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
    using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph

private theorem absE_continuous : Continuous absE := continuous_coe_real_ereal.comp continuous_abs

/-- Soft thresholding supplies the unique value of the resolvent. -/
theorem monotone_abs_resolvent :
    IsMonotoneGraph (convexSubdiff absE) ∧ resolvent (convexSubdiff absE) 2 3 = {1} := by
  refine ⟨isMonotoneGraph_convexSubdiff _, ?_⟩
  rw [resolvent_convexSubdiff absE_proper absE_convex absE_continuous.lowerSemicontinuous
    (by norm_num)]
  norm_num [prox_abs (by norm_num : (0 : ℝ) < 2), softThreshold]

/-- The reflected value is `-1` whereas the proximal point is `0`. -/
theorem reflected_resolvent_ne_prox :
    reflectedResolvent (prox absE 2) 1 = -1 ∧ prox absE 2 1 = 0 ∧
    reflectedResolvent (prox absE 2) 1 ≠ prox absE 2 1 := by
  norm_num [reflectedResolvent, prox_abs (by norm_num : (0 : ℝ) < 2), softThreshold]

/-- For `|x| + |x|`, the shadow minimizes the objective but the fixed point does not. -/
theorem douglasRachford_abs_shadow :
    douglasRachford (prox absE 2) (prox absE 2) 1 = 1 ∧
    IsMinOn (absE + absE) Set.univ (prox absE 2 1) ∧ ¬ IsMinOn (absE + absE) Set.univ 1 := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have hz : douglasRachford (prox absE 2) (prox absE 2) 1 = 1 := by
    norm_num [douglasRachford, reflectedResolvent, prox_abs ht, softThreshold]
  have hl := absE_continuous.lowerSemicontinuous
  refine ⟨hz, isMinOn_add_of_douglasRachford_fixedPoint absE_proper absE_proper absE_convex
    absE_convex hl hl ht hz, fun h => ?_⟩
  have hle := isMinOn_univ_iff.mp h 0
  simp only [Pi.add_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  norm_num at hle

/-- The minimizer at zero lifts to a fixed point for every positive step. -/
theorem douglasRachford_abs_lift {t : ℝ} (ht : 0 < t) :
    ∃ z, douglasRachford (prox absE t) (prox absE t) z = z ∧ prox absE t z = 0 := by
  have hl := absE_continuous.lowerSemicontinuous
  apply (isMinOn_add_iff_exists_douglasRachford_fixedPoint absE_proper absE_proper absE_convex
    absE_convex hl hl ht ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, absE_continuous.continuousAt⟩
    0).mp
  rw [isMinOn_univ_iff]
  intro x
  simp only [Pi.add_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, abs_zero, add_zero]
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end Optimlib.Examples

#print axioms Optimlib.IsMonotoneGraph
#print axioms Optimlib.resolvent
#print axioms Optimlib.mem_resolvent_iff
#print axioms Optimlib.IsMonotoneGraph.resolvent_subsingleton
#print axioms Optimlib.isMonotoneGraph_convexSubdiff
#print axioms Optimlib.reflectedResolvent
#print axioms Optimlib.douglasRachford
#print axioms Optimlib.douglasRachford_fixedPoint_iff
#print axioms Optimlib.zero_mem_add_iff_exists_douglasRachford_fixedPoint
#print axioms Optimlib.resolvent_convexSubdiff
#print axioms Optimlib.isMinOn_add_of_douglasRachford_fixedPoint
#print axioms Optimlib.isMinOn_add_iff_exists_douglasRachford_fixedPoint
#print axioms Optimlib.Examples.monotone_resolvent_can_be_empty
#print axioms Optimlib.Examples.douglasRachford_translation_projection
#print axioms Optimlib.Examples.monotone_abs_resolvent
#print axioms Optimlib.Examples.reflected_resolvent_ne_prox
#print axioms Optimlib.Examples.douglasRachford_abs_shadow
#print axioms Optimlib.Examples.douglasRachford_abs_lift
