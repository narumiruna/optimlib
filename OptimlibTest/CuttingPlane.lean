/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Cutting the two-item knapsack

Half of the capacity row yields an integer normal. Half of a box row does not:
rounding that bound would prune the best integer choice.
-/

set_option autoImplicit false

namespace Optimlib.Examples.CuttingPlane

open Matrix BranchTree

/-- Two items weigh two each and have profits three and two. -/
def relaxation : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 ∧ 2 * x 0 + 2 * x 1 ≤ 3}

noncomputable def cost (x : Fin 2 → ℝ) : ℝ := -3 * x 0 - 2 * x 1

def candidates : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1], ![1, 0]}

/-- The list is exhaustive, not just a subset of the feasible integer points. -/
theorem integer_domain : integerPoint ⁻¹' relaxation = (candidates : Set (Fin 2 → ℤ)) := by
  ext z
  simp [relaxation, Set.mem_Icc, integerPoint, candidates, funext_iff, Fin.forall_fin_two]
  norm_cast
  omega

theorem keeps_candidates : IsIntegerRelaxation candidates relaxation := by
  intro z hz
  change z ∈ integerPoint ⁻¹' relaxation
  rw [integer_domain]
  exact hz

noncomputable def capacity : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ => ![2, 2]

noncomputable def half : Unit → ℝ := fun _ => 1 / 2

noncomputable def tightened : Set (Fin 2 → ℝ) := relaxation ∩ cgCut capacity (fun _ => 3) half

theorem capacity_row (x : Fin 2 → ℝ) (hx : x ∈ relaxation) :
    capacity *ᵥ x ≤ fun _ => 3 := by
  intro i
  simpa [capacity, mulVec, dotProduct, Fin.sum_univ_two] using hx.2.2

theorem half_nonneg : 0 ≤ half := by intro i; norm_num [half]

theorem integral_normal : half ᵥ* capacity ∈ Set.range integerPoint := by
  refine ⟨![1, 1], ?_⟩
  norm_num [funext_iff, Fin.forall_fin_two, integerPoint, half, capacity, vecMul, dotProduct]

/-- The right side is the floor of `3/2`. -/
theorem capacity_cut_iff (x : Fin 2 → ℝ) :
    x ∈ cgCut capacity (fun _ => 3) half ↔ x 0 + x 1 ≤ 1 := by
  norm_num [cgCut, capacity, half, vecMul, dotProduct, Fin.sum_univ_two]

theorem cut_integer_domain : integerPoint ⁻¹' tightened = (candidates : Set (Fin 2 → ℤ)) :=
  (integerPoint_preimage_inter_cgCut capacity_row half_nonneg integral_normal).trans integer_domain

theorem cut_keeps_candidates : IsIntegerRelaxation candidates tightened :=
  keeps_candidates.inter_cgCut capacity_row half_nonneg integral_normal

/-- Before rounding, taking half the second item is optimal. -/
theorem fractional_minimum : ![1, 1 / 2] ∈ minimizers cost relaxation := by
  refine ⟨by norm_num [relaxation], fun x hx => ?_⟩
  norm_num [cost]
  linarith only [hx.1.2, hx.2.2]

theorem fractional_excluded : ![1, 1 / 2] ∉ tightened := by
  intro h
  have := (capacity_cut_iff _).mp h.2
  norm_num at this

/-- The cut keeps the first item alone, and this point attains the new LP minimum. -/
theorem cut_minimum : integerPoint ![1, 0] ∈ minimizers cost tightened := by
  have hp : integerPoint ![1, 0] ∈ relaxation := by norm_num [relaxation, integerPoint]
  refine ⟨⟨hp, cgCut_valid half_nonneg integral_normal (capacity_row _ hp)⟩, fun x hx => ?_⟩
  norm_num [cost, integerPoint]
  linarith only [hx.1.1.2, (capacity_cut_iff x).mp hx.2]

theorem strict_improvement :
    optimalValue cost relaxation = ((-4 : ℝ) : EReal) ∧
      optimalValue cost tightened = ((-3 : ℝ) : EReal) ∧
      optimalValue cost relaxation < optimalValue cost tightened := by
  rw [(mem_minimizers_iff_optimalValue.mp fractional_minimum).2,
    (mem_minimizers_iff_optimalValue.mp cut_minimum).2, EReal.coe_lt_coe_iff]
  norm_num [cost, integerPoint]

theorem integer_minimum : ![1, 0] ∈ minimizers (cost ∘ integerPoint) candidates :=
  (cut_keeps_candidates.optimal_of_gap_eq_zero (by simp [candidates]) strict_improvement.2.1.ge
    (by norm_num [cost, integerPoint])).1

/-- Removing the same fractional point cannot improve the zero objective. -/
theorem zero_cost_no_improvement : tightened ⊂ relaxation ∧
    optimalValue (fun _ => 0) tightened = optimalValue (fun _ => 0) relaxation := by
  refine ⟨⟨Set.inter_subset_left, fun h => fractional_excluded (h fractional_minimum.1)⟩,
    le_antisymm ?_ (cgCut_bounds capacity_row half_nonneg integral_normal _).1⟩
  exact le_optimalValue_iff.mpr fun _ _ => optimalValue_le _ cut_minimum.1

/-- Try the second item first, then apply `b` to the other two candidates. -/
noncomputable def tree (b : ℝ) : BranchTree (Fin 2 → ℤ) :=
  .split (-4) (.point ![0, 1]) (.split b (.point ![1, 0]) (.point ![0, 0]))

theorem covers (b : ℝ) : (tree b).Covers candidates := by
  unfold Covers
  ext z
  simp [tree, points, candidates, or_comm]

/-- The original LP certifies the root, and the cut LP certifies its right child. -/
theorem valid_bounds : (tree (-3)).ValidBounds (cost ∘ integerPoint) := by
  have hmem : ∀ z ∈ (tree (-3)).points, z ∈ candidates := by
    rw [show (tree (-3)).points = candidates from covers _]
    exact fun _ hz => hz
  exact ⟨fun z hz => keeps_candidates.lowerBound strict_improvement.1.ge (hmem z hz), trivial,
    fun z hz => cut_keeps_candidates.lowerBound strict_improvement.2.1.ge (hmem z (.inr hz)),
    trivial, trivial⟩

theorem valid_search : branchAndBound (cost ∘ integerPoint) (tree (-3)) = some ![1, 0] := by
  norm_num [branchAndBound, tree, search, CanPrune, cost, integerPoint]

noncomputable def boxRow : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ => ![1, 0]

noncomputable def invalid : Set (Fin 2 → ℝ) := relaxation ∩ cgCut boxRow (fun _ => 1) half

theorem box_row (x : Fin 2 → ℝ) (hx : x ∈ relaxation) : boxRow *ᵥ x ≤ fun _ => 1 := by
  intro i
  simpa [boxRow, mulVec, dotProduct, Fin.sum_univ_two] using hx.1.2

/-- Half of `x ≤ 1` has a fractional normal. Rounding the right side loses the integer optimum. -/
theorem fractional_normal_fails : half ᵥ* boxRow ∉ Set.range integerPoint ∧
    integerPoint ![1, 0] ∈ relaxation ∧ integerPoint ![1, 0] ∉ invalid ∧
    ¬IsIntegerRelaxation candidates invalid := by
  have hp := cut_minimum.1.1
  have hout : integerPoint ![1, 0] ∉ cgCut boxRow (fun _ => 1) half := by
    norm_num [cgCut, half, boxRow, vecMul, dotProduct, Fin.sum_univ_two, integerPoint]
  exact ⟨fun ha => hout (cgCut_valid half_nonneg ha (box_row _ hp)), hp, fun h => hout h.2,
    fun h => hout (h ![1, 0] (by simp [candidates])).2⟩

/-- An integer normal alone does not suffice if the multiplier is negative. -/
theorem negative_multiplier_fails :
    (fun _ => (-1 : ℝ)) ᵥ* boxRow ∈ Set.range integerPoint ∧
      integerPoint ![0, 1] ∈ relaxation ∧
      integerPoint ![0, 1] ∉ cgCut boxRow (fun _ => 1) (fun _ => -1) := by
  refine ⟨⟨![-1, 0], ?_⟩, ?_, ?_⟩ <;>
    norm_num [funext_iff, Fin.forall_fin_two, integerPoint, relaxation, cgCut, boxRow,
      vecMul, dotProduct, Fin.sum_univ_two]

/-- The invalid cut has LP minimum `-2`, strictly above the integer minimum `-3`. -/
theorem invalid_value : optimalValue cost invalid = ((-2 : ℝ) : EReal) ∧
    optimalValue (cost ∘ integerPoint) candidates < optimalValue cost invalid := by
  have hm : integerPoint ![0, 1] ∈ minimizers cost invalid := by
    refine ⟨by norm_num [invalid, relaxation, cgCut, boxRow, half, integerPoint, vecMul,
      dotProduct, Fin.sum_univ_two], fun x hx => ?_⟩
    have h := hx.2
    norm_num [cgCut, boxRow, half, vecMul, dotProduct, Fin.sum_univ_two] at h
    norm_num [integerPoint, cost]
    linarith only [h, hx.1.2.1.2]
  rw [(mem_minimizers_iff_optimalValue.mp hm).2,
    (mem_minimizers_iff_optimalValue.mp integer_minimum).2, EReal.coe_lt_coe_iff]
  norm_num [cost, integerPoint]

/-- The spurious bound ties the incumbent and wrongly prunes the first item. -/
theorem wrong_pruning : ¬(tree (-2)).ValidBounds (cost ∘ integerPoint) ∧
    branchAndBound (cost ∘ integerPoint) (tree (-2)) = some ![0, 1] ∧
    ![0, 1] ∉ minimizers (cost ∘ integerPoint) candidates := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := h.2.2.1 ![1, 0] (Or.inl rfl)
    norm_num [cost, integerPoint] at this
  · norm_num [branchAndBound, tree, search, CanPrune, cost, integerPoint]
  · intro h
    have := h.2 integer_minimum.1
    norm_num [cost, integerPoint] at this

end Optimlib.Examples.CuttingPlane

#print axioms Optimlib.cgCut
#print axioms Optimlib.cgCut_valid
#print axioms Optimlib.integerPoint_preimage_inter_cgCut
#print axioms Optimlib.cgCut_bounds
#print axioms Optimlib.IsIntegerRelaxation.inter_cgCut
#print axioms Optimlib.Examples.CuttingPlane.relaxation
#print axioms Optimlib.Examples.CuttingPlane.cost
#print axioms Optimlib.Examples.CuttingPlane.candidates
#print axioms Optimlib.Examples.CuttingPlane.integer_domain
#print axioms Optimlib.Examples.CuttingPlane.keeps_candidates
#print axioms Optimlib.Examples.CuttingPlane.capacity
#print axioms Optimlib.Examples.CuttingPlane.half
#print axioms Optimlib.Examples.CuttingPlane.tightened
#print axioms Optimlib.Examples.CuttingPlane.capacity_row
#print axioms Optimlib.Examples.CuttingPlane.half_nonneg
#print axioms Optimlib.Examples.CuttingPlane.integral_normal
#print axioms Optimlib.Examples.CuttingPlane.capacity_cut_iff
#print axioms Optimlib.Examples.CuttingPlane.cut_integer_domain
#print axioms Optimlib.Examples.CuttingPlane.cut_keeps_candidates
#print axioms Optimlib.Examples.CuttingPlane.fractional_minimum
#print axioms Optimlib.Examples.CuttingPlane.fractional_excluded
#print axioms Optimlib.Examples.CuttingPlane.cut_minimum
#print axioms Optimlib.Examples.CuttingPlane.strict_improvement
#print axioms Optimlib.Examples.CuttingPlane.integer_minimum
#print axioms Optimlib.Examples.CuttingPlane.zero_cost_no_improvement
#print axioms Optimlib.Examples.CuttingPlane.tree
#print axioms Optimlib.Examples.CuttingPlane.covers
#print axioms Optimlib.Examples.CuttingPlane.valid_bounds
#print axioms Optimlib.Examples.CuttingPlane.valid_search
#print axioms Optimlib.Examples.CuttingPlane.boxRow
#print axioms Optimlib.Examples.CuttingPlane.invalid
#print axioms Optimlib.Examples.CuttingPlane.box_row
#print axioms Optimlib.Examples.CuttingPlane.fractional_normal_fails
#print axioms Optimlib.Examples.CuttingPlane.negative_multiplier_fails
#print axioms Optimlib.Examples.CuttingPlane.invalid_value
#print axioms Optimlib.Examples.CuttingPlane.wrong_pruning
