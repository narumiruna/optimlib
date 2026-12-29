/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

open BranchTree

/-- Two items of weight two, with profits three and two. Capacity is three. -/
def knapsackPick (a b : ℤ) (i : Bool) : ℤ := if i then b else a

def knapsackDomain : Finset (Bool → ℤ) :=
  {knapsackPick 0 0, knapsackPick 0 1, knapsackPick 1 0}

noncomputable def knapsackCost (x : Bool → ℝ) : ℝ := -(3 * x false + 2 * x true)

def knapsackRelaxation : Set (Bool → ℝ) :=
  {x | x false ∈ Set.Icc 0 1 ∧ x true ∈ Set.Icc 0 1 ∧ 2 * x false + 2 * x true ≤ 3}

/-- Enumerating the four binary vectors excludes just the overweight pair. -/
theorem knapsack_feasible_iff (x : Bool → ℤ) :
    x ∈ knapsackDomain ↔ (x false = 0 ∨ x false = 1) ∧ (x true = 0 ∨ x true = 1) ∧
      2 * x false + 2 * x true ≤ 3 := by
  simp only [knapsackDomain, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> norm_num [knapsackPick]
  · rintro ⟨ha, hb, hcap⟩
    have hx : x = knapsackPick (x false) (x true) := by funext i; cases i <;> rfl
    rw [hx]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> first | tauto | omega

theorem knapsack_relaxation : IsIntegerRelaxation knapsackDomain knapsackRelaxation := by
  intro x hx
  simp only [knapsackDomain, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [knapsackRelaxation, integerPoint, knapsackPick]

/-- Exhaustive comparison gives the unique best binary choice. -/
theorem knapsack_enumeration :
    minimizers (knapsackCost ∘ integerPoint) knapsackDomain = {knapsackPick 1 0} := by
  have hm : knapsackPick 1 0 ∈ minimizers (knapsackCost ∘ integerPoint) knapsackDomain := by
    refine ⟨by simp [knapsackDomain], fun y hy => ?_⟩
    simp only [Finset.mem_coe, knapsackDomain, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num [knapsackCost, integerPoint, knapsackPick]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hm, fun x hx => ?_⟩
  have heq := eq_of_mem_minimizers hx hm
  have h := hx.1
  simp only [Finset.mem_coe, knapsackDomain, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · norm_num [knapsackCost, integerPoint, knapsackPick] at heq
  · norm_num [knapsackCost, integerPoint, knapsackPick] at heq
  · rfl

/-- Taking half the second item gives profit four, strictly above the integer optimum three. -/
theorem knapsack_fractional_gap :
    (fun i : Bool => if i then (1 / 2 : ℝ) else 1) ∈ minimizers knapsackCost knapsackRelaxation ∧
      optimalValue knapsackCost knapsackRelaxation <
        optimalValue (knapsackCost ∘ integerPoint) knapsackDomain := by
  have hf : (fun i : Bool => if i then (1 / 2 : ℝ) else 1) ∈
      minimizers knapsackCost knapsackRelaxation := by
    refine ⟨by norm_num [knapsackRelaxation], fun x hx => ?_⟩
    norm_num [knapsackCost]
    linarith [hx.1.2, hx.2.2]
  have hi : knapsackPick 1 0 ∈ minimizers (knapsackCost ∘ integerPoint) knapsackDomain := by
    rw [knapsack_enumeration]; rfl
  refine ⟨hf, ?_⟩
  rw [(mem_minimizers_iff_optimalValue.mp hf).2, (mem_minimizers_iff_optimalValue.mp hi).2,
    EReal.coe_lt_coe_iff]
  norm_num [knapsackCost, integerPoint, knapsackPick]

/-- The relaxed optimum and a feasible incumbent bracket the attainable integer minimum. -/
theorem knapsack_bounds :
    (minimizers (knapsackCost ∘ integerPoint) knapsackDomain).Nonempty ∧
      ((-4 : ℝ) : EReal) ≤ optimalValue (knapsackCost ∘ integerPoint) knapsackDomain ∧
      optimalValue (knapsackCost ∘ integerPoint) knapsackDomain ≤ ((-3 : ℝ) : EReal) := by
  have hx : knapsackPick 1 0 ∈ knapsackDomain := by simp [knapsackDomain]
  refine ⟨minimizers_nonempty_of_finset _ ⟨_, hx⟩, ?_⟩
  have hb := knapsack_relaxation.bounds knapsackCost hx
  rw [(mem_minimizers_iff_optimalValue.mp knapsack_fractional_gap.1).2] at hb
  norm_num [knapsackCost, integerPoint, knapsackPick] at hb ⊢
  exact hb

/-- The valid cut `x₀ + x₁ ≤ 1` closes the gap. -/
theorem knapsack_zero_gap :
    knapsackPick 1 0 ∈ minimizers (knapsackCost ∘ integerPoint) knapsackDomain := by
  let R := knapsackRelaxation ∩ {x | x false + x true ≤ 1}
  have hr : IsIntegerRelaxation knapsackDomain R := by
    intro x hx
    refine ⟨knapsack_relaxation x hx, ?_⟩
    simp only [knapsackDomain, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [integerPoint, knapsackPick]
  have hb : ((-3 : ℝ) : EReal) ≤ optimalValue knapsackCost R := by
    refine le_optimalValue_iff.mpr fun x hx => EReal.coe_le_coe ?_
    have hcut : x false + x true ≤ 1 := hx.2
    unfold knapsackCost
    linarith only [hx.1.1.2, hcut]
  exact (hr.optimal_of_gap_eq_zero (by simp [knapsackDomain]) hb
    (by norm_num [knapsackCost, integerPoint, knapsackPick])).1

/-- First try the second item. The parameter bounds the branch containing the first. -/
noncomputable def knapsackTree (b : ℝ) : BranchTree (Bool → ℤ) :=
  .split (-4) (.point (knapsackPick 0 1))
    (.split b (.point (knapsackPick 1 0)) (.split 0 (.point (knapsackPick 0 0)) .infeasible))

theorem knapsack_cover (b : ℝ) : (knapsackTree b).Covers knapsackDomain := by
  unfold Covers
  ext x
  simp [knapsackTree, points, knapsackDomain, or_comm]

theorem knapsack_valid_bounds : (knapsackTree (-3)).ValidBounds (knapsackCost ∘ integerPoint) := by
  norm_num [knapsackTree, ValidBounds, points, or_imp, forall_and, knapsackCost, integerPoint,
    knapsackPick]

/-- Search visits five of seven nodes and agrees with independent enumeration. -/
theorem knapsack_branchAndBound :
    (knapsackTree (-3)).nodes = 7 ∧
      (knapsackTree (-3)).search (knapsackCost ∘ integerPoint) none = (some (knapsackPick 1 0), 5) ∧
      ∀ x, branchAndBound (knapsackCost ∘ integerPoint) (knapsackTree (-3)) = some x ↔
        x ∈ minimizers (knapsackCost ∘ integerPoint) knapsackDomain := by
  have hs : (knapsackTree (-3)).search (knapsackCost ∘ integerPoint) none =
      (some (knapsackPick 1 0), 5) := by
    norm_num [knapsackTree, search, CanPrune, knapsackCost, integerPoint, knapsackPick]
  refine ⟨rfl, hs, fun x => ?_⟩
  simp [branchAndBound, hs, knapsack_enumeration, eq_comm]

/-- Raising a lower bound to the current cost prunes the true optimum. -/
theorem knapsack_wrong_pruning :
    ¬(knapsackTree (-2)).ValidBounds (knapsackCost ∘ integerPoint) ∧
      branchAndBound (knapsackCost ∘ integerPoint) (knapsackTree (-2)) = some (knapsackPick 0 1) ∧
      knapsackPick 0 1 ∉ minimizers (knapsackCost ∘ integerPoint) knapsackDomain := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [knapsackTree, ValidBounds, points, or_imp, forall_and, knapsackCost, integerPoint,
      knapsackPick]
  · norm_num [branchAndBound, knapsackTree, search, CanPrune, knapsackCost, integerPoint,
      knapsackPick]
  · rw [knapsack_enumeration, Set.mem_singleton_iff]
    intro heq
    have h := congrFun heq false
    norm_num [knapsackPick] at h

theorem branchAndBound_infeasible (S : Set ℤ)
    (hc : (split 0 infeasible infeasible).Covers S) :
    S = ∅ ∧ branchAndBound (fun x : ℤ => (x : ℝ)) (split 0 infeasible infeasible) = none := by
  have hv : (split 0 infeasible infeasible).ValidBounds (fun x : ℤ => (x : ℝ)) := by
    simp [ValidBounds, points]
  rcases branchAndBound_correct hc hv with ⟨x, _, hx⟩ | h
  · simp [branchAndBound, search, CanPrune] at hx
  · exact h

end Optimlib.Examples

#print axioms Optimlib.minimizers_nonempty_of_finset
#print axioms Optimlib.integerPoint
#print axioms Optimlib.IsIntegerRelaxation
#print axioms Optimlib.IsIntegerRelaxation.optimalValue_le_integer
#print axioms Optimlib.IsIntegerRelaxation.bounds
#print axioms Optimlib.IsIntegerRelaxation.lowerBound
#print axioms Optimlib.IsIntegerRelaxation.optimal_of_gap_eq_zero
#print axioms Optimlib.BranchTree
#print axioms Optimlib.BranchTree.points
#print axioms Optimlib.BranchTree.Covers
#print axioms Optimlib.BranchTree.points_finite
#print axioms Optimlib.BranchTree.ValidBounds
#print axioms Optimlib.BranchTree.exists_cover_iff_finite
#print axioms Optimlib.BranchTree.CanPrune
#print axioms Optimlib.BranchTree.nodes
#print axioms Optimlib.BranchTree.nodes_decrease
#print axioms Optimlib.BranchTree.search
#print axioms Optimlib.BranchTree.search_visits_le_nodes
#print axioms Optimlib.BranchTree.IsResult
#print axioms Optimlib.BranchTree.IsResult.prune
#print axioms Optimlib.BranchTree.search_correct
#print axioms Optimlib.branchAndBound
#print axioms Optimlib.branchAndBound_correct
#print axioms Optimlib.Examples.knapsackPick
#print axioms Optimlib.Examples.knapsackDomain
#print axioms Optimlib.Examples.knapsackCost
#print axioms Optimlib.Examples.knapsackRelaxation
#print axioms Optimlib.Examples.knapsack_feasible_iff
#print axioms Optimlib.Examples.knapsack_relaxation
#print axioms Optimlib.Examples.knapsack_enumeration
#print axioms Optimlib.Examples.knapsack_fractional_gap
#print axioms Optimlib.Examples.knapsack_bounds
#print axioms Optimlib.Examples.knapsack_zero_gap
#print axioms Optimlib.Examples.knapsackTree
#print axioms Optimlib.Examples.knapsack_cover
#print axioms Optimlib.Examples.knapsack_valid_bounds
#print axioms Optimlib.Examples.knapsack_branchAndBound
#print axioms Optimlib.Examples.knapsack_wrong_pruning
#print axioms Optimlib.Examples.branchAndBound_infeasible
