/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Restricted assignments and a shared-neighbor obstruction
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.Assignment

open IntegerPolyhedron

/-- Only the pairs `(0,false)` and `(1,true)` are available. -/
def pairs : Set (Fin 2 × Bool) := {e | e.2 = finTwoEquiv e.1}

theorem unique_integer :
    Z (assignmentFeasible pairs) = {matchingVector finTwoEquiv} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨IsPerfectMatching.matchingVector_mem (fun _ => rfl), fun z hz => ?_⟩
  obtain ⟨σ, ⟨hσ, rfl⟩, _⟩ := mem_Z_assignmentFeasible_iff.mp hz
  exact congrArg matchingVector (Equiv.ext hσ)

/-- Costs on forbidden edges cannot alter the optimum, even if negative. -/
theorem forced_optimum (c : EuclideanSpace ℝ (Fin 2 × Bool)) :
    ι (matchingVector finTwoEquiv) ∈ minimizers (fun x => ⟪c, x⟫) (assignmentFeasible pairs) ∧
    optimalValue (fun z => ⟪c, ι z⟫) (Z (assignmentFeasible pairs)) =
      ((c (0, false) + c (1, true) : ℝ) : EReal) := by
  have h : IsPerfectMatching pairs finTwoEquiv := fun _ => rfl
  obtain ⟨σ, hσ, hm⟩ := exists_perfectMatching_minimizer c
    (assignmentFeasible_nonempty_iff.mpr ⟨finTwoEquiv, h⟩)
  have he : σ = finTwoEquiv := Equiv.ext hσ
  subst σ
  refine ⟨hm, ?_⟩
  rw [← assignment_optimalValue_eq_integer, (mem_minimizers_iff_optimalValue.mp hm).2,
    inner_matchingVector, Fin.sum_univ_two]
  rfl

/-- Every vertex is incident to an edge, but two left vertices compete for
one right vertex. -/
def bottleneck : Set (Fin 3 × Fin 3) := {e | e.1 = 2 ∨ e.2 = 0}

theorem no_isolates_not_sufficient :
    (∀ i, ∃ j, (i, j) ∈ bottleneck) ∧ (∀ j, ∃ i, (i, j) ∈ bottleneck) ∧
      assignmentFeasible bottleneck = ∅ := by
  refine ⟨fun _ => ⟨0, Or.inr rfl⟩, fun _ => ⟨2, Or.inl rfl⟩, ?_⟩
  rw [← Set.not_nonempty_iff_eq_empty, assignmentFeasible_nonempty_iff]
  rintro ⟨σ, hσ⟩
  have h₀ : σ 0 = 0 := by simpa [bottleneck] using hσ 0
  have h₁ : σ 1 = 0 := by simpa [bottleneck] using hσ 1
  exact zero_ne_one (σ.injective (h₀.trans h₁.symm))

/-- With no vertices the empty matching is feasible. -/
theorem empty_sides : assignmentFeasible (∅ : Set (Empty × Empty)) = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := (assignmentFeasible_nonempty_iff (E := (∅ : Set (Empty × Empty)))).mpr
    ⟨Equiv.refl Empty, fun i => nomatch i⟩
  exact Subsingleton.elim x 0 ▸ hx

end Optimlib.Examples.Assignment

#print axioms Optimlib.IsPerfectMatching
#print axioms Optimlib.matchingVector
#print axioms Optimlib.matchingVector_injective
#print axioms Optimlib.inner_matchingVector
#print axioms Optimlib.assignmentFeasible
#print axioms Optimlib.mem_assignmentFeasible_iff
#print axioms Optimlib.mem_assignmentFeasible_univ_iff
#print axioms Optimlib.IsPerfectMatching.matchingVector_mem
#print axioms Optimlib.mem_Z_assignmentFeasible_iff
#print axioms Optimlib.integral_assignmentFeasible
#print axioms Optimlib.assignment_optimalValue_eq_integer
#print axioms Optimlib.assignment_optimalValue_eq_perfectMatching
#print axioms Optimlib.exists_perfectMatching_minimizer
#print axioms Optimlib.assignmentFeasible_nonempty_iff
#print axioms Optimlib.Examples.Assignment.pairs
#print axioms Optimlib.Examples.Assignment.unique_integer
#print axioms Optimlib.Examples.Assignment.forced_optimum
#print axioms Optimlib.Examples.Assignment.bottleneck
#print axioms Optimlib.Examples.Assignment.no_isolates_not_sufficient
#print axioms Optimlib.Examples.Assignment.empty_sides
