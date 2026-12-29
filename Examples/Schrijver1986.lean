/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Schrijver, Theory of Linear and Integer Programming (1986), Chapter 19

Our example applies total unimodularity to a two-by-two assignment. A half
unit on every edge suffices to invoke the integral flow theorem. Separately,
the marginal equations certify the cost of the crossing assignment.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Schrijver1986

open IntegerPolyhedron

local notation "X" => EuclideanSpace ℝ (Fin 2 × Fin 2)
local notation "edges" => (Set.univ : Set (Fin 2 × Fin 2))
local notation "F" => assignmentFeasible edges

/-- The real cost vector, indexed by left and right endpoints. -/
noncomputable def c : X := WithLp.toLp 2 fun e => !![4, 1; 2, 5] e.1 e.2

noncomputable def half : X := WithLp.toLp 2 fun _ => 1 / 2

def crossing : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The starting flow splits each row evenly. It is not an integer point. -/
theorem fractional : half ∈ F ∧ half ∉ Set.range ι ∧ ⟪c, half⟫ = 6 := by
  refine ⟨mem_assignmentFeasible_univ_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  · norm_num [half, Fin.sum_univ_two]
  · norm_num [half, Fin.sum_univ_two]
  · rintro ⟨z, hz⟩
    have h := congrArg (fun x : X => x (0, 0)) hz
    change (z (0, 0) : ℝ) = 1 / 2 at h
    have h' : 2 * z (0, 0) = 1 := by
      exact_mod_cast (show 2 * (z (0, 0) : ℝ) = 1 by linarith)
    omega
  · norm_num [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, c, half]

/-- Apply integral flow attainment before identifying the optimal matching. -/
theorem from_fractional :
    ∃ σ : Equiv.Perm (Fin 2), IsPerfectMatching edges σ ∧
      ι (matchingVector σ) ∈ minimizers (fun x => ⟪c, x⟫) F := by
  have hne : Set.Nonempty F := ⟨half, fractional.1⟩
  obtain ⟨z, hz, hm⟩ := exists_integral_flow_minimizer _ _ _ _ c hne
  obtain ⟨σ, ⟨hσ, rfl⟩, _⟩ := mem_Z_assignmentFeasible_iff.mp hz
  exact ⟨σ, hσ, hm⟩

theorem crossing_cost :
    matchingVector crossing ∈ Z F ∧ ⟪c, ι (matchingVector crossing)⟫ = 3 := by
  refine ⟨IsPerfectMatching.matchingVector_mem (fun _ => Set.mem_univ _), ?_⟩
  norm_num [inner_matchingVector, Fin.sum_univ_two, crossing, c]

theorem diagonal_cost :
    matchingVector (Equiv.refl (Fin 2)) ∈ Z F ∧
      ⟪c, ι (matchingVector (Equiv.refl (Fin 2)))⟫ = 9 := by
  refine ⟨IsPerfectMatching.matchingVector_mem (fun _ => Set.mem_univ _), ?_⟩
  norm_num [inner_matchingVector, Fin.sum_univ_two, c]

/-- Eliminating the two off-diagonal entries by the row sums exposes
an extra cost of three for each unit on the diagonal. -/
theorem marginal_cost {x : X} (hx : x ∈ F) :
    ⟪c, x⟫ = 3 + 3 * (x (0, 0) + x (1, 1)) := by
  have hrow := (mem_assignmentFeasible_univ_iff.mp hx).2.1
  have h₀ := hrow 0
  have h₁ := hrow 1
  norm_num [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, c] at h₀ h₁ ⊢
  linarith

/-- A direct certificate for both problems, without invoking integrality. -/
theorem crossing_optimal :
    ι (matchingVector crossing) ∈ minimizers (fun x => ⟪c, x⟫) F ∧
    matchingVector crossing ∈ minimizers (fun z => ⟪c, ι z⟫) (Z F) := by
  have hm : ι (matchingVector crossing) ∈ minimizers (fun x => ⟪c, x⟫) F := by
    refine ⟨mem_Z_iff.mp crossing_cost.1, ?_⟩
    intro x hx
    have hn := (mem_assignmentFeasible_univ_iff.mp hx).1
    change ⟪c, ι (matchingVector crossing)⟫ ≤ ⟪c, x⟫
    rw [crossing_cost.2, marginal_cost hx]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (hn (0, 0)) (hn (1, 1))))
  exact ⟨hm, crossing_cost.1, fun z hz => hm.2 (mem_Z_iff.mp hz)⟩

/-- The assignment LP, the IP and minimization over bijections have value `3`. -/
theorem values :
    optimalValue (fun x => ⟪c, x⟫) F = ((3 : ℝ) : EReal) ∧
    optimalValue (fun z => ⟪c, ι z⟫) (Z F) = ((3 : ℝ) : EReal) ∧
    optimalValue (fun σ : Equiv.Perm (Fin 2) => ∑ i, c (i, σ i))
      {σ | IsPerfectMatching edges σ} = ((3 : ℝ) : EReal) := by
  have hlp := (mem_minimizers_iff_optimalValue.mp crossing_optimal.1).2
  have hip := (mem_minimizers_iff_optimalValue.mp crossing_optimal.2).2
  rw [crossing_cost.2] at hlp hip
  exact ⟨hlp, hip, (assignment_optimalValue_eq_perfectMatching edges c).symm.trans hlp⟩

/-- Remove both edges entering the second right vertex. -/
def deleted : Set (Fin 2 × Fin 2) := {e | e.2 ≠ 1}

/-- The missing column rules out even a fractional assignment. -/
theorem isolated_right :
    assignmentFeasible deleted = ∅ ∧ ¬ ∃ σ, IsPerfectMatching deleted σ := by
  rw [← assignmentFeasible_nonempty_iff, Set.not_nonempty_iff_eq_empty, and_self]
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨_, _, hcol, hz⟩ := mem_assignmentFeasible_iff.mp hx
  have h : ∑ i, x (i, 1) = 0 := Finset.sum_eq_zero fun i _ => hz (i, 1) (by simp [deleted])
  exact one_ne_zero ((hcol 1).symm.trans h)

end Optimlib.Schrijver1986

#print axioms Optimlib.Schrijver1986.c
#print axioms Optimlib.Schrijver1986.half
#print axioms Optimlib.Schrijver1986.crossing
#print axioms Optimlib.Schrijver1986.fractional
#print axioms Optimlib.Schrijver1986.from_fractional
#print axioms Optimlib.Schrijver1986.crossing_cost
#print axioms Optimlib.Schrijver1986.diagonal_cost
#print axioms Optimlib.Schrijver1986.marginal_cost
#print axioms Optimlib.Schrijver1986.crossing_optimal
#print axioms Optimlib.Schrijver1986.values
#print axioms Optimlib.Schrijver1986.deleted
#print axioms Optimlib.Schrijver1986.isolated_right
