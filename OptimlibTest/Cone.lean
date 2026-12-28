/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- Primal feasibility and orthogonality alone do not suffice for a non-self-dual cone. -/
theorem projection_top_counterexample :
    let K : ProperCone ℝ ℝ := ⊤
    (0 : ℝ) ∈ K ∧ (1 : ℝ) ∈ K ∧ ⟪(0 : ℝ), (1 : ℝ)⟫ = 0 ∧
      (1 : ℝ) ∉ ProperCone.innerDual (K : Set ℝ) ∧ coneProjection K (0 - 1) = -1 := by
  refine ⟨Set.mem_univ _, Set.mem_univ _, inner_zero_left _, ?_, ?_⟩
  · change (1 : ℝ) ∉ ProperCone.innerDual Set.univ
    rw [ProperCone.innerDual_univ, ProperCone.mem_bot]
    exact one_ne_zero
  · rw [coneProjection_eq_iff_inner_le_zero, zero_sub]
    exact ⟨Set.mem_univ _, by simp⟩

/-- The general criterion rules out projection to zero because the dual condition fails. -/
theorem projection_top_ne_zero : coneProjection (⊤ : ProperCone ℝ ℝ) (0 - 1) ≠ 0 := by
  obtain ⟨_, _, _, hy, _⟩ := projection_top_counterexample
  exact fun h => hy ((coneProjection_sub_eq_iff _ _ _).mp h).2.1

/-- With no vector coordinates the SOC is the nonnegative ray. -/
theorem mem_secondOrderCone_fin_zero (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))) :
    x ∈ secondOrderCone (EuclideanSpace ℝ (Fin 0)) ↔ 0 ≤ x.fst := by
  have h : x.snd = 0 := Subsingleton.elim _ _
  simp [h]

local notation "V" => WithLp 2 (ℝ × ℝ)

/-- The vertex belongs to the cone but a nonzero point on the vector axis does not. -/
theorem secondOrderCone_vertex_and_exterior :
    (0 : V) ∈ secondOrderCone ℝ ∧ (WithLp.toLp 2 (0, 1) : V) ∉ secondOrderCone ℝ := by
  simp

/-- The squared norm distinguishes the ℓ² product from the maximum norm. -/
theorem secondOrderCone_boundary_pair :
    let K := secondOrderCone ℝ
    let x : V := WithLp.toLp 2 (1, 1)
    let y : V := WithLp.toLp 2 (1, -1)
    ‖x‖ ^ 2 = 2 ∧ x ∈ K ∧ y ∈ K ∧ ⟪x, y⟫ = 0 ∧ coneProjection K (x - y) = x := by
  dsimp only
  rw [secondOrderCone_projection_sub_eq_iff]
  norm_num [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]

/-- Feasibility does not imply complementarity. -/
theorem secondOrderCone_nonorthogonal_pair :
    let K := secondOrderCone ℝ
    let x : V := WithLp.toLp 2 (1, 0)
    x ∈ K ∧ ⟪x, x⟫ ≠ 0 ∧ coneProjection K (x - x) ≠ x := by
  simp only [ne_eq, secondOrderCone_projection_sub_eq_iff]
  simp

end Optimlib.Examples

-- Check the public results with private Mathlib proof bodies loaded by this non-module import.
#print axioms Optimlib.existsUnique_coneProjection
#print axioms Optimlib.coneProjection_eq_iff
#print axioms Optimlib.coneProjection_eq_iff_inner_le_zero
#print axioms Optimlib.coneProjection_sub_eq_iff
#print axioms Optimlib.isClosed_secondOrderCone
#print axioms Optimlib.convex_secondOrderCone
#print axioms Optimlib.mem_secondOrderCone
#print axioms Optimlib.mem_secondOrderCone_iff_inner_nonneg
#print axioms Optimlib.innerDual_secondOrderCone
#print axioms Optimlib.secondOrderCone_projection_sub_eq_iff

#print axioms Optimlib.Examples.projection_top_counterexample
#print axioms Optimlib.Examples.projection_top_ne_zero
#print axioms Optimlib.Examples.mem_secondOrderCone_fin_zero
#print axioms Optimlib.Examples.secondOrderCone_vertex_and_exterior
#print axioms Optimlib.Examples.secondOrderCone_boundary_pair
#print axioms Optimlib.Examples.secondOrderCone_nonorthogonal_pair
