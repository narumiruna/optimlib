/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section LimitingCoderivative

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- The two smooth interiors have different singleton values. -/
theorem soc_limiting_axis (u v : V) :
    (u ∈ socProjectionLimitingCoderivative (vec (1, 0)) v ↔ u = v) ∧
      (u ∈ socProjectionLimitingCoderivative (vec (-1, 0)) v ↔ u = 0) :=
  ⟨mem_socProjectionLimitingCoderivative_interior (by simp) u v,
    mem_socProjectionLimitingCoderivative_neg_interior (by simp) u v⟩

private theorem mixed_scalar_input (a t : ℝ) :
    socProjectionMixedDeriv 1 t (vec (a, 0)) = vec (a / 2, a / 2) := by
  apply WithLp.ofLp_injective
  norm_num [socProjectionMixedDeriv, socFrameMax]
  ring

/-- At the middle point the singleton is neither zero nor the input. -/
theorem soc_limiting_mixed :
    socProjectionLimitingCoderivative (vec (0, 1)) (vec (2, 0)) = {vec (1, 1)} := by
  ext u
  rw [mem_socProjectionLimitingCoderivative_middle (by norm_num) (by norm_num),
    Set.mem_singleton_iff]
  norm_num [NormedSpace.normalize, mixed_scalar_input]

theorem soc_limiting_boundary_midpoint :
    midpoint ℝ (vec (2, 0)) (vec (1, 1)) ∈
      socProjectionLimitingCoderivative (vec (1, 1)) (vec (2, 0)) := by
  rw [socProjectionLimitingCoderivative_boundary_of_nonneg (by simp) (by simp) _
    (by norm_num [NormedSpace.normalize, socFrameMin, WithLp.prod_inner_apply, Real.inner_apply])]
  norm_num [NormedSpace.normalize, mixed_scalar_input]
  exact midpoint_mem_segment _ _

theorem soc_limiting_neg_boundary_midpoint :
    midpoint ℝ (0 : V) (vec (1, 1)) ∈
      socProjectionLimitingCoderivative (vec (-1, 1)) (vec (2, 0)) := by
  rw [socProjectionLimitingCoderivative_neg_boundary_of_nonneg (by simp) (by simp) _
    (by norm_num [NormedSpace.normalize, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply])]
  norm_num [NormedSpace.normalize, mixed_scalar_input]
  exact midpoint_mem_segment _ _

/-- Convexifying the two smooth limits would incorrectly include their midpoint. -/
theorem soc_limiting_boundary_no_midpoint :
    let D := socProjectionLimitingCoderivative (vec (1, 1)) (vec (-2, 0))
    D = {vec (-2, 0), vec (-1, -1)} ∧ midpoint ℝ (vec (-2, 0)) (vec (-1, -1)) ∉ D := by
  dsimp only
  rw [socProjectionLimitingCoderivative_boundary_of_neg (by simp) (by simp) _
    (by norm_num [NormedSpace.normalize, socFrameMin, WithLp.prod_inner_apply, Real.inner_apply])]
  norm_num [NormedSpace.normalize, mixed_scalar_input]

theorem soc_limiting_neg_boundary_no_midpoint :
    let D := socProjectionLimitingCoderivative (vec (-1, 1)) (vec (-2, 0))
    D = {0, vec (-1, -1)} ∧ midpoint ℝ (0 : V) (vec (-1, -1)) ∉ D := by
  dsimp only
  rw [socProjectionLimitingCoderivative_neg_boundary_of_neg (by simp) (by simp) _
    (by norm_num [NormedSpace.normalize, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply])]
  norm_num [NormedSpace.normalize, mixed_scalar_input]
  intro h
  have := congrArg WithLp.fst h
  norm_num at this

/-- At zero pairing the segment collapses, even for a nonzero argument. -/
theorem soc_limiting_boundary_zero_pairing :
    socProjectionLimitingCoderivative (vec (1, 1)) (vec (1, 1)) = {vec (1, 1)} ∧
      socProjectionLimitingCoderivative (vec (-1, 1)) (vec (1, -1)) = {0} := by
  rw [socProjectionLimitingCoderivative_boundary_of_nonneg (by simp) (by simp) _
    (by norm_num [NormedSpace.normalize, socFrameMin, WithLp.prod_inner_apply, Real.inner_apply]),
    socProjectionLimitingCoderivative_neg_boundary_of_nonneg (by simp) (by simp) _
    (by norm_num [NormedSpace.normalize, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply])]
  norm_num [socProjectionMixedDeriv_one, socProjectionMixedDeriv_zero, NormedSpace.normalize,
    socFrameMin, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply, segment_same]

end LimitingCoderivative

end Optimlib.Examples

#print axioms Optimlib.socProjectionRegularCoderivative_subset_limiting
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_interior
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_neg_interior
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_middle
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_smooth
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_boundary
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_neg_boundary
#print axioms Optimlib.socProjectionLimitingCoderivative_boundary_of_nonneg
#print axioms Optimlib.socProjectionLimitingCoderivative_boundary_of_neg
#print axioms Optimlib.socProjectionLimitingCoderivative_neg_boundary_of_nonneg
#print axioms Optimlib.socProjectionLimitingCoderivative_neg_boundary_of_neg
#print axioms Optimlib.Examples.soc_limiting_axis
#print axioms Optimlib.Examples.soc_limiting_mixed
#print axioms Optimlib.Examples.soc_limiting_boundary_midpoint
#print axioms Optimlib.Examples.soc_limiting_neg_boundary_midpoint
#print axioms Optimlib.Examples.soc_limiting_boundary_no_midpoint
#print axioms Optimlib.Examples.soc_limiting_neg_boundary_no_midpoint
#print axioms Optimlib.Examples.soc_limiting_boundary_zero_pairing
