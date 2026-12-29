/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section RegularCoderivative

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "R" => WithLp 2 (ℝ × Ray)
local notation "ray" => (WithLp.toLp 2 : ℝ × Ray → R)
local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- The inverse image of a graph normal uses the adjoint, not the forward map. -/
theorem soc_graph_order :
    let T := projectionGraphEquiv ℝ
    T (vec (3, 1)) = vec (2, 3) ∧
    T.toContinuousLinearMap.adjoint (vec (2, -3)) = vec (-1, -2) ∧
    T.toContinuousLinearMap.adjoint (vec (2, -3)) ≠ vec (-1, 2) := by
  dsimp only
  rw [projectionGraphEquiv_adjoint]
  change vec (3 - 1, 3) = _ ∧ _ ∧ _
  norm_num

/-- Along the scalar axis only the sign determines which smooth formula applies. -/
theorem soc_regular_axis (u v : V) :
    (u ∈ socProjectionRegularCoderivative (vec (1, 0)) v ↔ u = v) ∧
      (u ∈ socProjectionRegularCoderivative (vec (-1, 0)) v ↔ u = 0) :=
  ⟨mem_socProjectionRegularCoderivative_interior (by simp) u v,
    mem_socProjectionRegularCoderivative_neg_interior (by simp) u v⟩

local notation "pt" => (WithLp.toLp 2 : ℝ × V → WithLp 2 (ℝ × V))

/-- Transverse components see the weight `3/4` at `(1, 2, 0)`. -/
theorem soc_regular_mixed_transverse (u : WithLp 2 (ℝ × V)) :
    u ∈ socProjectionRegularCoderivative (pt (1, vec (2, 0))) (pt (0, vec (0, 4))) ↔
      u = pt (0, vec (0, 3)) := by
  have hr : ‖vec (2, 0)‖ = 2 := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_socProjectionRegularCoderivative_middle (by norm_num [hr]) (by norm_num [hr])]
  refine iff_of_eq (congrArg (u = ·) ?_)
  apply WithLp.ofLp_injective
  norm_num [socProjectionMixedDeriv, NormedSpace.normalize, hr, WithLp.prod_inner_apply]
  apply WithLp.ofLp_injective
  norm_num

/-- Independently test the two scalar signs at the kink of `max x 0`. -/
theorem soc_regular_fin_zero (u v : R) :
    u ∈ socProjectionRegularCoderivative 0 v ↔ 0 ≤ u.fst ∧ u.fst ≤ v.fst := by
  have he (d : R) : socProjectionDirectionalDeriv 0 d = ray (max d.fst 0, 0) := by
    simp only [socProjectionDirectionalDeriv, WithLp.zero_fst, WithLp.zero_snd, norm_zero,
      neg_zero, lt_self_iff_false, ↓reduceIte, socPosPart]
    exact socSpectralMap_of_snd_eq_zero _ _ (Subsingleton.elim _ _)
  rw [mem_socProjectionRegularCoderivative_iff]
  have hi (x y : R) : ⟪x, y⟫ = y.fst * x.fst := by
    rw [WithLp.prod_inner_apply]
    change ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ = _
    rw [Subsingleton.elim x.snd 0, inner_zero_left, add_zero, Real.inner_apply, mul_comm]
  simp only [he, hi, WithLp.toLp_fst]
  constructor
  · intro h
    constructor
    · simpa using h (ray (-1, 0))
    · simpa using h (ray (1, 0))
  · rintro ⟨hu, hv⟩ d
    exact mul_le_mul (le_max_left _ _) hv hu (le_max_right _ _)

theorem soc_regular_fin_zero_between :
    ray (1, 0) ∈ socProjectionRegularCoderivative 0 (ray (2, 0)) := by
  rw [mem_socProjectionRegularCoderivative_zero]
  norm_num

theorem soc_regular_fin_zero_negative (u : R) :
    u ∉ socProjectionRegularCoderivative 0 (ray (-1, 0)) := by
  rw [soc_regular_fin_zero]
  rintro ⟨hu, hv⟩
  exact (by norm_num : ¬(0 : ℝ) ≤ -1) (hu.trans hv)

/-- At `(1,1)` the gap `(1,-1)` is on the minimum frame ray. -/
theorem soc_regular_boundary_between :
    vec (1, -1) ∈ socProjectionRegularCoderivative (vec (1, 1)) (vec (2, -2)) := by
  rw [mem_socProjectionRegularCoderivative_boundary (by simp) (by simp)]
  refine ⟨⟨2, by norm_num, ?_⟩, ?_⟩
  · apply WithLp.ofLp_injective
    norm_num [NormedSpace.normalize, socFrameMin]
  · norm_num [NormedSpace.normalize, socFrameMin, WithLp.prod_inner_apply, Real.inner_apply]

/-- An endpoint of the limiting formula need not be a regular value. -/
theorem soc_regular_boundary_wrong_sign :
    vec (-1, 1) ∉ socProjectionRegularCoderivative (vec (1, 1)) (vec (-1, 1)) := by
  rw [mem_socProjectionRegularCoderivative_boundary (by simp) (by simp)]
  rintro ⟨_, h⟩
  norm_num [NormedSpace.normalize, socFrameMin, WithLp.prod_inner_apply, Real.inner_apply] at h

theorem soc_regular_neg_boundary_between :
    vec (1, 1) ∈ socProjectionRegularCoderivative (vec (-1, 1)) (vec (2, 2)) := by
  rw [mem_socProjectionRegularCoderivative_neg_boundary (by simp) (by simp)]
  refine ⟨⟨2, by norm_num, ?_⟩, ?_⟩
  · apply WithLp.ofLp_injective
    norm_num [NormedSpace.normalize, socFrameMax]
  · norm_num [NormedSpace.normalize, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply]

theorem soc_regular_neg_boundary_wrong_sign :
    0 ∉ socProjectionRegularCoderivative (vec (-1, 1)) (vec (-1, -1)) := by
  rw [mem_socProjectionRegularCoderivative_neg_boundary (by simp) (by simp)]
  rintro ⟨_, h⟩
  norm_num [NormedSpace.normalize, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply] at h

end RegularCoderivative

end Optimlib.Examples

#print axioms Optimlib.mem_posTangentConeAt_image_iff
#print axioms Optimlib.projectionGraphEquiv
#print axioms Optimlib.projectionGraphEquiv_adjoint
#print axioms Optimlib.socComplementarityPairs
#print axioms Optimlib.socProjectionRegularCoderivative
#print axioms Optimlib.socProjectionLimitingCoderivative
#print axioms Optimlib.image_socComplementarityPairs
#print axioms Optimlib.mem_socProjectionRegularCoderivative_iff_normal
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_iff_normal
#print axioms Optimlib.mem_posTangentConeAt_socProjectionGraph
#print axioms Optimlib.mem_socProjectionRegularCoderivative_iff
#print axioms Optimlib.mem_socProjectionLimitingCoderivative_iff
#print axioms Optimlib.socProjectionMixedDeriv
#print axioms Optimlib.two_mul_inner_socFrameMax
#print axioms Optimlib.two_mul_inner_socFrameMin
#print axioms Optimlib.socProjectionMixedDeriv_inner
#print axioms Optimlib.socProjectionMixedDeriv_zero
#print axioms Optimlib.socProjectionMixedDeriv_one
#print axioms Optimlib.socProjectionDirectionalDeriv_middle
#print axioms Optimlib.mem_socProjectionRegularCoderivative_interior
#print axioms Optimlib.mem_socProjectionRegularCoderivative_neg_interior
#print axioms Optimlib.mem_socProjectionRegularCoderivative_middle
#print axioms Optimlib.mem_socProjectionRegularCoderivative_smooth
#print axioms Optimlib.mem_socProjectionRegularCoderivative_boundary
#print axioms Optimlib.mem_socProjectionRegularCoderivative_neg_boundary
#print axioms Optimlib.mem_socProjectionRegularCoderivative_zero
#print axioms Optimlib.Examples.soc_graph_order
#print axioms Optimlib.Examples.soc_regular_axis
#print axioms Optimlib.Examples.soc_regular_mixed_transverse
#print axioms Optimlib.Examples.soc_regular_fin_zero
#print axioms Optimlib.Examples.soc_regular_fin_zero_between
#print axioms Optimlib.Examples.soc_regular_fin_zero_negative
#print axioms Optimlib.Examples.soc_regular_boundary_between
#print axioms Optimlib.Examples.soc_regular_boundary_wrong_sign
#print axioms Optimlib.Examples.soc_regular_neg_boundary_between
#print axioms Optimlib.Examples.soc_regular_neg_boundary_wrong_sign
