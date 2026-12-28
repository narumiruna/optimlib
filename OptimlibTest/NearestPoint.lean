/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- Both points of the nonconvex set are nearest to zero, so uniqueness fails. -/
theorem nearestPoint_nonconvex :
    let S : Set ℝ := {-1, 1}
    (-1 : ℝ) ∈ minimizers (halfSquaredDist 0) S ∧ 1 ∈ minimizers (halfSquaredDist 0) S ∧
      ¬ ∃! p, p ∈ minimizers (halfSquaredDist 0) S := by
  intro S
  have h : -1 ∈ minimizers (halfSquaredDist 0) S ∧ 1 ∈ minimizers (halfSquaredDist 0) S := by
    norm_num [S, mem_minimizers_iff, isMinOn_iff, halfSquaredDist]
  refine ⟨h.1, h.2, fun hu => ?_⟩
  have := hu.unique h.1 h.2
  norm_num at this

/-- Replacing the dual cone by the primal cone would incorrectly certify zero. -/
theorem nearestPoint_top_counterexample :
    let K : ProperCone ℝ ℝ := ⊤
    let z : ℝ := -1
    let p : ℝ := 0
    p ∈ K ∧ p - z ∈ K ∧ ⟪p, p - z⟫ = 0 ∧ p - z ∉ ProperCone.innerDual (K : Set ℝ) ∧
      p ∉ minimizers (halfSquaredDist z) (K : Set ℝ) := by
  intro K z p
  have h : p - z ∉ ProperCone.innerDual (K : Set ℝ) := by
    change (0 : ℝ) - -1 ∉ ProperCone.innerDual Set.univ
    rw [ProperCone.innerDual_univ, ProperCone.mem_bot]
    norm_num
  exact ⟨Set.mem_univ _, Set.mem_univ _, inner_zero_left _, h,
    fun hm => h ((mem_minimizers_iff_coneComplementarity K z p).mp hm).2.1⟩

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- All four optimality tests identify the same unique nearest point on the SOC boundary. -/
theorem nearestPoint_soc_vector_axis :
    let K := secondOrderCone ℝ
    let z := vec (0, 2)
    let p := vec (1, 1)
    p - z = vec (1, -1) ∧ minimizers (halfSquaredDist z) (K : Set V) = {p} ∧
      (∀ w ∈ K, 0 ≤ ⟪p - z, w - p⟫) ∧ coneProjection K z = p ∧
      p ∈ K ∧ p - z ∈ ProperCone.innerDual (K : Set V) ∧ ⟪p, p - z⟫ = 0 ∧
      socFischerBurmeister p (p - z) = 0 := by
  intro K z p
  have hsub : p - z = vec (1, -1) := by
    apply WithLp.ofLp_injective
    norm_num [p, z]
  have hfb : socFischerBurmeister p (p - z) = 0 := by
    rw [hsub, socFischerBurmeister_eq_zero_iff]
    norm_num [p, WithLp.prod_inner_apply]
  have hm := (mem_minimizers_iff_socFischerBurmeister z p).mpr hfb
  obtain ⟨hp, hy, horth⟩ := (mem_minimizers_iff_coneComplementarity K z p).mp hm
  refine ⟨hsub, ?_, ((mem_minimizers_halfSquaredDist_iff K.convex z p).mp hm).2,
    (mem_minimizers_iff_coneProjection K z p).mp hm, hp, hy, horth, hfb⟩
  have hu := existsUnique_nearestPoint K.nonempty K.isClosed K.convex z
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ h => hu.unique h hm⟩

end Optimlib.Examples

#print axioms Optimlib.halfSquaredDist
#print axioms Optimlib.mem_minimizers_halfSquaredDist_iff
#print axioms Optimlib.existsUnique_nearestPoint
#print axioms Optimlib.mem_minimizers_iff_coneProjection
#print axioms Optimlib.mem_minimizers_iff_coneComplementarity
#print axioms Optimlib.mem_minimizers_iff_socFischerBurmeister

#print axioms Optimlib.Examples.nearestPoint_nonconvex
#print axioms Optimlib.Examples.nearestPoint_top_counterexample
#print axioms Optimlib.Examples.nearestPoint_soc_vector_axis
