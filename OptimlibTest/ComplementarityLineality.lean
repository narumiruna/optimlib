/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace Pointwise

namespace Optimlib.Examples

section Lineality

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "Ω" => socComplementaritySet Plane
local notation "T₂" => secondOrderTangentSet Ω
local notation "L" => socTangentLineality
local notation "pt" => (WithLp.toLp 2 : ℝ × Plane → V)
local notation "X" => pt (1, WithLp.toLp 2 (1, 0))
local notation "Y" => pt (1, WithLp.toLp 2 (-1, 0))
local notation "D" => pt (0, WithLp.toLp 2 (0, 1))
local notation "U" => socUnit Plane

private theorem lineality_boundary : (X).fst = ‖(X).snd‖ := by
  norm_num [WithLp.prod_norm_eq_of_L2]

private theorem lineality_transverse : ⟪socReflect X, D⟫ = 0 := by
  norm_num [socReflect, WithLp.prod_inner_apply]

private theorem lineality_pair : (X, Y) ∈ Ω := by
  norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply]

private theorem lineality_single : (X, 0) ∈ Ω :=
  ⟨lineality_pair.1, (secondOrderCone Plane).zero_mem, inner_zero_right _⟩

/-- A nonzero feasible direction at the vertex need not be in lineality. -/
theorem lineality_vertex :
    ((0 : V), 0) ∈ L 0 0 ∧ (U, 0) ∈ posTangentConeAt Ω (0, 0) ∧ (U, 0) ∉ L 0 0 := by
  rw [mem_posTangentConeAt_socComplementaritySet_zero]
  simp [mem_socTangentLineality_zero, socComplementaritySet, socUnit, WithLp.ext_iff]

theorem lineality_interiors :
    (-D, 0) ∈ L U 0 ∧ (0, -D) ∈ L 0 U ∧ (0, D) ∉ L U 0 ∧ (D, 0) ∉ L 0 U := by
  have hi : ‖(U).snd‖ < (U).fst := by simp [socUnit]
  simp [mem_socTangentLineality_interior_left hi, mem_socTangentLineality_interior_right hi,
    WithLp.ext_iff]

/-- Neither an inward direction nor a positive reflected partner gives a line. -/
theorem lineality_single_boundary :
    (D, 0) ∈ L X 0 ∧ (0, D) ∈ L 0 X ∧ (U, 0) ∉ L X 0 ∧ (D, Y) ∉ L X 0 := by
  simp only [mem_socTangentLineality_left lineality_boundary one_pos,
    mem_socTangentLineality_right lineality_boundary one_pos, lineality_transverse]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.ext_iff]

/-- No subspace that preserves the tangent cone can contain the inward direction. -/
theorem lineality_largest (W : Submodule ℝ (V × V))
    (hW : posTangentConeAt Ω (X, 0) + (W : Set (V × V)) ⊆ posTangentConeAt Ω (X, 0)) :
    (U, 0) ∉ W := by
  have hle : W ≤ socTangentLinealitySubmodule lineality_single :=
    (isGreatest_socTangentLinealitySubmodule lineality_single).2 hW
  exact fun hu => lineality_single_boundary.2.2.1 (hle hu)

/-- A positive reflected partner is allowed with transverse but not inward motion. -/
theorem lineality_first_add :
    (D, Y) ∈ posTangentConeAt Ω (X, 0) + L X 0 ∧
    (U, Y) ∉ posTangentConeAt Ω (X, 0) + L X 0 := by
  rw [posTangentConeAt_socComplementaritySet_add_lineality lineality_single]
  simp only [mem_posTangentConeAt_socComplementaritySet_left lineality_boundary one_pos]
  refine ⟨.inr ⟨lineality_transverse, 1, one_pos.le, (one_smul ℝ _).symm⟩, ?_⟩
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.ext_iff]

theorem lineality_inward :
    (D, 0) ∈ T₂ (X, 0) (U, 0) ∧ (D, Y) ∉ T₂ (X, 0) (U, 0) + L X 0 := by
  have hi : 0 < ⟪socReflect X, U⟫ := by simp [socReflect, socUnit, WithLp.prod_inner_apply]
  have ht : (U, 0) ∈ posTangentConeAt Ω (X, 0) := by
    rw [mem_posTangentConeAt_socComplementaritySet_left lineality_boundary one_pos]
    exact .inl ⟨(mem_posTangentConeAt_soc_boundary lineality_boundary one_pos U).mpr hi.le, rfl⟩
  have h := mem_secondOrderTangentSet_socComplementaritySet_left_interior
    lineality_boundary one_pos hi
  rw [secondOrderTangentSet_socComplementaritySet_add_lineality lineality_single ht]
  refine ⟨?_, by simp [h, WithLp.ext_iff]⟩
  simpa using add_mem_secondOrderTangentSet_socComplementaritySet lineality_single ht
    ((h 0 0).mpr rfl) lineality_single_boundary.1

/-- A positive normal acceleration permits transverse but not inward translation. -/
theorem lineality_zero_partner :
    (U + D, Y) ∈ T₂ (X, 0) (D, 0) ∧ (U + U, Y) ∉ T₂ (X, 0) (D, 0) + L X 0 := by
  have ht : (D, 0) ∈ posTangentConeAt Ω (X, 0) := lineality_single_boundary.1.1
  have h := mem_secondOrderTangentSet_socComplementaritySet_left_zero
    lineality_boundary one_pos lineality_transverse
  have hf := mem_frontier_secondOrderTangentSet_soc_boundary
    lineality_boundary one_pos lineality_transverse
  rw [secondOrderTangentSet_socComplementaritySet_add_lineality lineality_single ht]
  have ha : (U, Y) ∈ T₂ (X, 0) (D, 0) := by
    rw [h]
    refine .inr ⟨?_, 1, one_pos.le, (one_smul ℝ _).symm⟩
    rw [hf]
    norm_num [WithLp.prod_norm_eq_of_L2, socReflect, socUnit, WithLp.prod_inner_apply]
  constructor
  · simpa only [Prod.mk_add_mk, add_zero] using
      add_mem_secondOrderTangentSet_socComplementaritySet lineality_single ht ha
        lineality_single_boundary.1
  · rw [h, hf]
    norm_num [WithLp.prod_norm_eq_of_L2, socReflect, socUnit, WithLp.prod_inner_apply,
      WithLp.ext_iff]

/-- The positive partner fixes the transverse component of the second acceleration. -/
theorem lineality_positive_partner :
    (U + D, (-2 : ℝ) • D) ∈ T₂ (X, 0) (D, Y) ∧ (U + D, 0) ∉ T₂ (X, 0) (D, Y) + L X 0 := by
  have hy : ∃ c : ℝ, 0 < c ∧ Y = c • socReflect X := ⟨1, one_pos, (one_smul ℝ _).symm⟩
  have ht : (D, Y) ∈ posTangentConeAt Ω (X, 0) := by
    rw [← posTangentConeAt_socComplementaritySet_add_lineality lineality_single]
    exact lineality_first_add.1
  have h := mem_secondOrderTangentSet_socComplementaritySet_left_pos
    lineality_boundary one_pos lineality_transverse hy
  rw [secondOrderTangentSet_socComplementaritySet_add_lineality lineality_single ht]
  suffices (U, (-2 : ℝ) • D) ∈ T₂ (X, 0) (D, Y) ∧ (U + D, 0) ∉ T₂ (X, 0) (D, Y) by
    refine ⟨?_, this.2⟩
    simpa only [Prod.mk_add_mk, add_zero] using
      add_mem_secondOrderTangentSet_socComplementaritySet lineality_single ht this.1
        lineality_single_boundary.1
  simp only [h, mem_frontier_secondOrderTangentSet_soc_boundary lineality_boundary one_pos
    lineality_transverse]
  norm_num [socReflect, socUnit, unitFirst, radialFirst, NormedSpace.normalize,
    WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2, WithLp.ext_iff]

/-- Both directions are transverse. The second must cancel the first. -/
theorem lineality_coupled :
    (D, -D) ∈ L X Y ∧ (D, 0) ∉ L X Y := by
  simp only [mem_socTangentLineality_both lineality_pair one_pos one_pos]
  norm_num [socReflect, WithLp.prod_inner_apply, WithLp.ext_iff, Prod.ext_iff]

/-- Translating just one acceleration preserves the curvature equalities but breaks coupling. -/
theorem lineality_coupled_translation :
    (U + D, U + -D) ∈ T₂ (X, Y) (D, -D) ∧ (U + D, U) ∉ T₂ (X, Y) (D, -D) + L X Y := by
  have ht : (D, -D) ∈ posTangentConeAt Ω (X, Y) := lineality_coupled.1.1
  have hw : ⟪socReflect Y, -D⟫ = 0 := by norm_num [socReflect, WithLp.prod_inner_apply]
  rw [secondOrderTangentSet_socComplementaritySet_add_lineality lineality_pair ht]
  suffices (U, U) ∈ T₂ (X, Y) (D, -D) ∧ (U + D, U) ∉ T₂ (X, Y) (D, -D) by
    refine ⟨?_, this.2⟩
    simpa only [Prod.mk_add_mk] using
      add_mem_secondOrderTangentSet_socComplementaritySet lineality_pair ht this.1
        lineality_coupled.1
  simp only [mem_secondOrderTangentSet_socComplementaritySet_both lineality_pair one_pos one_pos ht,
    mem_frontier_secondOrderTangentSet_soc_boundary lineality_boundary one_pos lineality_transverse,
    mem_frontier_secondOrderTangentSet_soc_boundary (by simp) one_pos hw]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2,
    WithLp.ext_iff, Prod.ext_iff]

end Lineality

end Optimlib.Examples

#print axioms Optimlib.socTangentLineality
#print axioms Optimlib.mem_socTangentLineality_swap
#print axioms Optimlib.zero_mem_socTangentLineality
#print axioms Optimlib.mem_socTangentLineality_interior_left
#print axioms Optimlib.mem_socTangentLineality_interior_right
#print axioms Optimlib.mem_socTangentLineality_both
#print axioms Optimlib.mem_socTangentLineality_left
#print axioms Optimlib.mem_socTangentLineality_right
#print axioms Optimlib.mem_socTangentLineality_zero
#print axioms Optimlib.add_mem_posTangentConeAt_socComplementaritySet
#print axioms Optimlib.posTangentConeAt_socComplementaritySet_add_lineality
#print axioms Optimlib.socTangentLinealitySubmodule
#print axioms Optimlib.coe_socTangentLinealitySubmodule
#print axioms Optimlib.isGreatest_socTangentLinealitySubmodule
#print axioms Optimlib.add_mem_secondOrderTangentSet_socComplementaritySet
#print axioms Optimlib.secondOrderTangentSet_socComplementaritySet_add_lineality
#print axioms Optimlib.Examples.lineality_vertex
#print axioms Optimlib.Examples.lineality_interiors
#print axioms Optimlib.Examples.lineality_single_boundary
#print axioms Optimlib.Examples.lineality_largest
#print axioms Optimlib.Examples.lineality_first_add
#print axioms Optimlib.Examples.lineality_inward
#print axioms Optimlib.Examples.lineality_zero_partner
#print axioms Optimlib.Examples.lineality_positive_partner
#print axioms Optimlib.Examples.lineality_coupled
#print axioms Optimlib.Examples.lineality_coupled_translation
