/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Linear images and intersections of relative interiors

A segment to a point of the relative interior can be extended past that point.
For convex sets we can transport these segments through a linear map in either direction.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology AffineMap

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C D : Set E} {x y : E}

/-- The relative interior uses neighborhoods within the affine span, not the ambient space. -/
theorem mem_intrinsicInterior_iff_nhdsWithin :
    x ∈ intrinsicInterior ℝ C ↔ x ∈ C ∧ C ∈ 𝓝[↑(affineSpan ℝ C)] x := by
  constructor
  · intro hx
    refine ⟨intrinsicInterior_subset hx, ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hx
    rw [← map_nhds_subtypeVal z, mem_map]
    exact mem_interior_iff_mem_nhds.mp hz
  · rintro ⟨hx, h⟩
    let z : affineSpan ℝ C := ⟨x, subset_affineSpan ℝ C hx⟩
    refine mem_intrinsicInterior.mpr ⟨z, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    rwa [← mem_map, map_nhds_subtypeVal]

/-- From any point of a set the segment to a relative interior point extends into the set. -/
theorem exists_openSegment_of_mem_intrinsicInterior (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ C) :
    ∃ z ∈ C, x ∈ openSegment ℝ y z := by
  obtain ⟨hxC, h⟩ := mem_intrinsicInterior_iff_nhdsWithin.mp hx
  obtain ⟨U, hU, hUC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  have he := eventually_homothety_mem_of_mem_interior ℝ y (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨t, ht, hz⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨homothety y t x, hUC ⟨hz, homothety_mem (subset_affineSpan ℝ C hy) t
    (subset_affineSpan ℝ C hxC)⟩, ?_⟩
  have ht₀ := zero_lt_one.trans ht
  rw [openSegment_eq_image_lineMap]
  refine ⟨t⁻¹, ⟨inv_pos.mpr ht₀, inv_lt_one_of_one_lt₀ ht⟩, ?_⟩
  rw [← homothety_eq_lineMap, ← homothety_mul_apply, inv_mul_cancel₀ ht₀.ne', homothety_one]
  rfl

/-- Linear images commute with the relative interior of a finite-dimensional convex set.
The map need not be injective or surjective. -/
theorem intrinsicInterior_image_linear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hC : Convex ℝ C) :
    intrinsicInterior ℝ (L '' C) = L '' intrinsicInterior ℝ C := by
  have him (a b : E) : L '' openSegment ℝ a b = openSegment ℝ (L a) (L b) :=
    image_openSegment ℝ L.toLinearMap.toAffineMap a b
  apply Subset.antisymm
  · intro p hp
    obtain ⟨x, hx, -⟩ := intrinsicInterior_subset hp
    obtain ⟨a, ha⟩ := Set.Nonempty.intrinsicInterior hC ⟨x, hx⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hp
      (mem_image_of_mem L (intrinsicInterior_subset ha))
    rw [← him] at hseg
    exact image_mono (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      ha (subset_intrinsicClosure hb)) hseg
  · rintro _ ⟨x, hx, rfl⟩
    have hLC : Convex ℝ (L '' C) := hC.linear_image L.toLinearMap
    obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior hLC
      ⟨L x, mem_image_of_mem L (intrinsicInterior_subset hx)⟩
    obtain ⟨a, ha, rfl⟩ := intrinsicInterior_subset hp
    obtain ⟨b, hb, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hx ha
    apply hLC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hp
      (subset_intrinsicClosure (mem_image_of_mem L hb))
    rw [← him]
    exact mem_image_of_mem L hseg

/-- Relative interiors commute with intersection when they have a common point. -/
theorem intrinsicInterior_inter (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) :
    intrinsicInterior ℝ (C ∩ D) = intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, ha'⟩ := h
    obtain ⟨b, hb, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hx
      ⟨intrinsicInterior_subset ha, intrinsicInterior_subset ha'⟩
    exact ⟨hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior ha
      (subset_intrinsicClosure hb.1) hseg,
      hD.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior ha'
        (subset_intrinsicClosure hb.2) hseg⟩
  · rintro x ⟨hx, hx'⟩
    obtain ⟨hxC, h₁⟩ := mem_intrinsicInterior_iff_nhdsWithin.mp hx
    obtain ⟨hxD, h₂⟩ := mem_intrinsicInterior_iff_nhdsWithin.mp hx'
    exact mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨⟨hxC, hxD⟩, inter_mem
      (nhdsWithin_mono x (affineSpan_mono ℝ inter_subset_left) h₁)
      (nhdsWithin_mono x (affineSpan_mono ℝ inter_subset_right) h₂)⟩

end Optimlib
