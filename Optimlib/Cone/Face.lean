/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Optimlib.Convex.RelativeInterior

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K F : ProperCone ℝ X} {S T : Set X} {x w : X}

def IsConeFace (K : ProperCone ℝ X) (T : Set X) : Prop :=
  Convex ℝ T ∧ IsExtreme ℝ (K : Set X) T

theorem IsConeFace.refl (K : ProperCone ℝ X) : IsConeFace K (K : Set X) :=
  ⟨K.convex, IsExtreme.rfl⟩

theorem IsConeFace.trans (h : IsConeFace K (F : Set X)) (h' : IsConeFace F T) :
    IsConeFace K T :=
  ⟨h'.1, h.2.trans h'.2⟩

def minimalFace (K : ProperCone ℝ X) (S : Set X) : Set X :=
  ⋂₀ {T | IsConeFace K T ∧ S ⊆ T}

theorem subset_minimalFace (K : ProperCone ℝ X) (S : Set X) : S ⊆ minimalFace K S :=
  subset_sInter fun _ h => h.2

theorem minimalFace_isConeFace (h : S ⊆ (K : Set X)) : IsConeFace K (minimalFace K S) :=
  ⟨convex_sInter fun _ ht => ht.1.1,
    isExtreme_sInter ⟨_, IsConeFace.refl K, h⟩ fun _ ht => ht.1.2⟩

theorem IsConeFace.minimalFace_subset (h : IsConeFace K T) (hS : S ⊆ T) :
    minimalFace K S ⊆ T :=
  sInter_subset_of_mem ⟨h, hS⟩

theorem IsConeFace.eq_minimalFace (h : IsConeFace K T) (hS : S ⊆ T) (hx : x ∈ S)
    (hi : x ∈ intrinsicInterior ℝ T) : T = minimalFace K S := by
  refine Subset.antisymm ?_ (h.minimalFace_subset hS)
  intro z hz
  obtain ⟨v, hv, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hi hz
  have hm := minimalFace_isConeFace (hS.trans h.2.subset)
  exact hm.2.left_mem_of_mem_openSegment (h.2.subset hz) (h.2.subset hv)
    (subset_minimalFace K S hx) hseg

theorem IsConeFace.eq_minimalFace_singleton (h : IsConeFace K T)
    (hi : x ∈ intrinsicInterior ℝ T) : T = minimalFace K {x} :=
  h.eq_minimalFace (singleton_subset_iff.mpr (intrinsicInterior_subset hi))
    (mem_singleton_self x) hi

noncomputable def supportFace (F : ProperCone ℝ X) (w : X) : ProperCone ℝ X :=
  F ⊓ ProperCone.comap (innerSL ℝ w) ⊥

theorem mem_supportFace : x ∈ supportFace F w ↔ x ∈ F ∧ ⟪w, x⟫ = 0 := Iff.rfl

@[simp] theorem supportFace_zero (F : ProperCone ℝ X) : supportFace F 0 = F := by
  ext x
  simp [mem_supportFace]

section Dual

variable [CompleteSpace X]

theorem supportFace_isExposed (hw : w ∈ ProperCone.innerDual (F : Set X)) :
    IsExposed ℝ (F : Set X) (supportFace F w : Set X) := by
  intro _
  refine ⟨-innerSL ℝ w, ?_⟩
  have hnonneg (z : X) (hz : z ∈ F) : 0 ≤ ⟪w, z⟫ := by
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp hw hz
  ext x
  change x ∈ supportFace F w ↔ x ∈ F ∧ ∀ z ∈ F, -⟪w, z⟫ ≤ -⟪w, x⟫
  rw [mem_supportFace]
  refine and_congr_right fun hx => ⟨fun he z hz => ?_, fun h => ?_⟩
  · rw [he, neg_le_neg_iff]
    exact hnonneg z hz
  · exact le_antisymm (by simpa using h 0 F.zero_mem) (hnonneg x hx)

theorem supportFace_isConeFace (hw : w ∈ ProperCone.innerDual (F : Set X)) :
    IsConeFace F (supportFace F w : Set X) :=
  ⟨(supportFace F w).convex, (supportFace_isExposed hw).isExtreme⟩

end Dual

noncomputable abbrev coneSpan (F : ProperCone ℝ X) : Submodule ℝ X :=
  Submodule.span ℝ (F : Set X)

noncomputable abbrev spanCone (F : ProperCone ℝ X) : ProperCone ℝ (coneSpan F) :=
  F.comap (coneSpan F).subtypeL

theorem image_spanCone (F : ProperCone ℝ X) :
    (coneSpan F).subtypeL '' (spanCone F : Set (coneSpan F)) = (F : Set X) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro hx
    exact ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩

theorem image_interior_spanCone (F : ProperCone ℝ X) :
    (coneSpan F).subtypeL '' interior (spanCone F : Set (coneSpan F)) =
      intrinsicInterior ℝ (F : Set X) := by
  rw [intrinsicInterior, affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ (F : Set X) F.zero_mem)]
  rfl

theorem interior_spanCone_nonempty [FiniteDimensional ℝ X] (F : ProperCone ℝ X) :
    (interior (spanCone F : Set (coneSpan F))).Nonempty := by
  rw [← image_nonempty (f := (coneSpan F).subtypeL), image_interior_spanCone]
  exact Set.Nonempty.intrinsicInterior F.convex F.nonempty

end Optimlib
