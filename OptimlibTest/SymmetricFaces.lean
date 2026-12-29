/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Peirce faces of the two-by-two PSD cone

The coordinate projectors test a proper face, its positive support, and the
failure of domination outside the face.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.SymmetricFaces

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "J" => jordanProduct_isJordanProduct (Fin 2)
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ
local notation "P" => columnProjector (1 : U) 0
local notation "Q" => columnProjector (1 : U) 1

/-- The zero projector defines the vertex, the minimal face at zero. -/
theorem zero_face : (J).peirceFace 0 = {0} ∧ minimalFace K {0} = {0} := by
  have hf := (J).peirceFace_isConeFace ((J).zero_left 0)
  rw [(J).peirceFace_zero, squareCone_eq_positiveSemidefiniteCone] at hf
  exact ⟨(J).peirceFace_zero,
    Set.Subset.antisymm (hf.minimalFace_subset (Set.Subset.refl _)) (subset_minimalFace K _)⟩

/-- The identity generates the entire PSD cone. -/
theorem full_face : (J).peirceFace 1 = (K : Set S) ∧ minimalFace K {1} = (K : Set S) := by
  rw [← squareCone_eq_positiveSemidefiniteCone]
  exact ⟨(J).peirceFace_unit, ((IsConeFace.refl _).eq_minimalFace_singleton
    (interior_subset_intrinsicInterior (J).unit_mem_interior_squareCone)).symm⟩

/-- The empty set is a face in the cone API but cannot be an idempotent cut. -/
theorem empty_face : IsConeFace K ∅ ∧ ¬ ∃ c : S, jordanProduct c c = c ∧ ∅ = (J).peirceFace c := by
  refine ⟨⟨convex_empty, isExposed_empty.isExtreme⟩, ?_⟩
  rintro ⟨c, hc, he⟩
  have hm := (J).self_mem_peirceFace hc
  rw [← he] at hm
  exact hm

/-- The first projector exposes exactly its nonnegative ray, not its whole Peirce space. -/
theorem rank_one_face :
    (P).toMatrix = !![1, 0; 0, 0] ∧ (P).toMatrix.rank = 1 ∧
    (J).peirceFace P = {X : S | ∃ a : ℝ, 0 ≤ a ∧ X = a • P} ∧
    IsExposed ℝ (K : Set S) ((J).peirceFace P) := by
  have hc := (columnProjector_jordanFrame (1 : U)).primitive 0
  have hm := ((J).self_mem_peirceFace hc.idem).1
  refine ⟨?_, rank_columnProjector _ _, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [columnProjector_apply, Matrix.one_apply]
  · ext X
    constructor
    · intro hX
      have hspan := hX.2
      rw [hc.peirce_one_eq] at hspan
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hspan
      refine ⟨a, ?_, ha.symm⟩
      have hn := (J).inner_nonneg_of_mem_squareCone hX.1 hm
      rwa [← ha, real_inner_smul_left,
        mul_nonneg_iff_of_pos_right (real_inner_self_pos.mpr hc.ne_zero)] at hn
    · rintro ⟨a, ha, rfl⟩
      exact (J).mem_peirceFace.mpr ⟨(J).squareCone.smul_mem hm ha,
        by rw [(J).smul_right, hc.idem]⟩
  · rw [← squareCone_eq_positiveSemidefiniteCone]
    exact (J).peirceFace_isExposed hc.idem

/-- The singular point `diag(3,0)` recovers this face and its unique idempotent. -/
theorem rank_one_support :
    let X := (3 : ℝ) • P
    (J).spectralMap (fun t => if 0 < t then 1 else 0) X = P ∧
      minimalFace K {X} = (J).peirceFace P ∧
      ∃! c : S, jordanProduct c c = c ∧ minimalFace K {X} = (J).peirceFace c := by
  intro X
  have hf := columnProjector_jordanFrame (1 : U)
  have he : X = ∑ i, ![(3 : ℝ), 0] i • columnProjector (1 : U) i := by
    simp [X, Fin.sum_univ_two]
  have hs : (J).spectralMap (fun t => if 0 < t then 1 else 0) X = P := by
    rw [(J).spectralMap_eq_sum _ hf.toSpectralIdempotents he]
    norm_num [Fin.sum_univ_two]
  have hp := (J).self_mem_peirceFace (hf.idem 0)
  have hx : X ∈ (J).squareCone := (J).squareCone.smul_mem hp.1 (by norm_num : (0 : ℝ) ≤ 3)
  rw [← squareCone_eq_positiveSemidefiniteCone, (J).minimalFace_squareCone_singleton hx, hs]
  exact ⟨rfl, rfl, (J).existsUnique_peirceFace ((J).peirceFace_isConeFace (hf.idem 0)) ⟨P, hp⟩⟩

/-- Positive multiples of `diag(3,0)` dominate the entire first ray but not `diag(0,1)`. -/
theorem rank_one_domination :
    (∀ a : ℝ, 0 ≤ a → ∃ t : ℝ, 1 < t ∧ t • ((3 : ℝ) • P) - a • P ∈ K) ∧
    ∀ t : ℝ, t • ((3 : ℝ) • P) - Q ∉ K := by
  constructor
  · intro a ha
    have hp := (J).self_mem_peirceFace ((columnProjector_jordanFrame (1 : U)).idem 0)
    have hx := (J).squareCone.smul_mem hp.1 (by norm_num : (0 : ℝ) ≤ 3)
    rw [← squareCone_eq_positiveSemidefiniteCone]
    apply (J).exists_smul_sub_mem_squareCone_of_mem_peirceFace hx
    rw [rank_one_support.1, rank_one_face.2.2.1]
    exact ⟨a, ha, rfl⟩
  · intro t hm
    have hn := ((mem_positiveSemidefiniteCone _).mp hm).diag_nonneg (i := 1)
    norm_num [columnProjector_apply, Matrix.one_apply] at hn

/-- For the non-idempotent `diag(2,0)` the orthogonality cut contains the identity,
whereas the weight-one cut does not. -/
theorem non_idempotent_cut :
    let a := (2 : ℝ) • P
    jordanProduct a a ≠ a ∧ (1 : S) ∈ supportFace K (1 - a) ∧ (1 : S) ∉ (J).peirceFace a := by
  intro a
  have hs : (1 : S) ∈ supportFace K (1 - a) := by
    refine mem_supportFace.mpr ⟨Matrix.PosSemidef.one, ?_⟩
    norm_num [a, inner_eq_trace, Matrix.trace_fin_two, columnProjector_apply, Matrix.one_apply]
  have hn : (1 : S) ∉ (J).peirceFace a := by
    intro hm
    have he := congrArg (fun X : S => X.toMatrix 1 1) ((J).mem_peirceFace.mp hm).2
    norm_num [a, columnProjector_apply, Matrix.one_apply] at he
  refine ⟨fun ha => hn ?_, hs, hn⟩
  rw [(J).peirceFace_eq_supportFace ha, squareCone_eq_positiveSemidefiniteCone]
  exact hs

end Optimlib.Examples.SymmetricFaces

#print axioms Optimlib.IsJordanProduct.peirceFace
#print axioms Optimlib.IsJordanProduct.mem_peirceFace
#print axioms Optimlib.IsJordanProduct.self_mem_peirceFace
#print axioms Optimlib.IsJordanProduct.peirceFace_eq_supportFace
#print axioms Optimlib.IsJordanProduct.peirceFace_eq_toExposed
#print axioms Optimlib.IsJordanProduct.peirceFace_isExposed
#print axioms Optimlib.IsJordanProduct.peirceFace_isConeFace
#print axioms Optimlib.IsJordanProduct.peirceFace_zero
#print axioms Optimlib.IsJordanProduct.peirceFace_unit
#print axioms Optimlib.IsJordanProduct.peirceFace_inj
#print axioms Optimlib.IsJordanProduct.peirceFace_eq_image_squareCone
#print axioms Optimlib.IsJordanProduct.mem_interior_peirce_squareCone
#print axioms Optimlib.IsJordanProduct.mem_intrinsicInterior_peirceFace
#print axioms Optimlib.IsJordanProduct.exists_smul_sub_mem_squareCone_of_mem_peirceFace
#print axioms Optimlib.IsJordanProduct.minimalFace_squareCone_singleton
#print axioms Optimlib.IsJordanProduct.existsUnique_peirceFace
#print axioms Optimlib.Examples.SymmetricFaces.zero_face
#print axioms Optimlib.Examples.SymmetricFaces.full_face
#print axioms Optimlib.Examples.SymmetricFaces.empty_face
#print axioms Optimlib.Examples.SymmetricFaces.rank_one_face
#print axioms Optimlib.Examples.SymmetricFaces.rank_one_support
#print axioms Optimlib.Examples.SymmetricFaces.rank_one_domination
#print axioms Optimlib.Examples.SymmetricFaces.non_idempotent_cut
