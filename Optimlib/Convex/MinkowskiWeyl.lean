/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Polyhedral
public import Optimlib.Convex.HomogeneousPolyhedron

/-!
# Minkowski–Weyl representation of polyhedra

A finite half-space system is the height-one slice of a homogeneous system. Normalize
generators at positive height to get points, keeping the generators at zero as directions.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Optimlib

/-- Rescale only the generators of positive height. A cone in the height-zero
hyperplane needs no point generators. -/
private theorem exists_liftedGenerators {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set (E × ℝ)} (hS : S.Finite) (hn : ∀ p ∈ S, 0 ≤ p.2) :
    ∃ V R : Set E, V.Finite ∧ R.Finite ∧
      PointedCone.hull ℝ S = PointedCone.hull ℝ (liftedGenerators V R) := by
  let V := (fun p : E × ℝ => p.2⁻¹ • p.1) '' {p ∈ S | 0 < p.2}
  let R := Prod.fst '' {p ∈ S | p.2 = 0}
  have normalize {K : PointedCone ℝ (E × ℝ)} {p : E × ℝ} (hp : 0 < p.2) :
      (p.2⁻¹ • p.1, (1 : ℝ)) ∈ K ↔ p ∈ K := by
    obtain ⟨x, t⟩ := p
    change 0 < t at hp
    simpa only [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ hp.ne'] using
      K.smul_mem_iff (x := (x, t)) (inv_pos.mpr hp)
  refine ⟨V, R, (hS.sep _).image _, (hS.sep _).image _, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    intro p hp
    rcases eq_or_lt_of_le (hn p hp) with hz | hpos
    · exact PointedCone.subset_hull
        (.inr ⟨p.1, ⟨p, ⟨hp, hz.symm⟩, rfl⟩, Prod.ext rfl hz⟩)
    · exact (normalize hpos).mp (PointedCone.subset_hull
        (.inl ⟨_, ⟨p, ⟨hp, hpos⟩, rfl⟩, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ (⟨_, ⟨p, ⟨hp, hpos⟩, rfl⟩, rfl⟩ | ⟨_, ⟨p, ⟨hp, hz⟩, rfl⟩, rfl⟩)
    · exact (normalize hpos).mpr (PointedCone.subset_hull hp)
    · have he : (p.1, (0 : ℝ)) = p := Prod.ext rfl hz.symm
      exact PointedCone.subset_hull (he.symm ▸ hp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E}

/-- Minkowski–Weyl: a polyhedron is exactly a finite convex hull plus a finitely
generated cone. The point set may be empty and the cone may contain lines. -/
theorem minkowskiWeyl : IsPolyhedralSet P ↔
    ∃ V R : Set E, V.Finite ∧ R.Finite ∧ P = convexHull ℝ V + (PointedCone.hull ℝ R : Set E) := by
  constructor
  · rintro ⟨ι, _, a, b, rfl⟩
    let H : Option ι → (E × ℝ) →ₗ[ℝ] ℝ := fun i => i.elim (LinearMap.snd ℝ E ℝ)
      (fun j => b j • LinearMap.snd ℝ E ℝ - (a j).toLinearMap.comp (LinearMap.fst ℝ E ℝ))
    obtain ⟨S, hS, hK⟩ := exists_finite_hull_halfspaces H
    have hn : ∀ p ∈ S, 0 ≤ p.2 := by
      intro p hp
      have h : p ∈ (PointedCone.hull ℝ S : Set (E × ℝ)) := PointedCone.subset_hull hp
      rw [← hK] at h
      exact h none
    obtain ⟨V, R, hV, hR, he⟩ := exists_liftedGenerators hS hn
    refine ⟨V, R, hV, hR, ?_⟩
    ext x
    rw [← mem_hull_liftedGenerators_one, ← he, ← SetLike.mem_coe, ← hK]
    simp [Option.forall, H, sub_nonneg]
  · rintro ⟨V, R, hV, hR, rfl⟩
    exact IsPolyhedralSet.convexHull_add_pointedCone_hull hV hR

/-- A nonempty polyhedron is the sum of a finite convex hull and its recession cone. -/
theorem IsPolyhedralSet.exists_finite_convexHull_add_recessionCone
    (hP : IsPolyhedralSet P) (hne : P.Nonempty) :
    ∃ V : Set E, V.Finite ∧ P = convexHull ℝ V + recessionCone P := by
  obtain ⟨V, R, hV, hR, he⟩ := minkowskiWeyl.mp hP
  exact ⟨V, hV, by rw [recessionCone_eq_pointedCone_hull hne hV hR he, ← he]⟩

end Optimlib
