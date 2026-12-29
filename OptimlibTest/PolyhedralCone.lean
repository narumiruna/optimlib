/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Boundary cases for finite generation of cones -/

set_option autoImplicit false

namespace Optimlib.Examples.PolyhedralCone

open Matrix IntegerPolyhedron

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The empty system generates all directions, including opposite pairs. -/
theorem whole_space : (⊤ : PointedCone ℝ H).FG :=
  (fg_iff_dualFG _).mpr PointedCone.DualFG.top

/-- Conversely, the hull of the empty set has a finite system of homogeneous inequalities. -/
theorem zero_cone : (⊥ : PointedCone ℝ H).DualFG (innerₗ H) :=
  (fg_iff_dualFG _).mp Submodule.fg_bot

/-- Filtering the coordinate rays by `2x ≥ 3y` misses the new boundary ray through `(3,2)`. -/
theorem filtering_misses_boundary :
    let u : ℝ × ℝ := (1, 0)
    let v : ℝ × ℝ := (0, 1)
    let a := (2 : ℝ) • LinearMap.fst ℝ ℝ ℝ - (3 : ℝ) • LinearMap.snd ℝ ℝ ℝ
    let s : Set (ℝ × ℝ) := {u, v}
    (3, 2) ∈ (PointedCone.hull ℝ s : Set (ℝ × ℝ)) ∩ {x | 0 ≤ a x} ∧
      (3, 2) ∉ PointedCone.hull ℝ {x ∈ s | 0 ≤ a x} := by
  intro u v a s
  have hu : a u = 2 := by norm_num [a, u]
  have hv : a v = -3 := by norm_num [a, v]
  constructor
  · have he : ((3, 2) : ℝ × ℝ) = a u • v - a v • u := by
      rw [hu, hv]
      ext <;> norm_num [u, v]
    rw [hull_inter_halfspace, he]
    exact PointedCone.subset_hull (.inr (Set.mem_image2_of_mem
      ⟨show u ∈ s by simp [s], by norm_num [hu]⟩ ⟨show v ∈ s by simp [s], by norm_num [hv]⟩))
  · have hkeep : {x ∈ s | 0 ≤ a x} = {u} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact rfl
        · obtain rfl : x = v := hx
          norm_num [hv] at h
      · rintro rfl
        exact ⟨by simp [s], by norm_num [hu]⟩
    rw [hkeep, PointedCone.mem_hull_singleton]
    rintro ⟨r, _, hr⟩
    have := congrArg Prod.snd hr
    norm_num [u] at this

/-- The integer direction `(3,2)` lies on the boundary of the nonnegative system.
The opposite vector satisfies the homogeneous row but violates nonnegativity. -/
theorem nonnegative_directions :
    let A : Matrix (Fin 1) (Fin 2) ℤ := !![2, -3]
    let K := {x : EuclideanSpace ℝ (Fin 2) | A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ 0}
    ∃ R : Set (Fin 2 → ℤ), R.Finite ∧
      {x ∈ K | 0 ≤ x} = (PointedCone.hull ℝ (ι '' R) : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ι ![3, 2] ∈ PointedCone.hull ℝ (ι '' R) ∧ ι ![-3, -2] ∈ K ∧
      ι ![-3, -2] ∉ PointedCone.hull ℝ (ι '' R) := by
  intro A K
  obtain ⟨R, hR, heq⟩ := exists_integer_generators_nonneg_mulVec_le A
  have hmem (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ PointedCone.hull ℝ (ι '' R) ↔ 0 ≤ x ∧ x ∈ K :=
    Set.ext_iff.mp heq.symm x
  refine ⟨R, hR, Set.ext fun x => and_comm.trans (hmem x).symm, (hmem _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i
    norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    fin_cases i
    norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have := ((hmem _).mp h).1 0
    norm_num at this

/-- Every integer representation of the rational line `x/2 + y/3 = 0` must allow
a negative second coordinate: the line contains `(2,-3)`. -/
theorem rational_line_needs_signed_generators :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/3; -1/2, -1/3]
    let K := {x : EuclideanSpace ℝ (Fin 2) | A.map (Rat.castHom ℝ) *ᵥ x.ofLp ≤ 0}
    (∃ R : Set (Fin 2 → ℤ), R.Finite ∧ K = (PointedCone.hull ℝ (ι '' R) : Set _)) ∧
      ∀ R : Set (Fin 2 → ℤ), K = (PointedCone.hull ℝ (ι '' R) : Set _) → ∃ z ∈ R, z 1 < 0 := by
  intro A K
  refine ⟨exists_integer_generators_rat_mulVec_le A, ?_⟩
  intro R heq
  have hw : ι ![2, -3] ∈ K := by
    intro i
    fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq] at hw
  by_contra! hn
  have hle : PointedCone.hull ℝ (ι '' R) ≤
      (PointedCone.nonneg ℝ ℝ).comap (EuclideanSpace.proj 1).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ (z 1 : ℝ)
    exact_mod_cast hn z hz
  have : 0 ≤ (ι ![2, -3]) 1 := hle hw
  norm_num at this

/-- An irrational slope gives two real rows with a finite real generating set, but
even the hull of all integer points of the line cannot generate the line. -/
theorem irrational_line_no_integer_generators :
    ∃ a : ℝ, let L := {x : EuclideanSpace ℝ (Fin 2) | x 1 = a * x 0}
      (∃ R : Set (EuclideanSpace ℝ (Fin 2)), R.Finite ∧ L = (PointedCone.hull ℝ R : Set _)) ∧
      ∀ R : Set (Fin 2 → ℤ), L ≠ (PointedCone.hull ℝ (ι '' R) : Set _) := by
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (f := fun q : ℚ => ({(q : ℝ)}ᶜ : Set ℝ))
    (fun _ => isOpen_compl_singleton) (fun _ => dense_compl_singleton _)).nonempty
  refine ⟨a, ?_⟩
  intro L
  constructor
  · let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj 1).toLinearMap - a • (EuclideanSpace.proj 0).toLinearMap
    let rows (i : Bool) := if i then f else -f
    have hL : L = {x | ∀ i, 0 ≤ rows i x} := by
      ext x
      change x 1 = a * x 0 ↔ ∀ i, 0 ≤ rows i x
      rw [Bool.forall_bool]
      change x 1 = a * x 0 ↔ 0 ≤ -(x 1 - a * x 0) ∧ 0 ≤ x 1 - a * x 0
      rw [neg_nonneg, sub_nonpos, sub_nonneg, ← le_antisymm_iff]
    rw [hL]
    exact exists_finite_hull_halfspaces rows
  · intro R heq
    have hzero : PointedCone.hull ℝ (ι '' R) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      have h : ι z ∈ L := by
        rw [heq]
        exact PointedCone.subset_hull (Set.mem_image_of_mem ι hz)
      change (z 1 : ℝ) = a * z 0 at h
      have h₀ : (z 0 : ℝ) = 0 := by
        by_contra hn
        apply Set.mem_iInter.mp ha ((z 1 : ℚ) / z 0)
        change a = (((z 1 : ℚ) / z 0 : ℚ) : ℝ)
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hn, h]
      apply (Submodule.mem_bot _).mpr
      ext i
      fin_cases i
      · exact h₀
      · exact h.trans (by rw [h₀]; exact mul_zero _)
    have hx : WithLp.toLp 2 ![(1 : ℝ), a] ∈ L := by
      change a = a * 1
      rw [mul_one]
    rw [heq] at hx
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
      ((Submodule.mem_bot _).mp (hzero hx))
    norm_num at h

end Optimlib.Examples.PolyhedralCone

#print axioms Optimlib.hull_inter_halfspace
#print axioms Optimlib.exists_finite_hull_inter_halfspaces
#print axioms Optimlib.hull_signed_eq_span
#print axioms Optimlib.exists_finite_hull_halfspaces
#print axioms Optimlib.fg_of_dualFG
#print axioms Optimlib.fg_iff_dualFG
#print axioms Optimlib.exists_integer_generators_inter_halfspaces
#print axioms Optimlib.exists_integer_generators_mulVec_le
#print axioms Optimlib.exists_integer_generators_nonneg_mulVec_le
#print axioms Optimlib.exists_integer_generators_rat_mulVec_le

#print axioms Optimlib.Examples.PolyhedralCone.whole_space
#print axioms Optimlib.Examples.PolyhedralCone.zero_cone
#print axioms Optimlib.Examples.PolyhedralCone.filtering_misses_boundary
#print axioms Optimlib.Examples.PolyhedralCone.nonnegative_directions
#print axioms Optimlib.Examples.PolyhedralCone.rational_line_needs_signed_generators
#print axioms Optimlib.Examples.PolyhedralCone.irrational_line_no_integer_generators
