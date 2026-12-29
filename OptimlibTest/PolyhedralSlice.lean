/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Generators with and without lineality

The horizontal strip has no vertices. Its vertical slice has two, which
suffice together with the horizontal recession directions. A translated
ray instead uses its own endpoint.
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace Pointwise

namespace Optimlib.Examples.PolyhedralSlice

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The horizontal strip `ℝ × [0,1]` in Euclidean coordinates. -/
def strip : Set Plane := {x | 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- The two rows read the vertical coordinate and its negative. -/
noncomputable def rows : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).smulRight !₂[1, -1]

/-- The mixed description has no equality restrictions. -/
theorem strip_mixed : strip = Mixed.polyhedron rows !₂[1, 0] (0 : Plane →L[ℝ] Plane) 0 := by
  ext x
  change (0 ≤ x 1 ∧ x 1 ≤ 1) ↔ (∀ i, rows x i ≤ (!₂[1, 0] : Plane) i) ∧ (0 : Plane) = 0
  simp [rows, Fin.forall_fin_two, and_comm]

/-- Two half-spaces suffice to describe this unbounded set. -/
theorem strip_polyhedral : IsPolyhedralSet strip :=
  strip_mixed.symm ▸ Mixed.isPolyhedralSet_polyhedron _ _ _ _

/-- The origin supplies the nonempty starting point. -/
theorem strip_nonempty : strip.Nonempty := ⟨0, by simp [strip]⟩

/-- Every recession direction is horizontal and reversible. -/
theorem strip_recession_lineality :
    recessionCone strip = {v | v 1 = 0} ∧
      linealitySpace strip = (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).ker := by
  have hn := strip_nonempty
  rw [strip_mixed] at hn ⊢
  rw [Mixed.recessionCone_polyhedron hn, Mixed.linealitySpace_polyhedron hn]
  constructor
  · ext v
    change (∀ i, rows v i ≤ 0) ∧ (0 : Plane) = 0 ↔ v 1 = 0
    simp [rows, Fin.forall_fin_two, le_antisymm_iff]
  · ext v
    change rows v = 0 ∧ (0 : Plane) = 0 ↔ v 1 = 0
    simp [rows]

/-- Moving one unit in either horizontal direction disproves extremality
at every feasible point, including the two boundary lines. -/
theorem strip_no_vertices : strip.extremePoints ℝ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨h, he⟩ := strip_polyhedral.convex.mem_extremePoints_iff_forall_add_sub.mp hx
  have hz := he !₂[1, 0] (by simpa [strip] using h) (by simpa [strip] using h)
  exact one_ne_zero (congrArg (fun v : Plane => v 0) hz)

/-- Without slicing, the proposed representation is empty. -/
theorem strip_own_vertices_fail :
    strip ≠ convexHull ℝ (strip.extremePoints ℝ) + recessionCone strip := by
  rw [strip_no_vertices, convexHull_empty, empty_add]
  exact strip_nonempty.ne_empty

/-- Take one orthogonal representative of each horizontal line. -/
noncomputable def slice : Set Plane := strip ∩ (linealitySpace strip)ᗮ

/-- Orthogonality to the lineality space fixes the horizontal coordinate to zero. -/
theorem mem_strip_slice (x : Plane) : x ∈ slice ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [slice, mem_inter_iff, SetLike.mem_coe, Submodule.mem_orthogonal]
  have hL (u : Plane) : u ∈ linealitySpace strip ↔ u 1 = 0 := by
    rw [strip_recession_lineality.2]; rfl
  constructor
  · rintro ⟨hx, ho⟩
    refine ⟨?_, hx⟩
    simpa [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply] using
      ho !₂[1, 0] ((hL _).mpr rfl)
  · rintro ⟨h0, hx⟩
    refine ⟨hx, fun u hu => ?_⟩
    simp [PiLp.inner_apply, Fin.sum_univ_two, h0, (hL u).mp hu]

/-- The slice has exactly the two endpoints, not the whole vertical segment. -/
theorem strip_slice_vertices : slice.extremePoints ℝ = {0, !₂[0, 1]} := by
  have hc : Convex ℝ slice := strip_polyhedral.orthogonalSlice.convex
  have h0 : (0 : Plane) ∈ slice := by simp [mem_strip_slice]
  have h1 : (!₂[0, 1] : Plane) ∈ slice := by simp [mem_strip_slice]
  have heq : slice = convexHull ℝ {0, !₂[0, 1]} := by
    refine Subset.antisymm ?_ (convexHull_min (pair_subset h0 h1) hc)
    intro x hx
    obtain ⟨hx0, hl, hu⟩ := (mem_strip_slice x).mp hx
    rw [convexHull_pair]
    refine ⟨1 - x 1, x 1, sub_nonneg.mpr hu, hl, sub_add_cancel _ _, ?_⟩
    simp [PiLp.ext_iff, Fin.forall_fin_two, hx0]
  have endpoint (x : Plane) (hx : x ∈ slice) (he : x 1 = 0 ∨ x 1 = 1) :
      x ∈ slice.extremePoints ℝ := by
    refine hc.mem_extremePoints_iff_forall_add_sub.mpr ⟨hx, fun v hp hm => ?_⟩
    simp only [mem_strip_slice, PiLp.add_apply, PiLp.sub_apply] at hx hp hm
    apply PiLp.ext
    simp only [Fin.forall_fin_two, PiLp.zero_apply]
    rcases he with he | he <;> constructor <;> linarith
  refine Subset.antisymm ?_ (pair_subset (endpoint _ h0 (.inl rfl)) (endpoint _ h1 (.inr rfl)))
  rw [heq]
  exact extremePoints_convexHull_subset

/-- The actual generators come from the slice, together with all horizontal shifts. -/
theorem strip_generated :
    strip = convexHull ℝ {0, (!₂[0, 1] : Plane)} + {v | v 1 = 0} := by
  have h := strip_polyhedral.eq_convexHull_slice_extremePoints_add_recessionCone strip_nonempty
  change strip = convexHull ℝ (slice.extremePoints ℝ) + recessionCone strip at h
  rwa [strip_slice_vertices, strip_recession_lineality.1] at h

/-- An unbounded ray is line-free. Its sole vertex suffices only if we keep
its recession cone, even though no slicing is needed. -/
theorem pointed_ray :
    let P := Ici (1 : ℝ)
    linealitySpace P = ⊥ ∧ P.extremePoints ℝ = {1} ∧ recessionCone P = Ici 0 ∧
      P = convexHull ℝ (P.extremePoints ℝ) + recessionCone P ∧
      P ≠ convexHull ℝ (P.extremePoints ℝ) := by
  intro P
  have hp : IsPolyhedralSet P := by
    convert IsPolyhedralSet.halfSpace (-ContinuousLinearMap.id ℝ ℝ) (-1) using 1
    ext x
    change 1 ≤ x ↔ -x ≤ -1
    rw [neg_le_neg_iff]
  have hr : recessionCone P = Ici 0 := by
    ext v
    constructor
    · intro hv
      have h : 1 ≤ 1 + (1 : ℝ) • v := hv 1 (le_refl (1 : ℝ)) 1 zero_le_one
      simpa using h
    · intro hv x hx t ht
      exact le_trans hx (le_add_of_nonneg_right (mul_nonneg ht hv))
  have hL : linealitySpace P = ⊥ := by
    ext v
    rw [mem_linealitySpace, hr]
    simp [le_antisymm_iff, and_comm]
  have he : P.extremePoints ℝ = {1} := by
    apply eq_singleton_iff_unique_mem.mpr
    simp only [hp.convex.mem_extremePoints_iff_forall_add_sub, P, mem_Ici]
    constructor
    · exact ⟨le_rfl, fun v h₁ h₂ => by linarith⟩
    · rintro x ⟨hx, h⟩
      exact sub_eq_zero.mp (h (x - 1) (by linarith) (by linarith))
  refine ⟨hL, he, hr, hp.eq_convexHull_extremePoints_add_recessionCone hL, ?_⟩
  rw [he, convexHull_singleton]
  intro h
  have hm : (2 : ℝ) ∈ P := by norm_num [P]
  rw [h] at hm
  norm_num at hm

/-- Nonemptiness is necessary for identifying the common kernel. Here the
requirements `x ≤ 0` and `x = 1` conflict, but both rows have zero kernel. -/
theorem inconsistent_rows :
    let A := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1] : EuclideanSpace ℝ (Fin 1))
    let P := Mixed.polyhedron A 0 A !₂[1]
    P = ∅ ∧ linealitySpace P ≠ A.ker ⊓ A.ker := by
  intro A P
  have he : P = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have h := hx.1
    rw [hx.2] at h
    exact (zero_lt_one : (0 : ℝ) < 1).not_ge (h 0)
  refine ⟨he, fun h => ?_⟩
  have h1 : (1 : ℝ) ∈ linealitySpace P := by simp [he, mem_linealitySpace, recessionCone]
  rw [h] at h1
  have hz : A 1 = 0 := h1.1
  have h10 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hz
  norm_num [A] at h10

/-- Mathlib's `PointedCone` does not itself exclude nonzero lines. -/
theorem pointedCone_with_line :
    let K : PointedCone ℝ ℝ := ⊤
    linealitySpace (K : Set ℝ) ≠ ⊥ := by
  intro K h
  have h1 : (1 : ℝ) ∈ linealitySpace (K : Set ℝ) := by
    simp [mem_linealitySpace, recessionCone, K]
  exact one_ne_zero ((Submodule.eq_bot_iff _).mp h 1 h1)

end Optimlib.Examples.PolyhedralSlice

#print axioms Optimlib.linealitySpace
#print axioms Optimlib.coe_linealitySpace
#print axioms Optimlib.mem_linealitySpace
#print axioms Optimlib.Mixed.linealitySpace_polyhedron
#print axioms Optimlib.IsPolyhedralSet.eq_convexHull_extremePoints_add_recessionCone
#print axioms Optimlib.eq_orthogonalSlice_add_linealitySpace
#print axioms Optimlib.IsPolyhedralSet.orthogonalSlice
#print axioms Optimlib.IsPolyhedralSet.linealitySpace_orthogonalSlice
#print axioms Optimlib.IsPolyhedralSet.eq_convexHull_slice_extremePoints_add_recessionCone
#print axioms Optimlib.Examples.PolyhedralSlice.strip
#print axioms Optimlib.Examples.PolyhedralSlice.rows
#print axioms Optimlib.Examples.PolyhedralSlice.strip_mixed
#print axioms Optimlib.Examples.PolyhedralSlice.strip_polyhedral
#print axioms Optimlib.Examples.PolyhedralSlice.strip_nonempty
#print axioms Optimlib.Examples.PolyhedralSlice.strip_recession_lineality
#print axioms Optimlib.Examples.PolyhedralSlice.strip_no_vertices
#print axioms Optimlib.Examples.PolyhedralSlice.strip_own_vertices_fail
#print axioms Optimlib.Examples.PolyhedralSlice.slice
#print axioms Optimlib.Examples.PolyhedralSlice.mem_strip_slice
#print axioms Optimlib.Examples.PolyhedralSlice.strip_slice_vertices
#print axioms Optimlib.Examples.PolyhedralSlice.strip_generated
#print axioms Optimlib.Examples.PolyhedralSlice.pointed_ray
#print axioms Optimlib.Examples.PolyhedralSlice.inconsistent_rows
#print axioms Optimlib.Examples.PolyhedralSlice.pointedCone_with_line
