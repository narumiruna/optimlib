/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Finite point and direction representations

The empty set separates the zero slice from the recession cone. An unbounded
half-strip needs both convex combinations and a nonzero recession direction.
-/

set_option autoImplicit false

open Set
open scoped Pointwise

namespace Optimlib.Examples.MinkowskiWeyl

/-- With no points the unit slice is empty even when a nonzero direction is
listed. Its recession cone contains `-1`, which the listed direction cannot generate. -/
theorem empty_points :
    let K := (PointedCone.hull ℝ {(2 : ℝ)} : Set ℝ)
    (∅ : Set ℝ) = convexHull ℝ ∅ + K ∧ IsPolyhedralSet (∅ : Set ℝ) ∧
      recessionCone (∅ : Set ℝ) ≠ K := by
  intro K
  have he : (∅ : Set ℝ) = convexHull ℝ ∅ + K := by rw [convexHull_empty, empty_add]
  refine ⟨he, minkowskiWeyl.mpr ⟨∅, {2}, finite_empty, finite_singleton _, he⟩, ?_⟩
  intro h
  have hm : (-1 : ℝ) ∈ K := by rw [← h]; simp [recessionCone]
  obtain ⟨t, ht, heq⟩ := PointedCone.mem_hull_singleton.mp hm
  rw [smul_eq_mul] at heq
  linarith

/-- The half-strip `[1,3] × [2,∞)` in the ordinary product norm. -/
def halfStrip : Set (ℝ × ℝ) := Icc 1 3 ×ˢ Ici 2

/-- Interpolate on the bottom edge, then move up by a nonnegative multiple of `(0,2)`. -/
theorem halfStrip_generators :
    halfStrip = convexHull ℝ {(1, 2), (3, 2)} +
      (PointedCone.hull ℝ ({(0, 2)} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  rw [convexHull_pair]
  apply Set.Subset.antisymm
  · rintro ⟨x, y⟩ hx
    change (1 ≤ x ∧ x ≤ 3) ∧ 2 ≤ y at hx
    refine mem_add.mpr ⟨(x, 2), ?_, (0, y - 2), ?_, ?_⟩
    · refine ⟨(3 - x) / 2, (x - 1) / 2, by linarith [hx.1.2], by linarith [hx.1.1],
        by ring, ?_⟩
      ext <;> simp [smul_eq_mul] <;> ring
    · exact PointedCone.mem_hull_singleton.mpr
        ⟨(y - 2) / 2, by linarith [hx.2], by ext <;> simp [smul_eq_mul]⟩
    · simp
  · intro p hp
    obtain ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, d, hd, rfl⟩ := mem_add.mp hp
    obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.mp hd
    simp only [halfStrip, mem_prod, mem_Icc, mem_Ici, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The reverse implication supplies the half-space description; the direction
cone consists of exactly the upward vectors, including zero. -/
theorem halfStrip_recession :
    IsPolyhedralSet halfStrip ∧ recessionCone halfStrip = {d | d.1 = 0 ∧ 0 ≤ d.2} := by
  have hV : ({(1, 2), (3, 2)} : Set (ℝ × ℝ)).Finite := (finite_singleton _).insert _
  have hR : ({(0, 2)} : Set (ℝ × ℝ)).Finite := finite_singleton _
  have hn : halfStrip.Nonempty := ⟨(2, 4), by norm_num [halfStrip]⟩
  refine ⟨minkowskiWeyl.mpr ⟨_, _, hV, hR, halfStrip_generators⟩, ?_⟩
  rw [recessionCone_eq_pointedCone_hull hn hV hR halfStrip_generators]
  ext ⟨x, y⟩
  rw [SetLike.mem_coe, PointedCone.mem_hull_singleton]
  constructor
  · rintro ⟨t, ht, he⟩
    rw [← he]
    exact ⟨mul_zero _, mul_nonneg ht (by norm_num)⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y / 2, div_nonneg hy (by norm_num), by ext <;> simp [smul_eq_mul]⟩

/-- The same first coordinate lies in the unit slice but not in the zero slice. -/
theorem distinct_slices :
    let K := PointedCone.hull ℝ (liftedGenerators ({(1, 2), (3, 2)} : Set (ℝ × ℝ)) {(0, 2)})
    ((2, 4), (1 : ℝ)) ∈ K ∧ ((2, 4), (0 : ℝ)) ∉ K := by
  dsimp only
  rw [mem_hull_liftedGenerators_one, ← halfStrip_generators, mem_hull_liftedGenerators_zero,
    PointedCone.mem_hull_singleton]
  norm_num [halfStrip, Prod.smul_mk, smul_eq_mul]

/-- Starting with opposite rows, boundedness removes the entire direction term. -/
theorem bounded_interval :
    ∃ V : Set ℝ, V.Finite ∧ Icc (-2) 1 = convexHull ℝ V := by
  let L := ContinuousLinearMap.id ℝ ℝ
  have hp : IsPolyhedralSet (Icc (-2 : ℝ) 1) := by
    convert (IsPolyhedralSet.halfSpace (-L) 2).inter (IsPolyhedralSet.halfSpace L 1) using 1
    ext x
    change (-2 ≤ x ∧ x ≤ 1) ↔ -x ≤ 2 ∧ x ≤ 1
    rw [neg_le]
  have hn : (Icc (-2 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨V, hV, he⟩ := hp.exists_finite_convexHull_add_recessionCone hn
  rw [recessionCone_eq_singleton_of_isBounded hn (Metric.isBounded_Icc _ _),
    singleton_zero, add_zero] at he
  exact ⟨V, hV, he⟩

end Optimlib.Examples.MinkowskiWeyl

#print axioms Optimlib.liftedGenerators
#print axioms Optimlib.mem_hull_liftedGenerators_one
#print axioms Optimlib.mem_hull_liftedGenerators_zero
#print axioms Optimlib.recessionCone_eq_pointedCone_hull
#print axioms Optimlib.IsPolyhedralSet.pointedCone_hull
#print axioms Optimlib.IsPolyhedralSet.convexHull_add_pointedCone_hull
#print axioms Optimlib.minkowskiWeyl
#print axioms Optimlib.IsPolyhedralSet.exists_finite_convexHull_add_recessionCone
#print axioms Optimlib.Examples.MinkowskiWeyl.empty_points
#print axioms Optimlib.Examples.MinkowskiWeyl.halfStrip
#print axioms Optimlib.Examples.MinkowskiWeyl.halfStrip_generators
#print axioms Optimlib.Examples.MinkowskiWeyl.halfStrip_recession
#print axioms Optimlib.Examples.MinkowskiWeyl.distinct_slices
#print axioms Optimlib.Examples.MinkowskiWeyl.bounded_interval
