/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open MeasureTheory Optimlib.Ellipsoid
open scoped RealInnerProductSpace

namespace Optimlib.Examples.EllipsoidTests

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "S" => SymmetricMatrix (Fin 1)

private def interval : Set E := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}

private def endpoint (i : Bool) : E := WithLp.toLp 2 fun _ => if i then 1 else -1

private theorem norm_eq (x : E) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Both identity models give the interval `[-1,1]` in its sole coordinate. -/
theorem interval_models :
    outerSet (1 : S) 0 = interval ∧ innerSet (1 : S) 0 = interval := by
  constructor
  · ext x
    simp [outerSet, interval, norm_eq, abs_le]
  · ext x
    simp [innerSet, interval, norm_eq, abs_le]

/-- The two endpoints suffice for the enclosing constraints. -/
theorem interval_hull : convexHull ℝ (Set.range endpoint) = interval := by
  apply Set.Subset.antisymm
  · rw [← interval_models.1, convexHull_subset_outerSet_iff]
    intro i
    cases i <;> simp [norm_eq, endpoint]
  · intro x hx
    obtain ⟨hl, hr⟩ := show -1 ≤ x 0 ∧ x 0 ≤ 1 from hx
    have h : ∀ i, endpoint i ∈ convexHull ℝ (Set.range endpoint) :=
      fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
    have he : x = ((1 - x 0) / 2) • endpoint false + ((1 + x 0) / 2) • endpoint true := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [endpoint]
      ring
    rw [he]
    exact convex_convexHull ℝ _ (h false) (h true) (by linarith) (by linarith) (by ring)

/-- The same endpoints as row normals give the two bounding half-spaces. -/
theorem interval_rows : {y : E | ∀ i, ⟪endpoint i, y⟫ ≤ 1} = interval := by
  ext x
  simp [interval, endpoint, PiLp.inner_apply]
  intro _
  constructor <;> intro h <;> linarith

/-- The unit interval attains the minimum for the hull of its endpoints, both
in volume and in the convex negative log determinant model. -/
theorem interval_outer_optimal :
    let K := convexHull ℝ (Set.range endpoint)
    (1, 0) ∈ minimizers outerVolume (outerFeasible K) ∧
      (1, 0) ∈ minimizers (fun p => p.1.negLogDet) (outerFeasible K) := by
  intro K
  rw [← minimizers_outerVolume, and_self]
  have he : K = outerSet (1 : S) 0 := interval_hull.trans interval_models.1.symm
  refine ⟨⟨Matrix.PosDef.one, he.subset⟩, isMinOn_iff.mpr fun p hp => ?_⟩
  apply ENNReal.toReal_mono
  · rw [volume_outerSet hp.1]
    exact ENNReal.ofReal_ne_top
  · exact measure_mono (he.symm.subset.trans hp.2)

/-- In the reverse containment problem the identity attains maximum volume. -/
theorem interval_inner_optimal :
    let K := {y : E | ∀ i, ⟪endpoint i, y⟫ ≤ 1}
    ((1, 0) ∈ innerFeasible K ∧ IsMaxOn innerVolume (innerFeasible K) (1, 0)) ∧
      (1, 0) ∈ minimizers (fun p => p.1.negLogDet) (innerFeasible K) := by
  intro K
  rw [← minimizers_neg_innerVolume, mem_minimizers_neg_iff, and_self]
  have he : K = innerSet (1 : S) 0 := interval_rows.trans interval_models.2.symm
  refine ⟨⟨Matrix.PosDef.one, ?_⟩, isMaxOn_iff.mpr fun p hp => ?_⟩
  · apply (innerSet_subset_halfspaces_iff (1 : S) 0 endpoint (fun _ => 1)).mpr
    intro i
    cases i <;> simp [norm_eq, endpoint]
  apply ENNReal.toReal_mono
  · rw [volume_innerSet (B := (1 : S)) Matrix.PosDef.one]
    exact ENNReal.ofReal_ne_top
  · exact measure_mono (hp.2.trans he.subset)

/-- Every positive scale encloses the singleton, with no upper bound on the scale. -/
theorem singleton_scale {r : ℝ} (hr : 0 < r) :
    (r • (1 : S), 0) ∈ outerFeasible ({0} : Set E) ∧
      outerVolume (r • (1 : S), 0) = unitBallVolume (Fin 1) / r := by
  have hp : (r • (1 : S)).toMatrix.PosDef := Matrix.PosDef.one.smul hr
  refine ⟨⟨hp, by simp [Set.singleton_subset_iff, outerSet]⟩, ?_⟩
  rw [outerVolume_eq hp]
  simp

/-- The infimum is finite even though the feasible scales are unbounded. -/
theorem singleton_value : optimalValue outerVolume (outerFeasible ({0} : Set E)) = 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨ε, hε, hlt⟩ := EReal.exists_between_coe_real h
    have hk := unitBallVolume_pos (Fin 1)
    obtain ⟨hp, he⟩ := singleton_scale (div_pos hk (EReal.coe_pos.mp hε))
    have hle := optimalValue_le outerVolume hp
    rw [he, div_div_cancel₀ hk.ne'] at hle
    exact hlt.not_ge hle
  · exact le_optimalValue_iff.mpr fun _ _ => EReal.coe_nonneg.mpr ENNReal.toReal_nonneg

/-- Positive definiteness rules out zero volume, hence there is no minimizer. -/
theorem singleton_unattained : minimizers outerVolume (outerFeasible ({0} : Set E)) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨h, he⟩ := mem_minimizers_iff_optimalValue.mp hp
  rw [singleton_value, outerVolume_eq h.1] at he
  exact (EReal.coe_pos.mpr (div_pos (unitBallVolume_pos _) h.1.det_pos)).ne he

/-- At a singular matrix the preimage can be the whole space. Total real division
by zero would give zero instead of the actual infinite measure. -/
theorem singular_outer :
    volume (outerSet (0 : S) 0) = ⊤ ∧
      ENNReal.ofReal (unitBallVolume (Fin 1) / (0 : S).toMatrix.det) = 0 := by
  have he : outerSet (0 : S) 0 = Set.univ := by ext; simp [outerSet]
  rw [he, measure_univ_of_isAddLeftInvariant]
  simp

end Optimlib.Examples.EllipsoidTests

#print axioms Optimlib.Ellipsoid.outerSet
#print axioms Optimlib.Ellipsoid.innerSet
#print axioms Optimlib.Ellipsoid.outerFeasible
#print axioms Optimlib.Ellipsoid.innerFeasible
#print axioms Optimlib.Ellipsoid.unitBallVolume
#print axioms Optimlib.Ellipsoid.outerVolume
#print axioms Optimlib.Ellipsoid.innerVolume
#print axioms Optimlib.Ellipsoid.volume_unitBall
#print axioms Optimlib.Ellipsoid.unitBallVolume_pos
#print axioms Optimlib.Ellipsoid.volume_outerSet
#print axioms Optimlib.Ellipsoid.volume_innerSet
#print axioms Optimlib.Ellipsoid.outerVolume_eq
#print axioms Optimlib.Ellipsoid.innerVolume_eq
#print axioms Optimlib.Ellipsoid.convex_outerSet
#print axioms Optimlib.Ellipsoid.convexHull_subset_outerSet_iff
#print axioms Optimlib.Ellipsoid.innerSet_subset_halfspaces_iff
#print axioms Optimlib.Ellipsoid.convex_outerFeasible
#print axioms Optimlib.Ellipsoid.convex_innerFeasible
#print axioms Optimlib.Ellipsoid.convex_innerFeasible_halfspaces
#print axioms Optimlib.Ellipsoid.convexOn_negLogDet_outerFeasible
#print axioms Optimlib.Ellipsoid.convexOn_negLogDet_innerFeasible
#print axioms Optimlib.Ellipsoid.minimizers_outerVolume
#print axioms Optimlib.Ellipsoid.minimizers_neg_innerVolume
#print axioms Optimlib.Examples.EllipsoidTests.interval_models
#print axioms Optimlib.Examples.EllipsoidTests.interval_hull
#print axioms Optimlib.Examples.EllipsoidTests.interval_rows
#print axioms Optimlib.Examples.EllipsoidTests.interval_outer_optimal
#print axioms Optimlib.Examples.EllipsoidTests.interval_inner_optimal
#print axioms Optimlib.Examples.EllipsoidTests.singleton_scale
#print axioms Optimlib.Examples.EllipsoidTests.singleton_value
#print axioms Optimlib.Examples.EllipsoidTests.singleton_unattained
#print axioms Optimlib.Examples.EllipsoidTests.singular_outer
