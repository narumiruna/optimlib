/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Conjugate
public import Optimlib.Problem.NearestPoint
public import Optimlib.Variational.NormalCone

/-!
# Normal cones of convex sets

Convexity turns the local normal conditions into a global variational inequality. The
characterizations do not require closedness. Closedness and completeness ensure that every
point has a projection onto a nonempty convex set.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

/-- From each moving base point take a short step toward the same feasible endpoint. -/
theorem sub_mem_clarkeTangentConeAt_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x z : E} (hc : Convex ℝ S) (hx : x ∈ S) (hz : z ∈ S) :
    z - x ∈ clarkeTangentConeAt S x := by
  refine ⟨hx, fun y hy hyS h hh => ⟨fun n => z - y n, tendsto_const_nhds.sub hy, ?_⟩⟩
  obtain ⟨hh₀, hpos⟩ := tendsto_nhdsWithin_iff.mp hh
  filter_upwards [hpos, hh₀.eventually_lt_const one_pos] with n hn hn'
  exact hc.add_smul_sub_mem (hyS n) hz ⟨le_of_lt hn, hn'.le⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S : Set H} {x v : H}

/-- A global supporting inequality implies the Fréchet estimate even without convexity. -/
theorem mem_regularNormalConeAt_of_inner_nonpos (hx : x ∈ S)
    (h : ∀ y ∈ S, ⟪v, y - x⟫ ≤ 0) : v ∈ regularNormalConeAt S x := by
  refine ⟨hx, fun ε hε => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (h y hy).trans (mul_nonneg hε.le (norm_nonneg _))

/-- On a convex set even the largest of the three normal cones contains only regular normals. -/
theorem clarkeNormalConeAt_eq_regularNormalConeAt (hc : Convex ℝ S) (x : H) :
    clarkeNormalConeAt S x = regularNormalConeAt S x := by
  refine Set.Subset.antisymm (fun v hv => ?_)
    ((regularNormalConeAt_subset_limitingNormalConeAt S x).trans
      (limitingNormalConeAt_subset_clarkeNormalConeAt S x))
  exact mem_regularNormalConeAt_of_inner_nonpos hv.1 fun _ hy =>
    hv.2 _ (sub_mem_clarkeTangentConeAt_of_convex hc hv.1 hy)

theorem limitingNormalConeAt_eq_regularNormalConeAt (hc : Convex ℝ S) (x : H) :
    limitingNormalConeAt S x = regularNormalConeAt S x := by
  refine Set.Subset.antisymm ?_ (regularNormalConeAt_subset_limitingNormalConeAt S x)
  rw [← clarkeNormalConeAt_eq_regularNormalConeAt hc]
  exact limitingNormalConeAt_subset_clarkeNormalConeAt S x

/-- The outward normal has nonpositive pairing with every feasible displacement. -/
theorem mem_regularNormalConeAt_iff_of_convex (hc : Convex ℝ S) :
    v ∈ regularNormalConeAt S x ↔ x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫ ≤ 0 := by
  refine ⟨fun hv => ⟨hv.1, fun _ hy => ?_⟩, fun h => mem_regularNormalConeAt_of_inner_nonpos h.1 h.2⟩
  rw [← clarkeNormalConeAt_eq_regularNormalConeAt hc] at hv
  exact hv.2 _ (sub_mem_clarkeTangentConeAt_of_convex hc hv.1 hy)

theorem mem_limitingNormalConeAt_iff_of_convex (hc : Convex ℝ S) :
    v ∈ limitingNormalConeAt S x ↔ x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫ ≤ 0 := by
  rw [limitingNormalConeAt_eq_regularNormalConeAt hc, mem_regularNormalConeAt_iff_of_convex hc]

theorem mem_clarkeNormalConeAt_iff_of_convex (hc : Convex ℝ S) :
    v ∈ clarkeNormalConeAt S x ↔ x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫ ≤ 0 := by
  rw [clarkeNormalConeAt_eq_regularNormalConeAt hc, mem_regularNormalConeAt_iff_of_convex hc]

/-- The indicator subgradient inequality restricts to feasible comparison points. -/
theorem mem_convexSubdiff_convexIndicator_iff :
    v ∈ convexSubdiff (convexIndicator S) x ↔ x ∈ S ∧ ∀ y ∈ S, ⟪v, y - x⟫ ≤ 0 := by
  by_cases hx : x ∈ S
  · rw [mem_convexSubdiff, convexIndicator_of_mem hx, and_iff_right hx]
    rw [and_iff_right EReal.zero_ne_top, and_iff_right EReal.zero_ne_bot]
    simp only [zero_add]
    refine ⟨fun h y hy => ?_, fun h y => ?_⟩
    · simpa only [convexIndicator_of_mem hy, EReal.coe_nonpos] using h y
    · by_cases hy : y ∈ S
      · rw [convexIndicator_of_mem hy, EReal.coe_nonpos]
        exact h y hy
      · rw [convexIndicator_of_notMem hy]
        exact le_top
  · simp [mem_convexSubdiff, hx]

theorem convexSubdiff_convexIndicator (hc : Convex ℝ S) (x : H) :
    convexSubdiff (convexIndicator S) x = regularNormalConeAt S x := by
  ext
  rw [mem_convexSubdiff_convexIndicator_iff, mem_regularNormalConeAt_iff_of_convex hc]

/-- The projection residual points outward, from the nearest point to the original point. -/
theorem mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt (hc : Convex ℝ S) (z p : H) :
    p ∈ minimizers (halfSquaredDist z) S ↔ z - p ∈ regularNormalConeAt S p := by
  rw [mem_minimizers_halfSquaredDist_iff hc, mem_regularNormalConeAt_iff_of_convex hc,
    ← neg_sub p z]
  simp only [inner_neg_left, neg_nonpos]

variable [CompleteSpace H]

/-- At the cone vertex the outward sign gives the polar, not the positive dual. -/
theorem regularNormalConeAt_zero_eq_conePolar (K : ProperCone ℝ H) :
    regularNormalConeAt (K : Set H) 0 = (conePolar (K : Set H) : Set H) := by
  have hzero : (0 : H) ∈ (K : Set H) := K.zero_mem
  ext v
  rw [mem_regularNormalConeAt_iff_of_convex K.convex, and_iff_right hzero, SetLike.mem_coe,
    mem_conePolar]
  simp only [sub_zero]

theorem existsUnique_sub_mem_regularNormalConeAt (hne : S.Nonempty) (hcl : IsClosed S)
    (hc : Convex ℝ S) (z : H) : ∃! p, z - p ∈ regularNormalConeAt S p := by
  simp_rw [← mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt hc]
  exact existsUnique_nearestPoint hne hcl hc z

theorem coneProjection_eq_iff_mem_regularNormalConeAt (K : ProperCone ℝ H) (z p : H) :
    coneProjection K z = p ↔ z - p ∈ regularNormalConeAt (K : Set H) p := by
  rw [← mem_minimizers_iff_coneProjection,
    mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt K.convex]

end Optimlib
