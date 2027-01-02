import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.TranslationGeometry

open TranslationCount RationalSubspace SymmetricGrid SymmetricMatrix
open scoped Classical BigOperators RealInnerProductSpace Matrix.Norms.L2Operator

private def far {ι : Type*} [Fintype ι] (m W : ℕ) (B : ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ E : Submodule ℝ (ι → ℝ), IsRational E →
    Real.logb W (height E) + 0.03 * Module.finrank ℝ E < 0.001 * m →
    (B ^ 60)⁻¹ < PenalizedMinimizer.distance x E

private theorem far_iff {ι : Type*} [Fintype ι] (m W : ℕ) (B : ℝ) (x : EuclideanSpace ℝ ι) :
    far m W B x ↔ HeightRange.HasHighCost W (B ^ 60)⁻¹ m x := by
  simp only [far, HeightRange.HasHighCost, PenalizedMinimizer.cost,
    HeightRange.approximates_iff_distance_le, not_le]

variable {n m W : ℕ} [NeZero n] {B : ℝ}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => SymmetricMatrix (Fin n)
local notation "Draw" => SymmetricGrid n m W

theorem both_margins (base : Fin m → Y) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hB : 16 ≤ B) (hmB : (W : ℝ) ^ m ≤ B) (ha : ∀ u : Draw, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B) :
    (∀ b : X, B⁻¹ ≤ ‖b.ofLp‖ →
      (𝔼 u : Draw, if |sdpPrimalMargin (rowMap (perturb base u)) b| ≤ (B ^ 160)⁻¹ ∧
        ∃ x Z, PrimalMarginPair (rowMap (perturb base u)) b x Z ∧ far m W B x ∧ far m W B (coef Z)
        then (1 : ℝ) else 0) ≤ (W : ℝ) ^ (-(0.001 * (m : ℝ)) / 2)) ∧
    (∀ c : Y, c.minEigenvalue ≤ -B⁻¹ →
      (𝔼 u : Draw, if |sdpDualMargin (rowMap (perturb base u)) c| ≤ (B ^ 160)⁻¹ ∧
        ∃ x Z, DualMarginPair (rowMap (perturb base u)) c x Z ∧ far m W B x ∧ far m W B (coef Z)
        then (1 : ℝ) else 0) ≤ (W : ℝ) ^ (-(0.001 * (m : ℝ)) / 2)) := by
  simpa only [far_iff] using high_cost base hn (le_trans (by decide : 1 ≤ 2) hm) hd hw hB hmB ha

theorem zero_not_far (hm : 1 ≤ m) :
    ¬ far m W B (0 : X) := by
  rw [far_iff]
  have h := (valid_zero 1 m W).1
  intro hfar
  exact hfar _ h (lt_of_le_of_lt (valid_zero 1 m W).2.2.1 (by positivity))
    ⟨0, Submodule.zero_mem _, by rw [WithLp.toLp_zero, sub_zero, norm_zero]; positivity⟩

end Optimlib.Examples.TranslationGeometry

#print axioms Optimlib.Examples.TranslationGeometry.both_margins
#print axioms Optimlib.Examples.TranslationGeometry.zero_not_far
#print axioms Optimlib.HeightRange.height_cost_cancellation
#print axioms Optimlib.HeightRange.remaining_range_of_budget
#print axioms Optimlib.exists_integral_approximation
#print axioms Optimlib.exists_short_integral
#print axioms Optimlib.exists_integral_shift
#print axioms Optimlib.TranslationCount.approximate_center
#print axioms Optimlib.TranslationCount.compare_errors
#print axioms Optimlib.TranslationCount.weighted_cover
#print axioms Optimlib.TranslationCount.cross_error
#print axioms Optimlib.TranslationCount.cube
#print axioms Optimlib.TranslationCount.cube_dist
#print axioms Optimlib.TranslationCount.cube_close
#print axioms Optimlib.TranslationCount.cube_gap
#print axioms Optimlib.TranslationCount.fine_gap
#print axioms Optimlib.TranslationCount.bounded_span
#print axioms Optimlib.TranslationCount.arrangement_of_patches
#print axioms Optimlib.TranslationCount.geometry
#print axioms Optimlib.TranslationCount.choose_coordinates
#print axioms Optimlib.TranslationCount.exists_directions
#print axioms Optimlib.TranslationCount.site_comparison
#print axioms Optimlib.TranslationCount.radius_product
#print axioms Optimlib.TranslationCount.weighted_separation
#print axioms Optimlib.TranslationCount.Frame
#print axioms Optimlib.TranslationCount.target
#print axioms Optimlib.TranslationCount.tensor_shift
#print axioms Optimlib.TranslationCount.Patch
#print axioms Optimlib.TranslationCount.Stable.patch
#print axioms Optimlib.TranslationCount.Patch.shift
#print axioms Optimlib.TranslationCount.round_target
#print axioms Optimlib.TranslationCount.snap
#print axioms Optimlib.TranslationCount.radius
#print axioms Optimlib.TranslationCount.site
#print axioms Optimlib.TranslationCount.Inside
#print axioms Optimlib.TranslationCount.Same
#print axioms Optimlib.TranslationCount.Same.site_eq
#print axioms Optimlib.TranslationCount.site_fixed
#print axioms Optimlib.TranslationCount.Scale.cell_bounds
#print axioms Optimlib.TranslationCount.site_bounds
#print axioms Optimlib.TranslationCount.Same.dist_le
#print axioms Optimlib.TranslationCount.extend_site
#print axioms Optimlib.TranslationCount.drift
#print axioms Optimlib.TranslationCount.drift_mono
#print axioms Optimlib.TranslationCount.site_gap
#print axioms Optimlib.TranslationCount.Stable.frame
#print axioms Optimlib.TranslationCount.Scale
#print axioms Optimlib.TranslationCount.scale_of_width
#print axioms Optimlib.TranslationCount.Scale.room
#print axioms Optimlib.TranslationCount.Scale.eight
#print axioms Optimlib.TranslationCount.Scale.control
#print axioms Optimlib.TranslationCount.Direction.residual_eq
#print axioms Optimlib.TranslationCount.orthogonal_of_residual_eq
#print axioms Optimlib.TranslationCount.Stable.directions
#print axioms Optimlib.TranslationCount.target_expand
#print axioms Optimlib.TranslationCount.target_bound
#print axioms Optimlib.TranslationCount.inner_target
#print axioms Optimlib.TranslationCount.tensor_bounds
