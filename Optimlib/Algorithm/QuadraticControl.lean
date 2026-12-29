/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.GradientDescent
public import Optimlib.Problem.QuadraticControl

/-!
# Gradient descent for Tikhonov regularization

The step `1 / (‖A‖² + r)` uses only the operator norm and the positive control weight.
The resulting comparison bound applies in particular to the unique optimal control.
-/

public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (A : U →L[ℝ] Y) (b : Y) {r : ℝ}

/-- The geometric gap estimate starts at index zero. With `A = 0` one step suffices. -/
theorem gradientDescent_tikhonov_gap_le_geometric (hr : 0 < r) (u₀ p : U) (k : ℕ) :
    tikhonov A b r (gradientDescent (tikhonov A b r) (‖A‖ ^ 2 + r)⁻¹ u₀ k) - tikhonov A b r p ≤
      (1 - r / (‖A‖ ^ 2 + r)) ^ k * (tikhonov A b r u₀ - tikhonov A b r p) :=
  gradientDescent_gap_le_geometric
    (fun u => (hasGradientAt_tikhonov A b r u).differentiableAt)
    (lipschitzWith_gradient_tikhonov A b hr.le)
    (NNReal.coe_pos.mp (add_pos_of_nonneg_of_pos (sq_nonneg ‖A‖) hr))
    (gradientDescent_succ _ _ u₀) hr (strongConvexOn_tikhonov A b r)
    (le_add_of_nonneg_left (sq_nonneg _)) p k

/-- The iterates converge in norm to the optimal control from every starting point. -/
theorem gradientDescent_tikhonov_tendsto (hr : 0 < r) (u₀ : U) {p : U}
    (hp : p ∈ minimizers (tikhonov A b r) univ) :
    Tendsto (gradientDescent (tikhonov A b r) (‖A‖ ^ 2 + r)⁻¹ u₀) atTop (𝓝 p) :=
  gradientDescent_tendsto_of_strongConvexOn
    (fun u => (hasGradientAt_tikhonov A b r u).differentiableAt)
    (lipschitzWith_gradient_tikhonov A b hr.le)
    (NNReal.coe_pos.mp (add_pos_of_nonneg_of_pos (sq_nonneg ‖A‖) hr))
    (gradientDescent_succ _ _ u₀) hr (strongConvexOn_tikhonov A b r)
    (le_add_of_nonneg_left (sq_nonneg _)) hp.2

end Optimlib
