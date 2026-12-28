/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Projection
public import Optimlib.Cone.SecondOrder.SelfDuality

public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two points are complementary in the second-order cone exactly when the projection
of their difference is the first point. -/
theorem secondOrderCone_projection_sub_eq_iff (x y : WithLp 2 (ℝ × E)) :
    coneProjection (secondOrderCone E) (x - y) = x ↔
      x ∈ secondOrderCone E ∧ y ∈ secondOrderCone E ∧ ⟪x, y⟫ = 0 := by
  rw [coneProjection_sub_eq_iff, innerDual_secondOrderCone]

end Optimlib
