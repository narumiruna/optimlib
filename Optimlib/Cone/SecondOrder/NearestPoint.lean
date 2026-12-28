/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.FischerBurmeister
public import Optimlib.Problem.NearestPoint

public section

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Fischer–Burmeister equation tests optimality of a nearest point in the SOC. -/
theorem mem_minimizers_iff_socFischerBurmeister (z p : WithLp 2 (ℝ × E)) :
    p ∈ minimizers (halfSquaredDist z) (secondOrderCone E : Set (WithLp 2 (ℝ × E))) ↔
      socFischerBurmeister p (p - z) = 0 := by
  rw [mem_minimizers_iff_coneProjection, socFischerBurmeister_eq_zero_iff_projection,
    sub_sub_cancel]

end Optimlib
