/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unital Jordan product compatible with the given real inner product. Commutativity
makes linearity in the first argument sufficient. We do not assume associativity. -/
structure IsJordanProduct (prod : E → E → E) (unit : E) : Prop where
  add_left (x y z : E) : prod (x + y) z = prod x z + prod y z
  smul_left (a : ℝ) (x y : E) : prod (a • x) y = a • prod x y
  comm (x y : E) : prod x y = prod y x
  unit_right (x : E) : prod x unit = x
  jordan_identity (x y : E) : prod (prod x y) (prod x x) = prod x (prod y (prod x x))
  inner (x y z : E) : ⟪prod x y, z⟫ = ⟪x, prod y z⟫

namespace IsJordanProduct

variable {prod : E → E → E} {unit : E} (h : IsJordanProduct prod unit)

include h

theorem inner_unit (x y : E) : ⟪prod x y, unit⟫ = ⟪x, y⟫ := by
  rw [h.inner, h.unit_right]

/-- Pairing a Jordan square with the unit recovers the squared norm. -/
theorem inner_square_unit (x : E) : ⟪prod x x, unit⟫ = ‖x‖ ^ 2 := by
  rw [h.inner_unit, real_inner_self_eq_norm_sq]

theorem square_eq_zero_iff (x : E) : prod x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hnorm := h.inner_square_unit x
    rwa [hx, inner_zero_left, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hnorm
  · rintro rfl
    simpa using h.smul_left 0 0 0

end IsJordanProduct

end Optimlib
