/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The quadratic objective with Hessian `A` when `A` is symmetric. -/
noncomputable def quadraticObjective (A : H →L[ℝ] H) (b x : H) : ℝ :=
  1 / 2 * ⟪A x, x⟫ - ⟪b, x⟫

variable {A : H →L[ℝ] H}

/-- A symmetric quadratic has affine gradient `A x - b`. -/
theorem hasGradientAt_quadraticObjective (hs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (b x : H) :
    HasGradientAt (quadraticObjective A b) (A x - b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2)
  refine (h.fun_sub ((hasFDerivAt_const b x).inner ℝ (hasFDerivAt_id x))).congr_fderiv ?_
  ext y
  change 1 / 2 * (⟪A x, y⟫ + ⟪A y, x⟫) - (⟪b, y⟫ + ⟪(0 : H), x⟫) = ⟪A x - b, y⟫
  rw [hs y x, real_inner_comm (A x) y, inner_zero_left, inner_sub_left]
  ring

end Optimlib
