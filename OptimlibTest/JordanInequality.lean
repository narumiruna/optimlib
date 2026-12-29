/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section JordanInequality

local notation "V" => WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))

/-- A negative scalar input is allowed. The inequality is strict on the transverse axis. -/
theorem jordan_norm_sq_add_strict :
    let x : V := WithLp.toLp 2 (-2, WithLp.toLp 2 (-1, 0))
    let y : V := WithLp.toLp 2 (2, WithLp.toLp 2 (2, 0))
    let z : V := WithLp.toLp 2 (3, WithLp.toLp 2 (2, 0))
    let d : V := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1))
    (∀ v : V, ‖socJordanProduct x v‖ ^ 2 + ‖socJordanProduct y v‖ ^ 2 ≤
      ‖socJordanProduct z v‖ ^ 2) ∧
    ‖socJordanProduct x d‖ ^ 2 + ‖socJordanProduct y d‖ ^ 2 < ‖socJordanProduct z d‖ ^ 2 := by
  intro x y z d
  constructor
  · apply socJordanProduct_norm_sq_add_le
    · norm_num [z, WithLp.norm_toLp_fst, Real.norm_eq_abs]
    · refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 ?_)) <;>
        norm_num [x, y, z, socSquare, socJordanProduct, WithLp.prod_inner_apply, Real.inner_apply]
  · norm_num [x, y, z, d, socJordanProduct, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_inner_apply, Real.inner_apply, Real.norm_eq_abs]

/-- Exchanging the first two coordinates of the root changes a spectral sign.
The square is unchanged, but the norm inequality fails. -/
theorem jordan_norm_sq_add_fails_outside_cone :
    let x : V := WithLp.toLp 2 (-2, WithLp.toLp 2 (-1, 0))
    let y : V := WithLp.toLp 2 (2, WithLp.toLp 2 (2, 0))
    let z : V := WithLp.toLp 2 (2, WithLp.toLp 2 (3, 0))
    let d : V := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1))
    z ∉ secondOrderCone _ ∧ socSquare z = socSquare x + socSquare y ∧
    ‖socJordanProduct z d‖ ^ 2 < ‖socJordanProduct x d‖ ^ 2 + ‖socJordanProduct y d‖ ^ 2 := by
  intro x y z d
  refine ⟨?_, ?_, ?_⟩
  · norm_num [z, WithLp.norm_toLp_fst, Real.norm_eq_abs]
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 ?_)) <;>
      norm_num [x, y, z, socSquare, socJordanProduct, WithLp.prod_inner_apply, Real.inner_apply]
  · norm_num [x, y, z, d, socJordanProduct, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_inner_apply, Real.inner_apply, Real.norm_eq_abs]

end JordanInequality

end Optimlib.Examples

#print axioms Optimlib.socJordanProduct_norm_sq_add_le
#print axioms Optimlib.Examples.jordan_norm_sq_add_strict
#print axioms Optimlib.Examples.jordan_norm_sq_add_fails_outside_cone
