/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section MeritAuxiliary

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- A nonzero singular root admits a solution outside the guaranteed ball. -/
theorem fb_auxiliary_large_solution :
    let x := vec (-3, -3)
    let y := vec (-4, -4)
    let k := vec (4, -8 / 5)
    socJordanMul (socFBRoot x y) k = socFischerBurmeister x y ∧ 3 < ‖k‖ := by
  have hr : socFBRoot (vec (-3, -3)) (vec (-4, -4)) = vec (5, 5) := by
    apply socJordanSqrt_unique (by norm_num)
    apply WithLp.ofLp_injective
    norm_num [socSquare, socJordanProduct, Real.inner_apply]
  constructor
  · rw [socJordanMul_apply, socFischerBurmeister_eq, hr]
    apply WithLp.ofLp_injective
    norm_num [socJordanProduct, Real.inner_apply]
  · rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    norm_num

/-- A bounded solution differs from this large solution but gives the same two products. -/
theorem fb_auxiliary_boundary_products :
    let x := vec (-3, -3)
    let y := vec (-4, -4)
    let k := vec (4, -8 / 5)
    ∃ h : V, socJordanProduct (socFBRoot x y) h = socFischerBurmeister x y ∧
      ‖h‖ ≤ 3 ∧ h ≠ k ∧ socJordanProduct x h = socJordanProduct x k ∧
        socJordanProduct y h = socJordanProduct y k := by
  intro x y k
  obtain ⟨h, hh, hb⟩ := exists_socFBRoot_mul_eq x y
  obtain ⟨hk, hlarge⟩ := fb_auxiliary_large_solution
  exact ⟨h, hh, hb, ne_of_apply_ne norm (hb.trans_lt hlarge).ne, socFBRoot_mul_unique hh hk⟩

end MeritAuxiliary

end Optimlib.Examples

#print axioms Optimlib.socJordanMul
#print axioms Optimlib.socJordanMul_apply
#print axioms Optimlib.exists_socFBRoot_mul_eq
#print axioms Optimlib.socFBRoot_mul_unique
#print axioms Optimlib.Examples.fb_auxiliary_large_solution
#print axioms Optimlib.Examples.fb_auxiliary_boundary_products
