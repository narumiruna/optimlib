/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan
public import Optimlib.Cone.SecondOrder.JordanProduct

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The SOC product is compatible with the inner product on the scalar-first coordinates. -/
theorem socJordanProduct_inner (x y z : V) :
    ⟪socJordanProduct x y, z⟫ = ⟪x, socJordanProduct y z⟫ := by
  simp only [WithLp.prod_inner_apply, socJordanProduct, WithLp.fst, WithLp.snd,
    Real.inner_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The SOC product and its unit satisfy the Jordan laws. -/
theorem socJordanProduct_isJordanProduct (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsJordanProduct (socJordanProduct (E := E)) (socUnit E) where
  add_left := socJordanProduct_add_left
  smul_left := socJordanProduct_smul_left
  comm := socJordanProduct_comm
  unit_right := socJordanProduct_socUnit_right
  jordan_identity := socJordanProduct_jordan_identity
  inner := socJordanProduct_inner

theorem socSquare_inner_socUnit (x : V) : ⟪socSquare x, socUnit E⟫ = ‖x‖ ^ 2 :=
  (socJordanProduct_isJordanProduct E).inner_square_unit x

end Optimlib
