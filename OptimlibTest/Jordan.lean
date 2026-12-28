/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section Jordan

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
local notation "V" => WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))

theorem jordan_square_soc (x : V) :
    ⟪socSquare x, socUnit _⟫ = ‖x‖ ^ 2 ∧ (socSquare x = 0 ↔ x = 0) :=
  ⟨socSquare_inner_socUnit x, (socJordanProduct_isJordanProduct _).square_eq_zero_iff x⟩

theorem jordan_square_psd (x : S) :
    ⟪jordanProduct x x, 1⟫ = ‖x‖ ^ 2 ∧ (jordanProduct x x = 0 ↔ x = 0) :=
  ⟨jordanProduct_self_inner_one x, (jordanProduct_isJordanProduct _).square_eq_zero_iff x⟩

/-- Orthogonal vector coordinates give a vanishing product, but the square is the unit. -/
theorem socJordanProduct_not_associative :
    let x : V := WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0))
    let y : V := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1))
    socJordanProduct (socJordanProduct x x) y ≠ socJordanProduct x (socJordanProduct x y) := by
  intro x y h
  have := congrArg (fun z : V => z.snd.snd) h
  norm_num [x, y, socJordanProduct, WithLp.prod_inner_apply, Real.inner_apply] at this

/-- Multiplication by the diagonal projection halves the off-diagonal entry each time. -/
theorem matrixJordanProduct_not_associative :
    let x : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 0])
    let y : S := ofMatrix !![0, 1; 1, 0] (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    jordanProduct (jordanProduct x x) y ≠ jordanProduct x (jordanProduct x y) := by
  intro x y h
  have := congrArg (fun z : S => z.toMatrix 0 1) h
  have hy : y.toMatrix = !![0, 1; 1, 0] := rfl
  norm_num [x, hy, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMul,
    dotProduct] at this

/-- Complementary rank-one matrices need not be diagonal. -/
theorem psd_rank_one_complementary :
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, -1]
    let x := ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star u).isHermitian
    let y := ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    x.toMatrix * y.toMatrix = 0 ∧ jordanProduct x y = 0 := by
  intro u v x y
  have hx : x ∈ positiveSemidefiniteCone (Fin 2) := Matrix.posSemidef_vecMulVec_self_star u
  have hy : y ∈ positiveSemidefiniteCone (Fin 2) := Matrix.posSemidef_vecMulVec_self_star v
  rw [jordanProduct_eq_zero_iff_mul_eq_zero hx hy, and_self,
    ← inner_eq_zero_iff_mul_eq_zero hx hy, inner_eq_trace]
  norm_num [x, y, u, v, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]

end Jordan

end Optimlib.Examples

#print axioms Optimlib.IsJordanProduct
#print axioms Optimlib.IsJordanProduct.inner_unit
#print axioms Optimlib.IsJordanProduct.inner_square_unit
#print axioms Optimlib.IsJordanProduct.square_eq_zero_iff
#print axioms Optimlib.trace_mul_eq_zero_iff_of_posSemidef
#print axioms Optimlib.SymmetricMatrix.jordanProduct
#print axioms Optimlib.SymmetricMatrix.toMatrix_jordanProduct
#print axioms Optimlib.SymmetricMatrix.toMatrix_jordanProduct_self
#print axioms Optimlib.SymmetricMatrix.jordanProduct_self_mem
#print axioms Optimlib.SymmetricMatrix.jordanProduct_comm
#print axioms Optimlib.SymmetricMatrix.jordanProduct_add_left
#print axioms Optimlib.SymmetricMatrix.jordanProduct_smul_left
#print axioms Optimlib.SymmetricMatrix.jordanProduct_one
#print axioms Optimlib.SymmetricMatrix.one_jordanProduct
#print axioms Optimlib.SymmetricMatrix.jordanProduct_jordan_identity
#print axioms Optimlib.SymmetricMatrix.jordanProduct_inner
#print axioms Optimlib.SymmetricMatrix.jordanProduct_isJordanProduct
#print axioms Optimlib.SymmetricMatrix.jordanProduct_self_inner_one
#print axioms Optimlib.SymmetricMatrix.inner_eq_zero_iff_mul_eq_zero
#print axioms Optimlib.SymmetricMatrix.jordanProduct_eq_zero_iff_mul_eq_zero
#print axioms Optimlib.socJordanProduct_inner
#print axioms Optimlib.socJordanProduct_isJordanProduct
#print axioms Optimlib.socSquare_inner_socUnit
#print axioms Optimlib.Examples.jordan_square_soc
#print axioms Optimlib.Examples.jordan_square_psd
#print axioms Optimlib.Examples.socJordanProduct_not_associative
#print axioms Optimlib.Examples.matrixJordanProduct_not_associative
#print axioms Optimlib.Examples.psd_rank_one_complementary
