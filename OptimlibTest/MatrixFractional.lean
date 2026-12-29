/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib.Examples

/-- The continuous linear operator convention agrees with the coordinate formula. -/
theorem matrixFractional_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (X : SymmetricMatrix ι) :
    matrixFractional x X = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) X.toMatrix⁻¹ x⟫ :=
  (Matrix.inner_toEuclideanCLM _ _ _).symm

/-- In one dimension the epigraph is exactly that of quadratic-over-linear
on the positive scale domain. -/
theorem matrixFractional_scalar (u t : ℝ) {s : ℝ} (hs : 0 < s) :
    let x : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ => u)
    let X := SymmetricMatrix.ofMatrix _ (Matrix.isHermitian_diagonal (fun _ : Unit => s))
    X.toMatrix.PosDef ∧ matrixFractional x X = u ^ 2 / s ∧
      (u ^ 2 / s ≤ t ↔ matrixFractionalBlock x X t ∈ positiveSemidefiniteCone _) := by
  intro x X
  have hX : X.toMatrix.PosDef := Matrix.PosDef.diagonal fun _ => hs
  have he : matrixFractional x X = u ^ 2 / s := by
    simp [matrixFractional, X, x, Matrix.mulVec, dotProduct, Ring.inverse_eq_inv]
    ring
  exact ⟨hX, he, he ▸ matrixFractional_le_iff x hX t⟩

/-- At `X = [[2,1],[1,1]]`, the inverse quadratic form on `(1,2)` equals 5.
The block is semidefinite at that height, but not at 4. -/
theorem matrixFractional_off_diagonal :
    let X : SymmetricMatrix (Fin 2) := SymmetricMatrix.ofMatrix !![2, 1; 1, 1] (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    X.toMatrix.PosDef ∧ matrixFractional x X = 5 ∧
      matrixFractionalBlock x X 5 ∈ positiveSemidefiniteCone _ ∧
      matrixFractionalBlock x X 4 ∉ positiveSemidefiniteCone _ := by
  intro X x
  have hX' : X.toMatrix = !![2, 1; 1, 1] := rfl
  have hX : X.toMatrix.PosDef := by
    let v : Fin 2 → ℝ := ![1, 1]
    have he : X.toMatrix = Matrix.diagonal ![1, 0] + Matrix.vecMulVec v (star v) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [hX', v]
    have hp : X.toMatrix.PosSemidef := by
      rw [he]
      exact (Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)).add
        (Matrix.posSemidef_vecMulVec_self_star v)
    exact hp.posDef_iff_det_ne_zero.mpr (by norm_num [hX', Matrix.det_fin_two])
  have h : matrixFractional x X = 5 := by
    rw [matrixFractional, Matrix.inv_def, Matrix.adjugate_fin_two]
    norm_num [hX', x, Matrix.det_fin_two, Ring.inverse_eq_inv, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨hX, h, (matrixFractional_le_iff x hX _).mp h.le, ?_⟩
  rw [← matrixFractional_le_iff x hX, h]
  norm_num

/-- Total inversion assigns zero to the zero matrix. For a nonzero vector the
resulting bound at height zero is true, but the block has a negative direction. -/
theorem matrixFractional_singular :
    let x : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ => 1)
    let X : SymmetricMatrix Unit := 0
    x ≠ 0 ∧ ¬X.toMatrix.PosDef ∧ matrixFractional x X = 0 ∧
      matrixFractionalBlock x X 0 ∉ positiveSemidefiniteCone _ := by
  intro x X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrArg (fun z : EuclideanSpace ℝ Unit => z ()) he
    norm_num [x] at h
  · intro hX
    have h := hX.diag_pos (i := ())
    norm_num [X] at h
  · simp [matrixFractional, X]
  · intro h
    have hp := ((mem_positiveSemidefiniteCone _).mp h).dotProduct_mulVec_nonneg
      (Sum.elim (fun _ => 1) (fun _ => -1))
    norm_num [matrixFractionalBlock, x, X, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] at hp

end Optimlib.Examples

#print axioms Optimlib.matrixFractionalBlock
#print axioms Optimlib.matrixFractionalBlock_linear
#print axioms Optimlib.matrixFractional
#print axioms Optimlib.matrixFractional_le_iff
#print axioms Optimlib.convexOn_matrixFractional
#print axioms Optimlib.Examples.matrixFractional_inner
#print axioms Optimlib.Examples.matrixFractional_scalar
#print axioms Optimlib.Examples.matrixFractional_off_diagonal
#print axioms Optimlib.Examples.matrixFractional_singular
