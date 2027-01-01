module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Optimlib.Convex.NuclearNorm
import Optimlib.Analysis.GramEnergy

@[expose] public section

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι]

noncomputable def matrixNuclearNorm (A : Matrix ι ι ℝ) : ℝ :=
  nuclearNorm (WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2))

theorem matrixNuclearNorm_nonneg (A : Matrix ι ι ℝ) : 0 ≤ matrixNuclearNorm A :=
  nuclearNorm_nonneg _

private theorem trace_mul_eq_inner (A X : Matrix ι ι ℝ) :
    (A * X).trace = ⟪WithLp.toLp 2 (fun p : ι × ι => A p.2 p.1),
      WithLp.toLp 2 (fun p : ι × ι => X p.1 p.2)⟫ := by
  rw [frobenius_inner_eq_sum_entries, Matrix.trace, Finset.sum_comm]
  rfl

open scoped Matrix.Norms.L2Operator in
private theorem opNorm_eq_norm_frobeniusEquiv_transpose [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖A‖ = ‖frobeniusEquiv ι ι (WithLp.toLp 2 (fun p : ι × ι => A p.2 p.1))‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

open scoped Matrix.Norms.L2Operator in
theorem abs_trace_mul_le_opNorm_mul_nuclearNorm [DecidableEq ι] (A X : Matrix ι ι ℝ) :
    |(A * X).trace| ≤ ‖A‖ * matrixNuclearNorm X := by
  rw [trace_mul_eq_inner, opNorm_eq_norm_frobeniusEquiv_transpose]
  exact abs_inner_le_opNorm_mul_nuclearNorm _ _

open scoped Matrix.Norms.Frobenius

private theorem matrixNuclearNorm_mul_transpose_le (V U : Matrix ι ι ℝ) :
    matrixNuclearNorm (V * Uᵀ) ≤ ‖V‖ * ‖U‖ := by
  classical
  let X : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (fun p => (V * Uᵀ) p.1 p.2)
  let Z := (frobeniusEquiv ι ι).symm (operatorPolar (frobeniusEquiv ι ι X))
  let A : Matrix ι ι ℝ := fun i j => Z (j, i)
  have hA : (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤ 1 := by
    rw [opNorm_eq_norm_frobeniusEquiv_transpose]
    change ‖frobeniusEquiv ι ι Z‖ ≤ 1
    simp only [Z, ContinuousLinearEquiv.apply_symm_apply]
    exact norm_operatorPolar_le_one _
  calc
    matrixNuclearNorm (V * Uᵀ) = (A * (V * Uᵀ)).trace := by
      rw [trace_mul_eq_inner]
      exact nuclearNorm_eq_inner_operatorPolar X
    _ ≤ ‖A * V‖ * ‖Uᵀ‖ := by
      rw [← Matrix.mul_assoc]
      exact (Real.le_norm_self _).trans (Matrix.norm_trace_mul_le_frobenius_norm _ _)
    _ ≤ ‖V‖ * ‖U‖ := by
      rw [Matrix.frobenius_norm_transpose]
      exact mul_le_mul_of_nonneg_right ((opNorm_mul_frobenius_le A V).trans
        (mul_le_of_le_one_left (norm_nonneg _) hA)) (norm_nonneg _)

private theorem matrixNuclearNorm_add_le (X Y : Matrix ι ι ℝ) :
    matrixNuclearNorm (X + Y) ≤ matrixNuclearNorm X + matrixNuclearNorm Y :=
  nuclearNorm_add_le (WithLp.toLp 2 (fun p : ι × ι => X p.1 p.2))
    (WithLp.toLp 2 (fun p : ι × ι => Y p.1 p.2))

theorem matrixNuclearNorm_gram_sub_le (V U : Matrix ι ι ℝ) :
    matrixNuclearNorm (V * Vᵀ - U * Uᵀ) ≤ (‖V‖ + ‖U‖) * ‖V - U‖ := by
  have h : V * Vᵀ - U * Uᵀ = V * (V - U)ᵀ + (V - U) * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  rw [h, add_mul, mul_comm ‖U‖]
  exact (matrixNuclearNorm_add_le _ _).trans
    (add_le_add (matrixNuclearNorm_mul_transpose_le _ _) (matrixNuclearNorm_mul_transpose_le _ _))

end Optimlib
