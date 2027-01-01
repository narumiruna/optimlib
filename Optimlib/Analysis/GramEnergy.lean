module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem opNorm_mul_frobenius_le (A V : Matrix ι ι ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A * V‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖A‖) *
        (open scoped Matrix.Norms.Frobenius in ‖V‖) := by
  have hcols (M : Matrix ι ι ℝ) :
      (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) =
        ∑ j, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
      Finset.sum_comm]
    simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq, Matrix.col_apply]
  refine le_of_sq_le_sq ?_ (mul_nonneg (open scoped Matrix.Norms.L2Operator in norm_nonneg A)
    (open scoped Matrix.Norms.Frobenius in norm_nonneg V))
  rw [mul_pow, hcols, hcols, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.col_mul_eq_mulVec_col, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (V.col j)) 2

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem gram_projection_error_le {Z K : Matrix ι ι ℝ} (hZ : Z.PosDef) (hK : K.IsSymm)
    (hkzk : K * Z * K = K) (V : Matrix ι ι ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖V - (1 - K * Z) * V‖ ^ 2) ≤
      (open scoped Matrix.Norms.L2Operator in ‖K‖) * (Z * (V * Vᵀ)).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hZ.posSemidef.nonneg
  have hKstar : star K = K := (Matrix.isHermitian_iff_isSymm.mpr hK).eq
  have hA : ‖K * star B‖ ^ 2 = ‖K‖ := by
    rw [CStarRing.norm_sq', star_mul, star_star, hKstar, ← Matrix.mul_assoc,
      Matrix.mul_assoc K, ← hB, hkzk]
  have hV : (open scoped Matrix.Norms.Frobenius in ‖B * V‖ ^ 2) =
      (Z * (V * Vᵀ)).trace := by
    calc
      _ = (B * V * star (B * V)).trace := Matrix.frobenius_norm_sq_eq_trace _
      _ = _ := by
        rw [star_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B, Matrix.trace_mul_cycle,
          ← hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel, ← hA, ← hV, ← mul_pow,
    hB, ← Matrix.mul_assoc K, Matrix.mul_assoc _ B V]
  open scoped Matrix.Norms.Frobenius in
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_mul_frobenius_le _ _) 2

end Optimlib
