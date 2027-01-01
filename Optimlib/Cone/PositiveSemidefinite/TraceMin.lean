module

public import Optimlib.Cone.PositiveSemidefinite.MinEigenvalue

@[expose] public section

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_le_trace_of_posSemidef {x : SymmetricMatrix ι} (hx : x.toMatrix.PosSemidef) :
    ‖x‖ ≤ x.toMatrix.trace := by
  apply le_of_sq_le_sq _ hx.trace_nonneg
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace, x.isHermitian.trace_eq_sum_eigenvalues]
  conv_lhs => rw [x.isHermitian.spectral_theorem]
  rw [← map_mul, Matrix.diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]
  simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, sq] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hx.eigenvalues_nonneg i)

theorem norm_le_inner_one_of_posSemidef (Y : SymmetricMatrix ι) (hy : Y.toMatrix.PosSemidef) :
    ‖Y‖ ≤ ⟪(1 : SymmetricMatrix ι), Y⟫ := by
  rw [inner_eq_trace, toMatrix_one, Matrix.one_mul]
  exact norm_le_trace_of_posSemidef hy

variable [Nonempty ι]

theorem exists_trace_minimizer (X : SymmetricMatrix ι) :
    ∃ Y : SymmetricMatrix ι, Y.toMatrix.PosSemidef ∧ ⟪(1 : SymmetricMatrix ι), Y⟫ = (1 : ℝ) ∧
      ‖Y‖ ≤ 1 ∧ ⟪X, Y⟫ = X.minEigenvalue := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty X.isHermitian.eigenvalues
  have h := Matrix.posSemidef_vecMulVec_self_star (X.isHermitian.eigenvectorBasis i).ofLp
  let Y := ofMatrix _ h.isHermitian
  have ht : ⟪(1 : SymmetricMatrix ι), Y⟫ = 1 := by
    unfold Y
    rw [inner_eq_trace, toMatrix_one, Matrix.one_mul, toMatrix_ofMatrix,
      Matrix.trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      real_inner_self_eq_norm_sq, X.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
  refine ⟨Y, h, ht, (Y.norm_le_inner_one_of_posSemidef h).trans_eq ht, ?_⟩
  unfold Y
  rw [inner_eq_trace, toMatrix_ofMatrix, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, minEigenvalue, hi]
  exact (X.isHermitian.eigenvalues_eq i).symm

theorem abs_minEigenvalue_le_norm (X : SymmetricMatrix ι) : |X.minEigenvalue| ≤ ‖X‖ := by
  obtain ⟨Y, _, _, hY, hXY⟩ := X.exists_trace_minimizer
  rw [← hXY]
  exact (abs_real_inner_le_norm X Y).trans (mul_le_of_le_one_right (norm_nonneg X) hY)

theorem minEigenvalue_mul_trace_le_inner (X Y : SymmetricMatrix ι) (hY : Y.toMatrix.PosSemidef) :
    X.minEigenvalue * ⟪(1 : SymmetricMatrix ι), Y⟫ ≤ ⟪X, Y⟫ := by
  rw [← sub_nonneg, ← real_inner_smul_left, ← inner_sub_left, inner_eq_trace]
  exact trace_mul_nonneg_of_posSemidef ((X.le_minEigenvalue_iff _).mp le_rfl) hY

end Optimlib.SymmetricMatrix
