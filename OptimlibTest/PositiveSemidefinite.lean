/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- Self-duality includes the zero matrix even when the index type is empty. -/
theorem psd_zero :
    (0 : SymmetricMatrix (Fin 0)) ∈ ProperCone.innerDual (positiveSemidefiniteCone (Fin 0)) := by
  rw [innerDual_positiveSemidefiniteCone, mem_positiveSemidefiniteCone,
    SymmetricMatrix.toMatrix_zero]
  exact Matrix.PosSemidef.zero

/-- Both off-diagonal entries of this rank-one matrix contribute to the squared norm. -/
theorem psd_rank_one :
    let v : Fin 2 → ℝ := ![1, -1]
    let x := SymmetricMatrix.ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    x ∈ positiveSemidefiniteCone (Fin 2) ∧ ⟪x, x⟫ = 4 := by
  refine ⟨(mem_positiveSemidefiniteCone _).mpr (Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
  rw [SymmetricMatrix.inner_eq_trace]
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]

/-- A positive trace does not compensate for a negative eigenvalue. -/
theorem psd_negative_eigenvalue :
    let d : Fin 2 → ℝ := ![-1, 2]
    let x := SymmetricMatrix.ofMatrix _ (Matrix.isHermitian_diagonal d)
    (∃ i, x.isHermitian.eigenvalues i < 0) ∧ x ∉ positiveSemidefiniteCone (Fin 2) := by
  intro d x
  have hx : x ∉ positiveSemidefiniteCone (Fin 2) := by
    rw [mem_positiveSemidefiniteCone, show x.toMatrix = Matrix.diagonal d from rfl,
      Matrix.posSemidef_diagonal_iff]
    intro h
    norm_num [d] at h
  refine ⟨?_, hx⟩
  rw [mem_positiveSemidefiniteCone_iff_eigenvalues_nonneg] at hx
  exact not_forall.mp hx |>.imp fun _ h => lt_of_not_ge h

end Optimlib.Examples

#print axioms Optimlib.SymmetricMatrix
#print axioms Optimlib.SymmetricMatrix.toMatrix
#print axioms Optimlib.SymmetricMatrix.ofMatrix
#print axioms Optimlib.SymmetricMatrix.isHermitian
#print axioms Optimlib.SymmetricMatrix.isSymm
#print axioms Optimlib.SymmetricMatrix.ext
#print axioms Optimlib.SymmetricMatrix.toMatrix_ofMatrix
#print axioms Optimlib.SymmetricMatrix.ofMatrix_toMatrix
#print axioms Optimlib.SymmetricMatrix.toMatrix_zero
#print axioms Optimlib.SymmetricMatrix.toMatrix_add
#print axioms Optimlib.SymmetricMatrix.toMatrix_neg
#print axioms Optimlib.SymmetricMatrix.toMatrix_sub
#print axioms Optimlib.SymmetricMatrix.toMatrix_smul
#print axioms Optimlib.SymmetricMatrix.toMatrix_one
#print axioms Optimlib.SymmetricMatrix.inner_eq_trace
#print axioms Optimlib.SymmetricMatrix.norm_eq_frobenius
#print axioms Optimlib.SymmetricMatrix.continuous_toMatrix
#print axioms Optimlib.isClosed_positiveSemidefiniteCone
#print axioms Optimlib.positiveSemidefiniteCone
#print axioms Optimlib.convex_positiveSemidefiniteCone
#print axioms Optimlib.mem_positiveSemidefiniteCone
#print axioms Optimlib.mem_positiveSemidefiniteCone_iff_eigenvalues_nonneg
#print axioms Optimlib.trace_mul_nonneg_of_posSemidef
#print axioms Optimlib.mem_positiveSemidefiniteCone_iff_inner_nonneg
#print axioms Optimlib.innerDual_positiveSemidefiniteCone
#print axioms Optimlib.Examples.psd_zero
#print axioms Optimlib.Examples.psd_rank_one
#print axioms Optimlib.Examples.psd_negative_eigenvalue
