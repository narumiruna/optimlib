module

public import Optimlib.Cone.PositiveSemidefinite.Basic
import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tang and Lim (2026), arXiv:2612.27844, Appendix F.1. -/
theorem posSemidef_iff_charpoly_neg_coeff_nonneg (X : SymmetricMatrix ι) :
    X.toMatrix.PosSemidef ↔ ∀ k < Fintype.card ι, 0 ≤ (-X.toMatrix).charpoly.coeff k := by
  have hchar : (-X.toMatrix).charpoly =
      ∏ i, (Polynomial.X + C (X.isHermitian.eigenvalues i)) := by
    conv_lhs =>
      rw [X.isHermitian.spectral_theorem, ← map_neg, Unitary.conjStarAlgAut_apply,
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.diagonal_neg, Matrix.charpoly_diagonal]
  rw [X.isHermitian.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h k hk
    rw [hchar, Finset.prod_X_add_C_coeff _ _ hk.le]
    exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => h i
  · intro h i
    refine le_of_not_gt fun hi => ?_
    have ht : 0 < -X.isHermitian.eigenvalues i := neg_pos.mpr hi
    have hpos : 0 < (-X.toMatrix).charpoly.eval (-X.isHermitian.eigenvalues i) := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, (-X.toMatrix).charpoly_monic.coeff_natDegree,
        one_mul, Matrix.charpoly_natDegree_eq_dim]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k hk =>
        mul_nonneg (h k (Finset.mem_range.mp hk)) (pow_nonneg ht.le _)) (pow_pos ht _)
    apply hpos.ne'
    rw [hchar, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Optimlib.SymmetricMatrix
