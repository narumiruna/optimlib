module

public import Mathlib.Analysis.Matrix.LDL

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Optimlib

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}

theorem ldl_lower_one (h : S.PosDef) (i : Fin n) : LDL.lower h i i = 1 := by
  have hi : LDL.lowerInv h i i = 1 := by
    let := Sᵀ.toNormedAddCommGroup h.transpose
    let := Sᵀ.toInnerProductSpace h.transpose.posSemidef
    have hg := congrFun (InnerProductSpace.gramSchmidt_def'' ℝ (Pi.basisFun ℝ (Fin n)) i) i
    rw [Pi.basisFun_apply, Pi.single_eq_same, Pi.add_apply, Finset.sum_apply,
      Finset.sum_eq_zero, add_zero] at hg
    · exact hg.symm
    intro j hj
    rw [Pi.smul_apply, smul_eq_mul]
    have hji := Finset.mem_Iio.mp hj
    exact mul_eq_zero_of_right _ (LDL.isLowerTriangular_lowerInv h hji)
  have hprod : LDL.lower h * LDL.lowerInv h = 1 := Matrix.inv_mul_of_invertible _
  have hd := IsLowerTriangular.diag_mul (LDL.isLowerTriangular_lower h)
    (LDL.isLowerTriangular_lowerInv h)
  simpa only [hprod, diag_apply, one_apply_eq, Pi.mul_apply, hi, mul_one] using congrFun hd.symm i

end Optimlib
