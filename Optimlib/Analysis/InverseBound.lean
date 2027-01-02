module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n k d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem norm_matrix_le_of_entries (hn : 2 ≤ n) (h : ∀ i j, |A i j| ≤ (n : ℝ) ^ k) :
    ‖A‖ ≤ (n : ℝ) ^ (k + 1) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine (l2_opNorm_le_sqrt_card_mul_norm A).trans ?_
  rw [Fintype.card_fin, Real.sqrt_mul_self hn₀.le, pow_succ']
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff (by positivity)).mpr h) hn₀.le

theorem norm_inverse_le_of_det (hn : 2 ≤ n) (h : ∀ i j, |A i j| ≤ (n : ℝ) ^ k)
    (hd : ((n : ℝ) ^ d)⁻¹ ≤ |A.det|) :
    ‖A⁻¹‖ ≤ (n : ℝ) ^ (d + (k + 1) * n + 1) := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  apply norm_matrix_le_of_entries hn
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_inv, pow_add]
  refine mul_le_mul (inv_le_of_inv_le₀ (by positivity) hd) ?_ (abs_nonneg _) (by positivity)
  rw [adjugate_apply]
  have hu (r s : Fin n) : |A.updateRow j (Pi.single i 1) r s| ≤ (n : ℝ) ^ k := by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · rw [abs_one]
      exact one_le_pow₀ hn₁
    · rw [abs_zero]
      positivity
    · exact h r s
  refine (Matrix.det_le (abv := AbsoluteValue.abs) hu).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul, pow_mul, pow_succ', mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.factorial_le_pow n

end Optimlib
