module

public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

open scoped Matrix.Norms.Frobenius
open Matrix

private theorem corrected_term {n : ℕ} {R z d : ℝ} {u v : Fin n → ℝ}
    (hR : 4 ≤ R) (hz : 0 < z) (hd : z ≤ d) (hu : ∀ k, |u k| ≤ 1)
    (hv : ∀ k, |v k - u k| ≤ z / (d * R ^ 3)) :
    ‖d • vecMulVec v v - d • vecMulVec u u‖ ≤ n * (3 * z) := by
  have hd' := hz.trans_le hd
  have hε (k : Fin n) : |v k - u k| ≤ z / d :=
    (hv k).trans (div_le_div_of_nonneg_left hz.le hd'
      (le_mul_of_one_le_right hd'.le (one_le_pow₀ (by linarith))))
  refine (frobenius_norm_le_sqrt_card_mul_norm _).trans ?_
  rw [Fintype.card_fin, Real.sqrt_mul_self (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff (by positivity)).mpr ?_) (by positivity)
  intro i j
  have hvj : |v j| ≤ 2 := by
    have h := (hε j).trans (div_le_one_of_le₀ hd hd'.le)
    linarith [abs_sub_abs_le_abs_sub (v j) (u j), hu j]
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, vecMulVec_apply,
    vecMulVec_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hd']
  calc
    _ ≤ d * (|v i - u i| * |v j| + |u i| * |v j - u j|) := by
      rw [← abs_mul, ← abs_mul, sub_mul, mul_sub]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hd'.le
    _ ≤ d * (z / d * 2 + 1 * (z / d)) := by gcongr <;> first | apply hε | apply hu
    _ = 3 * z := by
      rw [mul_add, one_mul, ← mul_assoc, mul_div_cancel₀ _ hd'.ne']
      ring

theorem corrected_sum {n : ℕ} {R z : ℝ} {H L V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (I : Finset (Fin n)) (hR : 4 ≤ R) (hn : (n : ℝ) ≤ R) (hz : 0 < z)
    (ht : ‖H - ∑ i ∈ I, d i • vecMulVec (L.col i) (L.col i)‖ ≤ n * z)
    (hd : ∀ i ∈ I, z ≤ d i) (hL : ∀ k i, |L k i| ≤ 1)
    (hv : ∀ i ∈ I, ∀ k, |V k i - L k i| ≤ z / (d i * R ^ 3)) :
    ‖(∑ i ∈ I, d i • vecMulVec (V.col i) (V.col i)) - H‖ ≤ z * R ^ 4 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ i ∈ I, d i • vecMulVec (L.col i) (L.col i)) _).trans ?_
  rw [← Finset.sum_sub_distrib, norm_sub_rev _ H]
  refine (add_le_add ((norm_sum_le _ _).trans
    (I.sum_le_card_nsmul _ (n * (3 * z)) fun i hi =>
      corrected_term hR hz (hd i hi) (fun k => hL k i) (hv i hi))) ht).trans ?_
  have hc : (I.card : ℝ) ≤ n := by exact_mod_cast I.card_le_univ.trans_eq (Fintype.card_fin n)
  rw [nsmul_eq_mul]
  calc
    _ = (3 * I.card + 1) * n * z := by ring
    _ ≤ R ^ 2 * R ^ 2 * z := by gcongr <;> nlinarith
    _ = z * R ^ 4 := by ring

end Optimlib.PairedPivot
