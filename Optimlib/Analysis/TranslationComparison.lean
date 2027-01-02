module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

/-- Tang and Lim, arXiv:2612.27844, Appendix C.3, (109)–(110). -/
theorem compare_errors {H q N δ a b : ℝ}
    (hN : 4 ≤ N) (hH : 1000 * N ^ 8 ≤ H) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : (H ^ 29)⁻¹ / q ^ 2 ≤ δ)
    (ha' : a ≤ 2 * ((H ^ 25)⁻¹ / q) + 2 * (H ^ 3 * q) * δ)
    (hb' : b ≤ N * ((H ^ 14)⁻¹ / q) + 2 * δ / ((H ^ 14)⁻¹ / q)) :
    2 * ((N ^ 3 * H ^ 60 / q) * (a + b) +
      H ^ 98 * (2 * N * ((H ^ 14)⁻¹ / q) * a + ((H ^ 25)⁻¹ / q) * b)) ≤
      H * (H ^ 75 + H ^ 88) * δ := by
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN₀ := zero_lt_one.trans_le hN₁
  have hH₁ : 1 ≤ H := by linarith only [hH, one_le_pow₀ (n := 8) hN₁]
  have hH₀ := zero_lt_one.trans_le hH₁
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hs
  have ha₁ : a ≤ 4 * H ^ 4 * q * δ := by
    have hr : (H ^ 25)⁻¹ / q ≤ H ^ 4 * q * δ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (by positivity))
      field_simp
    have ht : H ^ 3 * q * δ ≤ H ^ 4 * q * δ := by field_simp; exact hH₁
    linarith only [ha', hr, ht]
  have hb₁ : b ≤ 2 * N * H ^ 15 * q * δ := by
    have hk : (H ^ 14)⁻¹ / q ≤ H ^ 15 * q * δ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (by positivity))
      field_simp
    have ht : 2 * δ / ((H ^ 14)⁻¹ / q) ≤ N * H ^ 15 * q * δ := by
      field_simp
      exact (show 2 ≤ N by linarith only [hN]).trans (le_mul_of_one_le_left hN₀.le hH₁)
    linarith only [hb', mul_le_mul_of_nonneg_left hk hN₀.le, ht]
  have hab : a + b ≤ 3 * N * H ^ 15 * q * δ := by
    have h : 4 * H ^ 4 * q * δ ≤ N * H ^ 15 * q * δ := by gcongr; norm_num
    linarith only [ha₁, hb₁, h]
  rw [mul_add, mul_add H, add_mul]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    calc
      _ ≤ H * H ^ 60 / (3 * N * q) * (3 * N * H ^ 15 * q * δ) := by
        refine mul_le_mul ?_ hab (add_nonneg ha hb) (by positivity)
        field_simp
        rw [mul_right_comm]
        refine le_trans ?_ hH
        gcongr <;> norm_num
      _ = _ := by field_simp
  · calc
      _ ≤ 2 * (H ^ 98 * (2 * N * ((H ^ 14)⁻¹ / q) * (4 * H ^ 4 * q * δ) +
          ((H ^ 25)⁻¹ / q) * (2 * N * H ^ 15 * q * δ))) := by gcongr
      _ = 20 * N * H ^ 88 * δ := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hH
        exact mul_le_mul (by norm_num) (le_self_pow₀ hN₁ (by decide)) hN₀.le (by norm_num)

end Optimlib.TranslationCount
