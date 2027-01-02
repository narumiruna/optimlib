module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Real

/-- Tang and Lim (2026), arXiv:2612.27844, equations (41) and (43). -/
theorem width_bounds {n m d : ℕ} {W : ℝ} (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 4)
    (hw : (n : ℝ) ^ 100000 ≤ W) :
    1 < W ∧ (m : ℝ) * W ^ (0.97 : ℝ) ≤ W ^ (0.98 : ℝ) ∧
      (W + 2 * W ^ (0.98 : ℝ)) ^ d ≤ 2 * W ^ d := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hW : 1 < W := hn'.trans_le ((le_self_pow₀ hn'.le (by decide)).trans hw)
  have hW₀ := zero_lt_one.trans hW
  have hscale : (n : ℝ) ^ 6 ≤ W ^ (0.01 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num))
    rw [← rpow_natCast_mul (Nat.cast_nonneg _), ← rpow_natCast _ 6]
    exact rpow_le_rpow_of_exponent_le hn'.le (by norm_num)
  refine ⟨hW, ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ (n : ℝ) ^ 6 :=
      (show (m : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast hm).trans
        (pow_le_pow_right₀ hn'.le (by decide))
    refine (mul_le_mul_of_nonneg_right (hm'.trans hscale) (by positivity)).trans ?_
    rw [← rpow_add hW₀]
    norm_num
  · have hd' : 4 * (d : ℝ) ≤ (n : ℝ) ^ 6 := by
      rw [show (6 : ℕ) = 2 + 4 by decide, pow_add]
      exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hd
    have hsize : 4 * (d : ℝ) * W ^ (0.98 : ℝ) ≤ W := by
      refine (mul_le_mul_of_nonneg_right (hd'.trans hscale) (by positivity)).trans ?_
      rw [← rpow_add hW₀]
      exact rpow_le_self_of_one_le hW.le (by norm_num)
    rw [← div_le_iff₀ (pow_pos hW₀ d), ← div_pow,
      ← log_le_log_iff (by positivity) zero_lt_two, log_pow]
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity))
      (Nat.cast_nonneg d)).trans (le_trans ?_ (one_sub_inv_le_log_of_pos zero_lt_two))
    rw [div_sub_one hW₀.ne', ← mul_div_assoc, div_le_iff₀ hW₀]
    linarith only [hsize]

end Optimlib.TranslationCount
