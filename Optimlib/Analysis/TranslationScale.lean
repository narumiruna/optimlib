module

public import Optimlib.Analysis.TranslationClass
public import Optimlib.Analysis.TranslationError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Real

/-- Tang and Lim (2026), arXiv:2612.27844, equations (25)–(29). -/
theorem group_scale {n m d : ℕ} {W : ℝ} (hn : 2 ≤ n) (hm : m ≤ d) (hd : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 100000 ≤ W) :
    1 < W ∧ 16 * (8 * (m : ℝ) * d) ≤ W ^ (0.09 : ℝ) ∧ 4 * (d : ℝ) < W ^ (1 / 100 : ℝ) ∧
      2 + (m : ℝ) ≤ W ^ (1 / 100 : ℝ) ∧ 8 ≤ W ^ (1 / 100 : ℝ) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hW : 1 < W := (one_lt_pow₀ hn' (by decide)).trans_le hw
  have hscale : (n : ℝ) ^ 11 ≤ W ^ (1 / 100 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num))
    rw [← rpow_natCast_mul (Nat.cast_nonneg _), ← rpow_natCast _ 11]
    exact rpow_le_rpow_of_exponent_le hn'.le (by norm_num)
  have hH : 8 * (n : ℝ) ^ 2 ≤ W ^ (1 / 100 : ℝ) := by
    refine le_trans ?_ ((pow_le_pow_right₀ hn'.le (by decide : 5 ≤ 11)).trans hscale)
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add]
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
  have hn₂ : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'.le
  have hd' : (d : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hd
  have hm' : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm.trans hd
  refine ⟨hW, ?_, by linarith only [hH, hn₂, hd'], by linarith only [hH, hn₂, hm'],
    by linarith only [hH, hn₂]⟩
  refine le_trans ?_ (hscale.trans (rpow_le_rpow_of_exponent_le hW.le (by norm_num)))
  rw [show (11 : ℕ) = 4 + (3 + 2 + 2) from rfl, pow_add, pow_add, pow_add]
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hn 4)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn 3) (hm.trans hd)) hd)

/-- Tang and Lim (2026), arXiv:2612.27844, equations (26) and (32). -/
theorem shift_bounds {W : ℝ} {q : ℕ} (hW : 1 < W) (hq : 1 ≤ q) (i : Fin (multiplicity W q)) :
    0 ≤ TranslationError.shift (W ^ (1 / 100 : ℝ)) q (i.val + 1) ∧
      TranslationError.shift (W ^ (1 / 100 : ℝ)) q (i.val + 1) < (W ^ (1 / 100 : ℝ)) ^ (90 : ℕ) := by
  have hW₀ := zero_lt_one.trans hW
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [TranslationError.shift, Nat.cast_add_one, add_sub_cancel_right]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity), show (90 : ℕ) = 18 + 72 from rfl, pow_add, mul_right_comm]
  exact mul_lt_mul_of_pos_right (Nat.lt_ceil.mp i.isLt) (by positivity)

end Optimlib.TranslationCount
