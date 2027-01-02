module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Real

theorem interval_scale {p H : ℕ} {W : ℝ} (hp : 1 ≤ p) (hW : 1 < W)
    (hsize : 2 * (p : ℝ) ≤ W ^ (0.01 : ℝ)) (hH : W ^ (0.25 : ℝ) ≤ (H : ℝ)) :
    ∃ t : ℕ, 0 < t ∧ 2 * (p : ℝ) * W ^ (0.09 : ℝ) ≤ (t : ℝ) ∧
      ((H : ℝ) + 2 * ((2 * (p : ℝ) + 1) * p * t)) ^ p ≤ 2 * (H : ℝ) ^ p := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hW₀ := zero_lt_one.trans hW
  have h₁ : 1 ≤ W ^ (0.10 : ℝ) := one_le_rpow hW.le (by norm_num)
  let t := ⌈W ^ (0.10 : ℝ)⌉₊
  refine ⟨t, Nat.ceil_pos.mpr (zero_lt_one.trans_le h₁), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
    rw [← rpow_add hW₀, show (0.01 : ℝ) + 0.09 = 0.10 by norm_num]
    exact Nat.le_ceil _
  have ht : (t : ℝ) ≤ 2 * p * W ^ (0.10 : ℝ) := by
    refine (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans ?_
    nlinarith only [hp', h₁]
  have hbox : 2 * (p : ℝ) * (2 * ((2 * (p : ℝ) + 1) * p * t)) ≤ H := by
    calc
      _ ≤ 2 * (p : ℝ) * (2 * ((2 * (p : ℝ)) ^ 2 * p * (2 * p * W ^ (0.10 : ℝ)))) := by
        gcongr
        nlinarith only [hp']
      _ = (2 * (p : ℝ)) ^ 5 * W ^ (0.10 : ℝ) := by ring
      _ ≤ (W ^ (0.01 : ℝ)) ^ 5 * W ^ (0.10 : ℝ) := by gcongr
      _ ≤ W ^ (0.25 : ℝ) := by
        rw [← rpow_mul_natCast hW₀.le, ← rpow_add hW₀]
        exact rpow_le_rpow_of_exponent_le hW.le (by norm_num)
      _ ≤ _ := hH
  calc
    _ ≤ ((1 + 1 / 2 / (p : ℝ)) * H) ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_mul (1 : ℝ), one_mul, add_le_add_iff_left, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      linarith only [hbox]
    _ ≤ 2 * (H : ℝ) ^ p := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (one_add_div_pow_le_exp (by linarith only [hp'])).trans ?_
      exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

end Optimlib.RationalSubspace
