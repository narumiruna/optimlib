module

public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SharedMeasurements

variable {n : ℕ} {x a b c d : ℝ} {j : ℕ}

private theorem scaled_le {i k : ℕ} (hn : 2 ≤ n) (hik : i + k ≤ 22 * n) (ha : 0 < a)
    (h : ((n : ℝ) ^ k)⁻¹ * c ≤ a) : (n : ℝ) ^ i * c ≤ (n : ℝ) ^ (22 * n) * a := by
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  rw [inv_mul_le_iff₀ (pow_pos hn₀ _)] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hn₀.le i)).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn₁ hik) ha.le

theorem pivot_ratio (hn : 2 ≤ n) (hj : j < n) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : d = c * x)
    (ha₁ : ((n : ℝ) ^ (16 * j))⁻¹ * c ≤ a) (ha₂ : a ≤ (n : ℝ) ^ (6 * j) * c)
    (hb₁ : ((n : ℝ) ^ (16 * (j + 1)))⁻¹ * d ≤ b) (hb₂ : b ≤ (n : ℝ) ^ (6 * (j + 1)) * d) :
    ((n : ℝ) ^ (22 * n))⁻¹ * x ≤ b / a ∧ b / a ≤ (n : ℝ) ^ (22 * n) * x := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  subst d
  constructor
  · rw [le_div_iff₀ ha, mul_assoc, inv_mul_le_iff₀ (pow_pos hn₀ _), mul_comm x]
    refine (mul_le_mul ha₂ le_rfl hx (mul_nonneg (pow_nonneg hn₀.le _) hc)).trans ?_
    rw [mul_assoc]
    exact scaled_le hn (by omega) hb hb₁
  · rw [div_le_iff₀ ha, mul_right_comm]
    refine hb₂.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scaled_le hn (by omega) ha ha₁) hx

theorem column_ratio (hn : 2 ≤ n) (hj : j ≤ n) (ha : 0 < a)
    (ha₁ : ((n : ℝ) ^ (16 * j))⁻¹ * c ≤ a) (hb₂ : |b| ≤ (n : ℝ) ^ (6 * j) * c) :
    |b / a| ≤ (n : ℝ) ^ (22 * n) := by
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact hb₂.trans (scaled_le hn (by omega) ha ha₁)

end Optimlib.SharedMeasurements
