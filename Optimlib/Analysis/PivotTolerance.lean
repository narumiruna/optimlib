module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

theorem pivot_lower {R F z δ p a b : ℝ} (hR : 4 ≤ R) (hF : 1 ≤ F) (hz : 0 < z)
    (hd : z ≤ δ) (ha : δ * F * R ^ 20 < a * z) (hb : a ≤ b + F * R ^ 7)
    (hp : R⁻¹ * b ≤ p) : δ * F * R ^ 18 ≤ p * z := by
  have hR₂ : 2 ≤ R := by linarith only [hR]
  have hR₁ := one_le_two.trans hR₂
  have hR₀ := zero_lt_one.trans_le hR₁
  have hδ := hz.trans_le hd
  rw [inv_mul_le_iff₀ hR₀] at hp
  have hgap : z * F * R ^ 7 ≤ δ * F * R ^ 19 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hF))
      (pow_le_pow_right₀ hR₁ (by decide)) (by positivity) (by positivity)
  apply (mul_le_mul_iff_right₀ hR₀).mp
  linarith only [ha, hgap, mul_le_mul_of_nonneg_right (hb.trans (add_le_add_left hp _)) hz.le,
    mul_le_mul_of_nonneg_right hR₂ (show 0 ≤ δ * F * R ^ 19 by positivity)]

theorem tolerance {R F z q δ d p : ℝ} (hR : 4 ≤ R) (hF : 1 ≤ F) (hz : 0 < z)
    (hq : 0 ≤ q) (hsmall : q * R ^ 100 ≤ z) (hd : z ≤ δ) (hdk : δ ≤ d)
    (hp : δ * F * R ^ 18 ≤ p * z) :
    R ^ 9 * F * d + 2 * q * R ^ 2 + p * R ^ 3 * q ≤ (z / (δ * R ^ 8)) * (p * d) := by
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ := zero_lt_one.trans_le hR₁
  have hδ := hz.trans_le hd
  have hd₀ := hδ.trans_le hdk
  have hp₀ : 0 ≤ p := nonneg_of_mul_nonneg_left (le_trans (by positivity) hp) hz
  have hqR (n : ℕ) (hn : n ≤ 100) : q * R ^ n ≤ z :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ hn) hq).trans hsmall
  have hq₂ : q * R ^ 2 ≤ R ^ 9 * F * d :=
    (hqR 2 (by decide)).trans ((hd.trans hdk).trans <|
      le_mul_of_one_le_left hd₀.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR₁) hF))
  have hq₁₂ := mul_le_mul (hqR 12 (by decide)) hdk hδ.le hz.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hR₀).mp
  linarith only [mul_le_mul_of_nonneg_right hp hd₀.le,
    mul_le_mul_of_nonneg_right hq₂ (show 0 ≤ δ * R ^ 9 by positivity),
    mul_le_mul_of_nonneg_left hq₁₂ hp₀,
    mul_le_mul_of_nonneg_right hR (show 0 ≤ p * z * d by positivity)]

end Optimlib.PairedPivot
