module

public import Optimlib.Analysis.PowerReserve
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Real

namespace Optimlib.PowerGrid

theorem tail_power {p β P w t : ℝ} (hp : 1 < p) (hb : 0 ≤ β) (hP : β ^ p ≤ P)
    (hw : 1 ≤ w) (ht : 0 ≤ t) (h : reserve p / 2 * P * t < w) :
    β * t ^ p⁻¹ ≤ 2 * w / reserve p := by
  have hp₀ := zero_lt_one.trans hp
  have hk := reserve_pos hp
  have hw' : 1 ≤ 2 * w / reserve p := by
    rw [le_div_iff₀ hk]
    linarith only [hw, reserve_le p]
  have htail : β ^ p * t ≤ 2 * w / reserve p := by
    refine (mul_le_mul_of_nonneg_right hP ht).trans ?_
    rw [le_div_iff₀ hk]
    linarith only [h]
  calc
    β * t ^ p⁻¹ = (β ^ p * t) ^ p⁻¹ := by
      rw [mul_rpow (rpow_nonneg hb _) ht, rpow_rpow_inv hb hp₀.ne']
    _ ≤ (2 * w / reserve p) ^ p⁻¹ :=
      rpow_le_rpow (mul_nonneg (rpow_nonneg hb _) ht) htail (inv_pos.mpr hp₀).le
    _ ≤ _ := rpow_le_self_of_one_le hw' (inv_lt_one_of_one_lt₀ hp).le

theorem charge_scale {p β B : ℝ} {A : ℕ} (hp : 1 < p) (hb : 0.03 ≤ β)
    (hB : 1000000000000000 ≤ B) (hp' : p ≤ 2) (ht : B * β ^ p ≤ A) :
    β ^ p ≤ (A : ℝ) - 1 := by
  have hβ : (0.03 : ℝ) ^ (2 : ℝ) ≤ β ^ p :=
    (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp').trans
      (rpow_le_rpow (by norm_num) hb (zero_lt_one.trans hp).le)
  rw [rpow_two] at hβ
  linarith only [hβ, ht, mul_le_mul_of_nonneg_right hB ((sq_nonneg _).trans hβ)]

end Optimlib.PowerGrid
