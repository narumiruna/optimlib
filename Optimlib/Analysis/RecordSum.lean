module

public import Optimlib.Analysis.RecordBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RecordPrecision

open Real

private theorem horizon_le_cube {m : ℕ} {B C ξ : ℝ} (hp : Parameters m B C ξ)
    (hB : B ≤ m) : horizon m B ξ ≤ m ^ 3 := by
  have hB₁ : 1 ≤ B := by linarith only [hp.budget]
  have hm := zero_lt_one.trans_le (hB₁.trans hB)
  have h := bounds hm hp.loglog hp.cost hp.small hp.base hB₁ le_rfl
  have hK := mul_le_mul_of_nonneg_right hp.small hm.le
  have hK₁ : 1 ≤ 2 * (ξ * m) := by linarith only [hp.cost]
  rw [horizon, Nat.ceil_le, Nat.cast_pow]
  calc
    _ ≤ 2 * B * (2 * (ξ * m)) ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hK₁ h.exponent_le_two)
        (by positivity)
    _ = B * (2 * (ξ * m)) * (4 * (ξ * m)) := by rw [rpow_two]; ring
    _ ≤ (m : ℝ) * m * m := by gcongr <;> linarith only [hK, hp.cost]
    _ = _ := by ring

theorem sum_le {m n : ℕ} {B C ξ W : ℝ} (hp : Parameters m B C ξ) (hn : 2 ≤ n)
    (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hB : B ≤ m) (hK : 4 ≤ ξ * m) :
    W ^ (-(ξ * m) / 2) + ((horizon m B ξ : ℝ) * m * W ^ (4 * (ξ * m))) *
      (2 * W ^ (-(0.01 * (m : ℝ)))) ≤ W ^ (-(ξ / 4) * m) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn'
  have hW₂ := hn'.trans ((le_self_pow₀ hn₁ (by decide)).trans hw)
  have hW₁ := one_le_two.trans hW₂
  have hW₀ := zero_lt_two.trans_le hW₂
  have hc : (horizon m B ξ : ℝ) * m * 2 ≤ W := by
    have hm : m ≤ n ^ 2 := hd.le.trans (Nat.div_le_of_le_mul (by nlinarith only [hn]))
    refine le_trans ?_ ((pow_le_pow_right₀ hn₁ (by decide : 9 ≤ 100000)).trans hw)
    norm_cast
    calc
      _ ≤ m ^ 3 * m * 2 := by gcongr; exact horizon_le_cube hp hB
      _ ≤ (n ^ 2) ^ 3 * n ^ 2 * n := by gcongr
      _ = _ := by ring
  calc
    _ ≤ W ^ (-(ξ * m) / 2) + W ^ (-(ξ * m) / 2) := by
      refine add_le_add le_rfl ?_
      rw [mul_mul_mul_comm, ← rpow_add hW₀]
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      rw [mul_comm W, ← rpow_add_one hW₀.ne']
      exact rpow_le_rpow_of_exponent_le hW₁ (by
        linarith only [hK, mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m)])
    _ ≤ W ^ (-(ξ * m) / 2) * W := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left hW₂ (by positivity)
    _ ≤ _ := by
      rw [← rpow_add_one hW₀.ne']
      exact rpow_le_rpow_of_exponent_le hW₁ (by linarith only [hK])

end Optimlib.RecordPrecision
