module

public import Optimlib.Analysis.PowerGrid
public import Optimlib.Analysis.PowerReserve
public import Optimlib.Analysis.RecordBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Real

namespace Optimlib.RecordPrecision

variable {m B C ξ β : ℝ} {L : ℕ} {u : ℕ → ℝ}

private theorem depth_bound (hm : 0 < m) (hp : Parameters m B C ξ) (hz : 0 < log m)
    (hb : 0.03 ≤ β) (hb' : β ≤ 2 * (ξ * m)) :
    log (log ((1 + β) / 0.001) / log 2) ≤ 3 * log (log m) := by
  have ha : 1 < (1 + β) / 0.001 := (lt_div_iff₀ (by norm_num)).mpr (by linarith only [hb])
  have ha' : (1 + β) / 0.001 ≤ 3 * m := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hb', hp.cost, mul_le_mul_of_nonneg_right hp.small hm.le]
  have h := log_le_log (zero_lt_one.trans ha) ha'
  rw [log_mul (by norm_num) hm.ne'] at h
  have h₂ : 0 < log 2 := log_pos one_lt_two
  have hhalf : 1 / 2 ≤ log 2 :=
    (by norm_num : (1 : ℝ) / 2 = 1 - 2⁻¹).trans_le (one_sub_inv_le_log_of_pos zero_lt_two)
  have hr : log ((1 + β) / 0.001) / log 2 ≤ 4 * log m := by
    rw [div_le_iff₀ h₂]
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
      hp.loglog, log_le_self hz.le, mul_le_mul_of_nonneg_left hhalf hz.le]
  refine (log_le_log (div_pos (log_pos ha) h₂) hr).trans ?_
  rw [log_mul (by norm_num) hz.ne']
  linarith only [hp.loglog, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem length_bounds (hm : 0 < m) (hp : Parameters m B C ξ) (hb : 0.03 ≤ β)
    (hb' : β ≤ 2 * (ξ * m)) (hg : PowerGrid.IsGrid (exponent m) β L u) :
    (L : ℝ) ≤ 100 * log m ∧ log (log m) / (8 * log m) ≤ PowerGrid.reserve (exponent m) := by
  have h := bounds hm hp.loglog hp.cost hp.small hp.base (by linarith only [hp.budget]) le_rfl
  have hz := h.log_pos
  have hs : log (log m) ≤ (exponent m - 1) * (2 * log m) := by
    rw [exponent, add_sub_cancel_left]
    exact (div_le_iff₀ (by positivity)).mp h.sigma_lower
  constructor
  · have hp₀ := zero_lt_one.trans h.exponent_gt_one
    have hp₁ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h.exponent_gt_one).le
    have hlog : exponent m - 1 ≤ 2 * log (exponent m) := by
      linarith only [one_sub_inv_le_log_of_pos hp₀, mul_le_mul_of_nonneg_right h.exponent_le_two hp₁,
        mul_inv_cancel₀ hp₀.ne']
    have hd : 2 * log (log ((1 + β) / 0.001) / log 2) / log (exponent m) ≤ 24 * log m := by
      rw [div_le_iff₀ (log_pos h.exponent_gt_one)]
      linarith only [depth_bound hm hp hz hb hb', hs, mul_le_mul_of_nonneg_right hlog hz.le]
    linarith only [hg.stages, hd, hp.loglog, log_le_self hz.le]
  · have hκ := PowerGrid.reserve_lower h.exponent_gt_one h.exponent_le_two
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs, mul_le_mul_of_nonneg_right hκ hz.le]

theorem length_sq {D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hL : (L : ℝ) ≤ D * log m) :
    (L : ℝ) ^ 2 ≤ 4 * D ^ 2 * m := by
  have h := log_le_rpow_div hm.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← sqrt_eq_rpow] at h
  calc
    _ ≤ (D * (√m / (1 / 2))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hL.trans (mul_le_mul_of_nonneg_left h hD)) _
    _ = _ := by rw [mul_pow, div_pow, sq_sqrt hm.le]; ring

end Optimlib.RecordPrecision
