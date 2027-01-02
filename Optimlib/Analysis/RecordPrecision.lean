module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real

namespace Optimlib.RecordPrecision

def sigma (m : ℝ) : ℝ := log (log m / log (log m)) / log m

def exponent (m : ℝ) : ℝ := 1 + sigma m

def bits (m N C : ℝ) : ℕ := 3 * ⌈C * N / (m / log (log m))⌉₊

def horizon (m B ξ : ℝ) : ℕ := ⌈2 * B * (2 * (ξ * m)) ^ exponent m⌉₊

structure Bounds (m N B C ξ : ℝ) : Prop where
  log_pos : 0 < log m
  exponent_gt_one : 1 < exponent m
  exponent_le_two : exponent m ≤ 2
  sigma_lower : log (log m) / (2 * log m) ≤ sigma m
  rpow_sigma : m ^ sigma m = log m / log (log m)
  bits_scale : 3 * C * N * log (log m) / m ≤ (bits m N C : ℝ)
  bits_lower : 3 * C * N / m ≤ (bits m N C : ℝ)
  precision_lower : 24 * B * C * ξ ^ 2 * (N * log m) ≤ (horizon m B ξ : ℝ) * (bits m N C : ℝ)
  precision_upper : (horizon m B ξ : ℝ) * (bits m N C : ℝ) ≤ 48 * B * C * ξ * (N * log m)

variable {m N B C ξ : ℝ}

theorem exists_threshold (hξ : 0 < ξ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → 2 ≤ log (log m) ∧ 2 ≤ ξ * m := by
  refine ⟨max (exp (exp 2)) (2 / ξ), lt_max_of_lt_left (exp_pos _), ?_⟩
  intro m hm
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  have hz := (le_log_iff_exp_le ((exp_pos _).trans_le hm₁)).mpr hm₁
  exact ⟨(le_log_iff_exp_le ((exp_pos _).trans_le hz)).mpr hz, (div_le_iff₀' hξ).mp hm₂⟩

private theorem sigma_bounds (hz : 0 < log m) (hH : 2 ≤ log (log m)) :
    log (log m) / (2 * log m) ≤ sigma m ∧ sigma m ≤ 1 := by
  have hH₀ := zero_lt_two.trans_le hH
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hH₀ zero_lt_two)
    rw [log_div hH₀.ne' (by norm_num)] at h
    rw [sigma, ← div_div, log_div hz.ne' hH₀.ne']
    apply div_le_div_of_nonneg_right _ hz.le
    linarith only [h, log_le_sub_one_of_pos zero_lt_two]
  · rw [sigma, div_le_one hz]
    exact (log_le_self (by positivity)).trans (div_le_self hz.le (one_le_two.trans hH))

private theorem ceil_product {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * (3 * y) ≤ (⌈x⌉₊ : ℝ) * ((3 * ⌈y⌉₊ : ℕ) : ℝ) ∧
      (⌈x⌉₊ : ℝ) * ((3 * ⌈y⌉₊ : ℕ) : ℝ) ≤ 4 * (x * (3 * y)) := by
  push_cast
  constructor
  · gcongr <;> exact Nat.le_ceil _
  · calc
      _ ≤ (x + 1) * (3 * (y + 1)) := by gcongr <;> exact (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (x + x) * (3 * (y + y)) := by gcongr
      _ = _ := by ring

theorem bounds (hm : 0 < m) (hH : 2 ≤ log (log m)) (hK : 2 ≤ ξ * m) (hξ : ξ ≤ 0.001)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hN : m ≤ N) : Bounds m N B C ξ := by
  have hz : 0 < log m := Real.log_pos (by linarith only [hK, mul_le_mul_of_nonneg_right hξ hm.le])
  have hH₀ := zero_lt_two.trans_le hH
  obtain ⟨hs, hs'⟩ := sigma_bounds hz hH
  have hp : 1 < exponent m := lt_add_of_pos_right _ (lt_of_lt_of_le (by positivity) hs)
  have hp' : exponent m ≤ 2 := by unfold exponent; linarith only [hs']
  have hmσ : m ^ sigma m = log m / log (log m) := by
    rw [rpow_def_of_pos hm, sigma, mul_div_cancel₀ _ hz.ne', exp_log (by positivity)]
  have hN₀ := hm.trans_le hN
  have hbits : 3 * C * N * log (log m) / m ≤ (bits m N C : ℝ) := by
    rw [bits, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 3 * (C * N / (m / log (log m))) := by rw [div_div_eq_mul_div]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hx : 1 ≤ 2 * B * (2 * (ξ * m)) ^ exponent m :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two hB)
      (one_le_rpow (by linarith only [hK]) (zero_le_one.trans hp.le))
  have hy : 1 ≤ C * N / (m / log (log m)) :=
    (one_le_div (by positivity)).mpr ((div_le_self hm.le (one_le_two.trans hH)).trans
      (hN.trans (le_mul_of_one_le_left hN₀.le hC)))
  obtain ⟨hl, hu⟩ := ceil_product hx hy
  have hξ₀ : 0 < ξ := pos_of_mul_pos_left (zero_lt_two.trans_le hK) hm.le
  have hξ₁ : 2 * ξ ≤ 1 := by linarith only [hξ]
  have hscale : 2 * B * (2 * (ξ * m)) ^ exponent m * (3 * (C * N / (m / log (log m)))) =
      6 * B * C * (2 * ξ) ^ exponent m * (N * log m) := by
    have hmp : m ^ exponent m = m * (log m / log (log m)) := by
      rw [exponent, rpow_add hm, rpow_one, hmσ]
    rw [← mul_assoc 2 ξ m, mul_rpow (by positivity) hm.le, hmp]
    field_simp
    ring
  rw [hscale] at hl hu
  refine ⟨hz, hp, hp', hs, hmσ, hbits, ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_two.trans hH)) hm.le).trans hbits
  · refine le_trans ?_ hl
    calc
      _ = 6 * B * C * (2 * ξ) ^ (2 : ℝ) * (N * log m) := by rw [Real.rpow_two]; ring
      _ ≤ _ := by
        gcongr 6 * B * C * ?_ * (N * log m)
        exact rpow_le_rpow_of_exponent_ge (by positivity) hξ₁ hp'
  · refine hu.trans ?_
    calc
      _ ≤ 4 * (6 * B * C * (2 * ξ) * (N * log m)) := by
        gcongr
        exact rpow_le_self_of_le_one (by positivity) hξ₁ hp.le
      _ = _ := by ring

end Optimlib.RecordPrecision
