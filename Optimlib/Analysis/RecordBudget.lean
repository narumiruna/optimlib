module

public import Optimlib.Analysis.RecordPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.RecordPrecision

open Real

def precision (m N B C ξ : ℝ) : ℕ := ⌈128 * B * C * ξ * (N * log m)⌉₊

structure Parameters (m B C ξ : ℝ) : Prop where
  base : 1 ≤ C
  budget : 1000000000000000 ≤ B
  small : ξ ≤ 0.001
  loglog : 2 ≤ log (log m)
  cost : 2 ≤ ξ * m
  buffer : 25 ≤ B * C * ξ ^ 2 * log m

variable {m N B C ξ : ℝ}

theorem exists_parameters (hB : 1000000000000000 ≤ B) (hC : 1 ≤ C)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 0.001) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Parameters m B C ξ := by
  obtain ⟨M, hM, h⟩ := exists_threshold hξ
  have hB₀ : 0 < B := by linarith only [hB]
  refine ⟨⌈max M (exp (25 / (B * C * ξ ^ 2)))⌉₊, fun m hm => ?_⟩
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp (Nat.ceil_le.mp hm)
  obtain ⟨hH, hK⟩ := h m hm₁
  exact ⟨hC, hB, hξ', hH, hK,
    (div_le_iff₀' (by positivity)).mp ((le_log_iff_exp_le (hM.trans_le hm₁)).mpr hm₂)⟩

structure Budget (N r T q : ℕ) : Prop where
  lower : 600 * N ≤ r * T
  upper : 8 * (r * T) ≤ 3 * q

theorem Bounds.budget {n : ℕ} (h : Bounds m n B C ξ) (hp : Parameters m B C ξ) :
    Budget n (bits m n C) (horizon m B ξ) (precision m n B C ξ) := by
  constructor
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h.precision_lower, mul_le_mul_of_nonneg_right hp.buffer (Nat.cast_nonneg n)]
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat, precision]
    linarith only [h.precision_upper, Nat.le_ceil (128 * B * C * ξ * (n * log m))]

variable {n r T q : ℕ}

theorem Budget.tolerance (h : Budget n r T q) (hn : 1 ≤ n) :
    ((2 : ℝ) ^ q)⁻¹ ≤ 1 / (2 * 2 ^ (10 * n)) := by
  rw [one_div, ← pow_succ', inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_right₀ one_le_two (by have := h.lower; have := h.upper; omega)

theorem Budget.residual (h : Budget n r T q) (hn : 1 ≤ n) :
    4 * ((2 : ℝ) ^ (10 * n)) ^ 2 * (2 ^ q)⁻¹ ≤ ((2 ^ r) ^ T)⁻¹ := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_mul,
    mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by have := h.lower; have := h.upper; omega)

theorem Budget.cross (h : Budget n r T q) (hn : 1 ≤ n) {a b c d : ℝ}
    (ha : (((2 : ℝ) ^ r) ^ T)⁻¹ ≤ a) (hb : (((2 : ℝ) ^ r) ^ T)⁻¹ ≤ b)
    (hc : c ^ 2 ≤ (2 : ℝ) ^ (10 * n))
    (hd : d ≤ 16 * ((2 : ℝ) ^ (10 * n)) ^ 4 * (2 ^ q)⁻¹) :
    d / (a * b) * c ^ 2 ≤ (((2 : ℝ) ^ (10 * n)) ^ 34)⁻¹ := by
  have h₀ : 0 < (((2 : ℝ) ^ r) ^ T)⁻¹ := by positivity
  refine (mul_le_mul (div_le_div₀ (by positivity) hd (mul_pos h₀ h₀)
    (mul_le_mul ha hb h₀.le (h₀.trans_le ha).le)) hc (sq_nonneg _) (by positivity)).trans ?_
  rw [← mul_inv, div_inv_eq_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_right_comm _ (2 ^ q)⁻¹,
    mul_right_comm _ (2 ^ q)⁻¹, ← pow_add, ← pow_add, mul_inv_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by have := h.lower; have := h.upper; omega)

end Optimlib.RecordPrecision
