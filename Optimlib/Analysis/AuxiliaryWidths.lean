module

public import Optimlib.Analysis.TranslationWidth
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryGrid

open Real

noncomputable def radius (W : ℕ) : ℕ := ⌈Real.sqrt (W : ℝ)⌉₊

noncomputable def second (W : ℕ) : ℕ := ⌊(W : ℝ) ^ (0.30 : ℝ)⌋₊

/-- Tang and Lim (2026), arXiv:2612.27844, Lemma 11, equations (92) and (94). -/
theorem widths {n W : ℕ} (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W) :
    0 < W ∧ 0 < second W ∧
    (W : ℝ) ^ (0.25 : ℝ) ≤ ((W + 2 * radius W : ℕ) : ℝ) ∧
    ((W + 2 * radius W : ℕ) : ℝ) ≤ 2 * W ∧
    (W : ℝ) ^ (0.25 : ℝ) ≤ (second W : ℝ) ∧ (second W : ℝ) ≤ 2 * W ∧
    (n : ℝ) ^ 2 * ((W : ℝ) ^ (0.08 : ℝ) * second W) ≤ (radius W : ℝ) ∧
    ∀ d : ℕ, d ≤ n ^ 4 → (W + 2 * radius W) ^ d ≤ 2 * W ^ d := by
  have hwidth (d : ℕ) (hd : d ≤ n ^ 4) :=
    TranslationCount.width_bounds hn (le_refl (n ^ 2)) hd hw
  have h₁ : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hW, hscale, _⟩ := hwidth 1 h₁
  have hW₀ := zero_lt_one.trans hW
  have hnW : (n : ℝ) ^ 2 ≤ (W : ℝ) ^ (0.01 : ℝ) := by
    rw [Nat.cast_pow, show (0.98 : ℝ) = 0.01 + 0.97 by norm_num, rpow_add hW₀] at hscale
    exact le_of_mul_le_mul_right hscale (by positivity)
  have htwo {a b : ℝ} (hab : 0.01 + a ≤ b) : 2 * (W : ℝ) ^ a ≤ (W : ℝ) ^ b := by
    have h₂ : 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn.trans (Nat.le_self_pow (by decide) n)
    refine (mul_le_mul_of_nonneg_right (h₂.trans hnW) (by positivity)).trans ?_
    rw [← rpow_add hW₀]
    exact rpow_le_rpow_of_exponent_le hW.le hab
  have hr : (radius W : ℝ) ≤ (W : ℝ) ^ (0.98 : ℝ) := by
    have hs := one_le_sqrt.mpr hW.le
    refine (Nat.ceil_le_two_mul (le_trans (by norm_num) hs)).trans ?_
    rw [sqrt_eq_rpow]
    exact htwo (by norm_num)
  have hpow (d : ℕ) (hd : d ≤ n ^ 4) :
      ((W + 2 * radius W : ℕ) : ℝ) ^ d ≤ 2 * (W : ℝ) ^ d := by
    refine le_trans ?_ (hwidth d hd).2.2
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hr zero_le_two) _) d
  have hs : 1 ≤ (W : ℝ) ^ (0.30 : ℝ) := one_le_rpow hW.le (by norm_num)
  have hs' : (second W : ℝ) ≤ (W : ℝ) ^ (0.30 : ℝ) := Nat.floor_le (zero_le_one.trans hs)
  refine ⟨Nat.cast_pos.mp hW₀, Nat.floor_pos.mpr hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rpow_le_self_of_one_le hW.le (by norm_num)).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  · simpa only [pow_one] using hpow 1 h₁
  · exact ((le_div_iff₀' zero_lt_two).mpr (htwo (by norm_num))).trans (Nat.div_two_lt_floor hs).le
  · exact hs'.trans ((rpow_le_self_of_one_le hW.le (by norm_num)).trans
      (le_mul_of_one_le_left hW₀.le one_le_two))
  · refine le_trans ?_ (Nat.le_ceil (Real.sqrt (W : ℝ)))
    refine (mul_le_mul hnW (mul_le_mul_of_nonneg_left hs' (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← rpow_add hW₀, ← rpow_add hW₀, sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hW.le (by norm_num)
  · intro d hd
    exact_mod_cast hpow d hd

end Optimlib.AuxiliaryGrid
