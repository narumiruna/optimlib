module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RecordPrecision

theorem scale_bits_le {m d N ℓ r : ℕ} (hm : 1 ≤ m) (hr : 3 * (N : ℝ) / m ≤ r)
    (hN : m * d * ℓ ≤ N) : 3 * d * ℓ ≤ r := by
  have hr' : 3 * N ≤ r * m := by
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))).mp hr
  refine Nat.le_of_mul_le_mul_left ?_ hm
  calc
    m * (3 * d * ℓ) = 3 * (m * d * ℓ) := by ac_rfl
    _ ≤ 3 * N := Nat.mul_le_mul_left _ hN
    _ ≤ r * m := hr'
    _ = m * r := Nat.mul_comm _ _

theorem scale_bounds {n m N ℓ r : ℕ} {K : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ)
    (hk : K ≤ 0.001 * (m : ℝ)) (hr : 3 * (N : ℝ) / m ≤ r)
    (hN : m * (n * (n + 1) / 2) * ℓ ≤ N) :
    let W := (2 : ℝ) ^ ℓ
    let R := (2 : ℝ) ^ r
    1 < W ∧ 1 ≤ R ∧ W ^ (2 * K) ≤ R ∧ Real.logb W (Real.sqrt 2) ≤ 0.00001 ∧
      ∀ a : ℝ, 1 / Real.sqrt n ≤ a → 2 * K < Real.logb W (1 + R ^ 2 * a ^ 2) / 2 := by
  intro W R
  let d := n * (n + 1) / 2
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_lt_two.trans_le hn'
  have hnW : (n : ℝ) ≤ W := (le_self_pow₀ hn₁.le (by decide)).trans hw
  have hW := hn₁.trans_le hnW
  have hW₀ := zero_lt_one.trans hW
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  have hK : 2 * K + 1 ≤ ((3 * d : ℕ) : ℝ) := by
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hd' : (m : ℝ) < d := Nat.cast_lt.mpr hd
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hk, hm', hd']
  have hscale : W ^ (2 * K) * W ≤ R := by
    rw [← Real.rpow_add_one hW₀.ne']
    refine (Real.rpow_le_rpow_of_exponent_le hW.le hK).trans ?_
    rw [Real.rpow_natCast, show W = (2 : ℝ) ^ ℓ from rfl, ← pow_mul, Nat.mul_comm ℓ]
    exact pow_le_pow_right₀ one_le_two (scale_bits_le hm hr hN)
  have hpow := (Real.rpow_pos_of_pos hW₀ (2 * K)).le
  refine ⟨hW, hR, (le_mul_of_one_le_right hpow hW.le).trans hscale, ?_, ?_⟩
  · have hlog := Real.logb_le_logb_of_le hW (by positivity) hw
    rw [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one hW] at hlog
    have hs : Real.sqrt 2 ≤ n :=
      (Real.sqrt_le_self_iff.mpr (Or.inr one_le_two)).trans hn'
    linarith only [hlog, Real.logb_le_logb_of_le hW (by positivity) hs]
  · intro a ha
    have hs := (Real.sqrt_le_self_iff.mpr (Or.inr hn₁.le)).trans hnW
    have hRa : W ^ (2 * K) ≤ R * a := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hR))
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hs hpow).trans hscale
    rw [lt_div_iff₀ zero_lt_two, Real.lt_logb_iff_rpow_lt hW (by positivity),
      Real.rpow_mul hW₀.le, Real.rpow_two, ← mul_pow]
    exact (pow_le_pow_left₀ hpow hRa 2).trans_lt (lt_add_of_pos_left _ zero_lt_one)

end Optimlib.RecordPrecision
