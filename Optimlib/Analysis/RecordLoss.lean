module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RecordPrecision

open Finset Real

noncomputable def term (n m e J W a ξ B C : ℝ) : ℝ :=
  n ^ (a * (e * m + J)) * W ^ (-0.026 * e * m - 0.026 * max (J - m) 0 +
    a * (e * ξ * m) + a / (C * B) * (e * m) + 0.004 * e * m)

theorem loss_le {n m e J W a ξ B C : ℝ} (hn : 2 ≤ n) (hm : 0 ≤ m) (he : 1 ≤ e)
    (hJ : 0 ≤ J) (hW : 1 ≤ W) (ha : 0 ≤ a) (hw : n ^ (1000 * a) ≤ W)
    (hξ : a * ξ ≤ 0.004) (hb : a / (C * B) ≤ 0.004) :
    term n m e J W a ξ B C ≤ W ^ (-(0.01 * m)) := by
  unfold term
  have hem := le_mul_of_one_le_left hm he
  have hem₀ := hm.trans hem
  have hp : n ^ (a * (e * m + J)) ≤ W ^ (0.001 * (e * m + J)) := by
    have hn₁ := one_le_two.trans hn
    have hn' : 1 ≤ n ^ (1000 * a) := Real.one_le_rpow hn₁ (by positivity)
    rw [show a * (e * m + J) = 1000 * a * (0.001 * (e * m + J)) by ring,
      Real.rpow_mul (zero_le_one.trans hn₁)]
    exact Real.rpow_le_rpow (zero_le_one.trans hn') hw (by positivity)
  have hW₀ := zero_lt_one.trans_le hW
  refine (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hW₀.le _)).trans ?_
  rw [← Real.rpow_add hW₀]
  apply Real.rpow_le_rpow_of_exponent_le hW
  linarith only [hm, hem, le_max_left (J - m) 0, le_max_right (J - m) 0,
    mul_le_mul_of_nonneg_right hξ hem₀, mul_le_mul_of_nonneg_right hb hem₀]

theorem sum_term_le {n : ℕ} {m e W a ξ B C : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hW : 1 ≤ W) (ha : 0 ≤ a) (hw : (n : ℝ) ^ (1000 * (a + 3)) ≤ W)
    (hξ : 0 ≤ ξ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : (a + 3) * ξ ≤ 0.004)
    (hb : (a + 3) / (C * B) ≤ 0.004) :
    ∑ J ∈ range (n ^ 2 + 1), term n m e J W a ξ B C ≤ W ^ (-(0.01 * m)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn'
  have hn₀ := zero_lt_one.trans_le hn₁
  have hm₀ := zero_le_one.trans hm
  have he₀ := zero_le_one.trans he
  have hW₀ := zero_lt_one.trans_le hW
  have hs : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
    rw [rpow_ofNat]
    push_cast
    have h2 : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn₁
    nlinarith only [h2, mul_le_mul_of_nonneg_left hn' (sq_nonneg (n : ℝ))]
  have hcard : 0 < ((n ^ 2 + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ∑ _J ∈ range (n ^ 2 + 1), W ^ (-(0.01 * m)) / ((n ^ 2 + 1 : ℕ) : ℝ) := by
      refine sum_le_sum fun J _ => (le_div_iff₀' hcard).mpr ?_
      refine le_trans ?_ (loss_le hn' hm₀ he (Nat.cast_nonneg J) hW (by positivity) hw hx hb)
      rw [term, term, ← mul_assoc]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
        rw [← rpow_add hn₀]
        apply rpow_le_rpow_of_exponent_le hn₁
        linarith only [one_le_mul_of_one_le_of_one_le he hm, Nat.cast_nonneg (α := ℝ) J]
      · apply rpow_le_rpow_of_exponent_le hW
        gcongr <;> linarith
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']

theorem exists_loss_parameters (a : ℝ) (ha : 0 ≤ a) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 0.001 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → a * ξ ≤ 0.004 ∧
      ∃ B₀ : ℝ, 1000000000000000 ≤ B₀ ∧ ∀ B C : ℝ, B₀ ≤ B → 1 ≤ C → a / (C * B) ≤ 0.004 := by
  refine ⟨min 0.001 (0.004 / (a + 1)), by positivity, min_le_left _ _, ?_⟩
  intro ξ hξ hξ₀
  refine ⟨?_, max 1000000000000000 (a / 0.004), le_max_left _ _, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hξ.le).trans ?_
    exact (le_div_iff₀' (by positivity)).mp (hξ₀.trans (min_le_right _ _))
  · intro B C hB hC
    obtain ⟨hB₀, hBa⟩ := max_le_iff.mp hB
    have hB' : 0 < B := lt_of_lt_of_le (by norm_num) hB₀
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by norm_num)]
    exact hBa.trans (le_mul_of_one_le_left hB'.le hC)

end Optimlib.RecordPrecision
