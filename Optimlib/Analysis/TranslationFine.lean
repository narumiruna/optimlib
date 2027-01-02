module

public import Optimlib.Analysis.TranslationProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

/-- Tang and Lim, arXiv:2612.27844, Appendix C.3, fine center estimates for (110). -/
theorem fine_gap {H q : ℝ} {x y c d : X} (hH : 8 ≤ H) (hq : 0 < q)
    (hx : ‖x - c‖ ≤ (H ^ 25)⁻¹ / q) (hy : ‖y - d‖ ≤ (H ^ 25)⁻¹ / q)
    (hsep : c ≠ d → (H ^ 3)⁻¹ / q ≤ ‖c - d‖) :
    let t := ⟪x - y, c - d⟫
    0 ≤ t ∧ (c ≠ d → (H ^ 29)⁻¹ / q ^ 2 ≤ t) ∧
      ‖x - y‖ ≤ 2 * ((H ^ 25)⁻¹ / q) + 2 * (H ^ 3 * q) * t := by
  have he : ‖x - y - (c - d)‖ ≤ 2 * ((H ^ 25)⁻¹ / q) := by
    rw [sub_sub_sub_comm, two_mul]
    exact norm_sub_le_of_le hx hy
  by_cases h : c = d
  · simpa [h] using he
  have hs := hsep h
  have hH₁ : 1 ≤ H := by linarith only [hH]
  have hH₀ := zero_lt_one.trans_le hH₁
  have hh : ‖c - d - (x - y)‖ ≤ ‖c - d‖ / 2 := by
    rw [norm_sub_rev]
    refine he.trans (le_trans ?_ (div_le_div_of_nonneg_right hs zero_le_two))
    field_simp
    exact (show 2 ^ 2 ≤ H by linarith only [hH]).trans (le_self_pow₀ hH₁ (by decide))
  have ht : ‖c - d‖ ^ 2 / 2 ≤ ⟪x - y, c - d⟫ := by
    have hle := (real_inner_le_norm _ (c - d)).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hle
    linarith only [hle]
  refine ⟨(div_nonneg (sq_nonneg _) zero_le_two).trans ht, fun _ => ?_, ?_⟩
  · refine le_trans ?_ ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hs 2) zero_le_two).trans ht)
    field_simp
    exact (show 2 ≤ H by linarith only [hH]).trans (le_self_pow₀ hH₁ (by decide))
  · refine (norm_le_norm_sub_add (x - y) (c - d)).trans (add_le_add he ?_)
    calc
      _ = 2 * (H ^ 3 * q) * (((H ^ 3)⁻¹ / q) * ‖c - d‖ / 2) := by field_simp
      _ ≤ 2 * (H ^ 3 * q) * (‖c - d‖ ^ 2 / 2) := by rw [sq]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

end Optimlib.TranslationCount
