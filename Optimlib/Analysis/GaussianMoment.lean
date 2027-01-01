module

public import Optimlib.Analysis.GammaMixture
import Optimlib.Analysis.GaussianDecay

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ShiftedGaussian

open Real

variable {ι : Type*} {Z : Finset ι} {q : ι → ℝ} {l : ℕ} {d : ℝ}

private theorem sum_envelope (hd : 0 ≤ d)
    (h₁ : ∀ t : ℝ, 0 < t → (∑ z ∈ Z, exp (-t * q z)) ≤ d * (1 + 8 / √t) ^ l)
    (h₂ : ∀ t : ℝ, 64 ≤ t → (∑ z ∈ Z, exp (-t * q z)) ≤ d * (1 + 8 * exp (-t / 16)) ^ l)
    (t : ℝ) (ht : 0 < t) :
    (∑ z ∈ Z, exp (-t * q z)) ≤ d * (1 + 8 * exp (-(l : ℝ) / 65536)) ^ l +
      d * (16 + √((l : ℝ) / 4096)) ^ l * t ^ ((1 : ℝ) / 4 - ((l : ℝ) / 2 + 1 / 4)) := by
  by_cases h : 64 ≤ t ∧ (l : ℝ) / 4096 ≤ t
  · refine (h₂ t h.1).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    gcongr d * (1 + 8 * exp ?_) ^ l
    linarith [h.2]
  have hle : √t + 8 ≤ 16 + √((l : ℝ) / 4096) := by
    rcases not_and_or.mp h with h | h
    · have hs : √t ≤ 8 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      linarith [sqrt_nonneg ((l : ℝ) / 4096)]
    · linarith [sqrt_le_sqrt (le_of_not_ge h)]
  refine (h₁ t ht).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [show (1 : ℝ) / 4 - ((l : ℝ) / 2 + 1 / 4) = -(1 / 2 * l) by ring,
    rpow_neg ht.le, rpow_mul_natCast ht.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, mul_div_assoc,
    ← div_pow, show 1 + 8 / √t = (√t + 8) / √t by
      rw [add_div, div_self (sqrt_pos_of_pos ht).ne']]
  gcongr

theorem exists_inverse_power_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (l : ℕ) (d : ℝ), 0 ≤ d →
      ∀ {ι : Type*} (Z : Finset ι) (q : ι → ℝ), (∀ z ∈ Z, 0 ≤ q z) →
      (∀ t : ℝ, 0 < t → (∑ z ∈ Z, exp (-t * q z)) ≤ d * (1 + 8 / √t) ^ l) →
      (∀ t : ℝ, 64 ≤ t → (∑ z ∈ Z, exp (-t * q z)) ≤ d * (1 + 8 * exp (-t / 16)) ^ l) →
      (∑ z ∈ Z, (1 + q z) ^ (-((l : ℝ) / 2 + 1 / 4))) ≤ d * (1 + C * exp (-c * (l : ℝ))) := by
  obtain ⟨A, a, hA, ha, hsmall⟩ := exists_small_time_bound
  obtain ⟨B, b, hB, hb, hlarge⟩ := exists_large_time_bound
  refine ⟨A + B, min a b, by positivity, lt_min ha hb, ?_⟩
  intro l d hd ι Z q hq h₁ h₂
  let α := (l : ℝ) / 2 + 1 / 4
  have hα : 0 < α := by unfold α; positivity
  have hΓ := Gamma_pos_of_pos hα
  refine le_of_mul_le_mul_right ((inverse_power_sum_le Z q hq hα
    (show 0 < (1 : ℝ) / 4 by norm_num) (sum_envelope hd h₁ h₂)).trans ?_) hΓ
  have h₃ : exp (-a * (l : ℝ)) ≤ exp (-min a b * (l : ℝ)) := by
    gcongr
    exact min_le_left _ _
  have h₄ : exp (-b * (l : ℝ)) ≤ exp (-min a b * (l : ℝ)) := by
    gcongr
    exact min_le_right _ _
  calc
    _ ≤ d * (1 + B * exp (-b * (l : ℝ))) * Gamma α +
        d * (A * exp (-a * (l : ℝ)) * Gamma α) := by
      rw [mul_assoc d _ (Gamma (1 / 4))]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlarge l) hd) hΓ.le)
        (mul_le_mul_of_nonneg_left (hsmall l) hd)
    _ ≤ d * (1 + B * exp (-min a b * (l : ℝ))) * Gamma α +
        d * (A * exp (-min a b * (l : ℝ)) * Gamma α) := by
      gcongr d * (1 + B * ?_) * Gamma α + d * (A * ?_ * Gamma α)
    _ = _ := by ring

end Optimlib.ShiftedGaussian
