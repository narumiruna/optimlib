/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples

/-- At the included endpoint `δ`, one constant works for every positive `α`. -/
theorem penaltyScale_sqrt_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → ∃ δ : ℝ, 0 < δ ∧
      α * δ ≤ 1 ∧ α * δ ≤ 1 / α ∧ 2 < α * sqrtNegSmoothing δ (-(C / α)) := by
  obtain ⟨C, hC, h⟩ := exists_penalty_scale isNegSmoothing_sqrtNegSmoothing zero_lt_one zero_lt_one
  refine ⟨C, hC, fun α hα => ?_⟩
  obtain ⟨δ, hδ, hμ⟩ := h α hα
  exact ⟨δ, hδ, by simpa [sqrtNegSmoothing_zero δ hδ] using hμ δ hδ le_rfl⟩

/-- The smoothing threshold cannot also be uniform in `α`, even for `σ = 1`. -/
theorem penaltyScale_sqrt_no_uniform_threshold :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → ∀ μ : ℝ, 0 < μ → μ ≤ δ →
      α * sqrtNegSmoothing μ 0 ≤ 1 := by
  rintro ⟨δ, hδ, h⟩
  specialize h (2 / δ) (by positivity) δ hδ le_rfl
  rw [sqrtNegSmoothing_zero δ hδ, div_mul_cancel₀ _ hδ.ne'] at h
  norm_num at h

/-- With `M = α = σ = 1`, the choice `C = 1` fails the strict lower bound. -/
theorem penaltyScale_sqrt_small_constant :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ δ → 2 < sqrtNegSmoothing μ (-1) := by
  rintro ⟨δ, hδ, h⟩
  have hμ := lt_min hδ zero_lt_one
  have hle := (sqrtNegSmoothing_bounds _ hμ (-1)).2
  norm_num at hle
  exact (h _ hμ (min_le_left _ _)).not_ge (hle.trans (by linarith [min_le_right δ (1 : ℝ)]))

/-- For `ξ = 2` and `σ = 1 / 2` the rate is reciprocal, not inverse square root. -/
theorem powerPenalty_reciprocal_rate {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α)
    (h : a ^ 2 ≤ 1 / α ^ 2) : a ≤ 1 / α ∧ Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
  have hξ : (1 : ℝ) < 2 := by norm_num
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  constructor
  · have hr := le_powerPenalty_rate (B := 1) (ρ := 1) ha zero_lt_one zero_lt_one hξ hσ hα
    norm_num [Real.rpow_two] at hr h ⊢
    exact hr h
  · simpa using tendsto_powerPenalty_rate (C := 1) hξ hσ

/-- At `σ = 0` the same expression is constant, not a decay bound. -/
theorem powerPenalty_zero_exponent_no_decay :
    ¬ Tendsto (fun a : ℝ => 1 / a ^ (1 / (2 * (0 : ℝ)))) atTop (𝓝 0) := by
  simp only [mul_zero, div_zero, Real.rpow_zero, div_one]
  exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end Optimlib.Examples

#print axioms Optimlib.exists_penalty_scale
#print axioms Optimlib.le_powerPenalty_rate
#print axioms Optimlib.tendsto_powerPenalty_rate
#print axioms Optimlib.Examples.penaltyScale_sqrt_endpoint
#print axioms Optimlib.Examples.penaltyScale_sqrt_no_uniform_threshold
#print axioms Optimlib.Examples.penaltyScale_sqrt_small_constant
#print axioms Optimlib.Examples.powerPenalty_reciprocal_rate
#print axioms Optimlib.Examples.powerPenalty_zero_exponent_no_decay
