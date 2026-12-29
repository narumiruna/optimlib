/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Smoothing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scalar estimates for the smoothing power penalty

For the rate in Nguyen, Alcantara, Hao and Chen (2025), equation (16), the constant
must be independent of the penalty parameter `α`. The smoothing threshold `δ` may
depend on `α`. The estimates here use only pointwise limits of the smoothing values.
-/

public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

variable {φ : ℝ → ℝ → ℝ} {α σ ξ ρ : ℝ}

/-- For each `α`, sufficiently small positive smoothing parameters make the penalty
small at zero and larger than `2 * M` at `-(C / α ^ (1 / σ))`. The same `C` works
for all positive `α`. -/
theorem exists_penalty_scale (hφ : IsNegSmoothing φ) (hσ : 0 < σ) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ δ →
      α * φ μ 0 ^ σ ≤ 1 ∧ M * (α * φ μ 0 ^ σ) ≤ 1 / α ^ (1 / σ) ∧
      2 * M < α * φ μ (-(C / α ^ (1 / σ))) ^ σ := by
  let C := (2 * M + 1) ^ (1 / σ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun α hα => ?_⟩
  let r := C / α ^ (1 / σ)
  have hr : 0 < r := by unfold r; positivity
  have hpow : α * r ^ σ = 2 * M + 1 := by
    unfold r C
    rw [Real.div_rpow (by positivity) (by positivity), one_div,
      Real.rpow_inv_rpow (by positivity) hσ.ne', Real.rpow_inv_rpow hα.le hσ.ne',
      mul_div_cancel₀ _ hα.ne']
  have hlim (t : ℝ) := ((hφ.tendsto t).rpow_const (Or.inr hσ.le)).const_mul α
  have hzero := hlim 0
  rw [neg_zero, max_self, Real.zero_rpow hσ.ne', mul_zero] at hzero
  have hsmall := hzero.const_mul M
  rw [mul_zero] at hsmall
  have hlarge := hlim (-r)
  rw [neg_neg, max_eq_left hr.le, hpow] at hlarge
  have h := (hzero.eventually_le_const zero_lt_one).and
    ((hsmall.eventually_le_const (show 0 < 1 / α ^ (1 / σ) by positivity)).and
      (hlarge.eventually_const_lt (lt_add_of_pos_right _ zero_lt_one)))
  obtain ⟨δ, hδ, hμ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨δ, hδ, fun _ hpos hle => hμ ⟨hpos, hle⟩⟩

/-- Taking the `ξ`-th root gives the exponent `1 / (ξ * σ)` in equation (16). -/
theorem le_powerPenalty_rate {a B : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (hρ : 0 < ρ)
    (hξ : 1 < ξ) (hσ : 0 < σ) (hα : 0 < α) (h : ρ * a ^ ξ ≤ B / α ^ (1 / σ)) :
    a ≤ (B / ρ) ^ (1 / ξ) / α ^ (1 / (ξ * σ)) := by
  have hexp : 1 / (ξ * σ) = 1 / σ * (1 / ξ) := by field_simp
  rw [hexp, Real.rpow_mul hα.le, ← Real.div_rpow (by positivity) (by positivity),
    one_div ξ, Real.le_rpow_inv_iff_of_pos ha (by positivity) (zero_lt_one.trans hξ),
    div_right_comm, le_div_iff₀' hρ]
  exact h

/-- The scalar bound in equation (16) tends to zero as the penalty parameter grows. -/
theorem tendsto_powerPenalty_rate {C : ℝ} (hξ : 1 < ξ) (hσ : 0 < σ) :
    Tendsto (fun a : ℝ => C / a ^ (1 / (ξ * σ))) atTop (𝓝 0) :=
  (tendsto_rpow_atTop (one_div_pos.mpr (mul_pos (zero_lt_one.trans hξ) hσ))).const_div_atTop C

end Optimlib
