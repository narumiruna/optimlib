import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.RecordProbability

open Real DenseSDP RecordPrecision

theorem from_uniform_counts (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 0.001 → ∀ B : ℝ, 1000000000000000 ≤ B →
      ∃ (C C₀ : ℝ) (m₀ : ℕ), 1 ≤ C ∧
        ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m), 2 ≤ n → m₀ ≤ m →
          m < n * (n + 1) / 2 → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ → Parameters m B C ξ →
          P.RecordEstimates ℓ B C ξ a) : SufficientPrecision log := by
  obtain ⟨ξ, hξ, hξ', h₁⟩ := exists_loss_parameters (a + 3) (by positivity)
  obtain ⟨hx, B, hB, h₂⟩ := h₁ ξ hξ le_rfl
  obtain ⟨C, _, _, hC, hcounts⟩ := h ξ hξ hξ' B hB
  exact sufficientPrecision_of_estimates ha hB hC hξ hξ' hx (h₂ B C le_rfl hC) hcounts

theorem weaker_rates (h : SufficientPrecision log) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    SufficientPrecision (fun x => (log x) ^ (1 + η)) ∧
    SufficientPrecision (fun x => x ^ δ) ∧ SufficientPrecision (fun x => x ^ (1 + δ)) :=
  ⟨h.log_power hη.le, h.power hδ, h.power (by positivity)⟩

theorem empty_keys (m : ℕ) (W K : ℝ) : ProfileRecord.keys m 0 W K = ∅ := by
  simp [ProfileRecord.keys]

theorem single_key : ProfileRecord.keys 2 1 2 0 = {(1, 1, 1)} := by
  ext ⟨t, e, D⟩
  simp [ProfileRecord.keys]
end Optimlib.Examples.RecordProbability

#print axioms Optimlib.Examples.RecordProbability.from_uniform_counts
#print axioms Optimlib.Examples.RecordProbability.weaker_rates
#print axioms Optimlib.Examples.RecordProbability.empty_keys
#print axioms Optimlib.Examples.RecordProbability.single_key

#print axioms Optimlib.ProfileRecord.keys
#print axioms Optimlib.ProfileRecord.key
#print axioms Optimlib.ProfileRecord.key_height_sq
#print axioms Optimlib.ProfileRecord.key_cost
#print axioms Optimlib.ProfileRecord.Scheduled.key_mem
#print axioms Optimlib.ProfileRecord.keys_card
#print axioms Optimlib.RecordPrecision.term
#print axioms Optimlib.RecordPrecision.loss_le
#print axioms Optimlib.RecordPrecision.sum_term_le
#print axioms Optimlib.RecordPrecision.exists_loss_parameters
#print axioms Optimlib.RecordPrecision.sum_le
#print axioms Optimlib.RecordPrecision.AtKey
#print axioms Optimlib.RecordPrecision.Estimates
#print axioms Optimlib.RecordPrecision.Estimates.expect_le
#print axioms Optimlib.DenseSDP.dualSpectralBudget
#print axioms Optimlib.DenseSDP.dualSpectralBudget_nonneg
#print axioms Optimlib.DenseSDP.dualSpectralBudget_le_rank_mul
#print axioms Optimlib.DenseSDP.SufficientPrecision.coefficient_budgets
#print axioms Optimlib.DenseSDP.MarginBound
#print axioms Optimlib.DenseSDP.MarginBound.mono
#print axioms Optimlib.DenseSDP.SufficientPrecision
#print axioms Optimlib.DenseSDP.SufficientPrecision.mono
#print axioms Optimlib.DenseSDP.SufficientPrecision.log_power
#print axioms Optimlib.DenseSDP.SufficientPrecision.power
#print axioms Optimlib.DenseSDP.RecordEstimates
#print axioms Optimlib.DenseSDP.marginBound_of_estimates
#print axioms Optimlib.DenseSDP.sufficientPrecision_of_estimates
