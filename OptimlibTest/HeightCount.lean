import Optimlib

set_option autoImplicit false

open Module Optimlib.RationalSubspace

namespace Optimlib.Examples.HeightCount

theorem uniform_height_count :
    ∃ C : ℝ, 0 < C ∧ ∀ p s : ℕ, 1 ≤ s → s < p → ∀ D : ℝ, 1 ≤ D →
      ({E : Submodule ℝ (Fin p → ℝ) |
        finrank ℝ E = s ∧ IsRational E ∧ height E ≤ D}.ncard : ℝ) ≤ C * p.choose s * D ^ p := by
  obtain ⟨C, hC, h⟩ := exists_height_count_bound.{0}
  refine ⟨C, hC, fun p s hs hp D hD => ?_⟩
  simpa only [bounded, Fintype.card_fin] using h (Fin p) s hs (by simpa using hp.le) D hD

theorem lines_and_hyperplanes :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 2 ≤ p → ∀ D : ℝ, 1 ≤ D →
      ((bounded (Fin p) 1 D).ncard : ℝ) ≤ C * p * D ^ p ∧
      ((bounded (Fin p) (p - 1) D).ncard : ℝ) ≤ C * p * D ^ p := by
  obtain ⟨C, hC, h⟩ := uniform_height_count
  refine ⟨C, hC, fun p hp D hD => ⟨?_, ?_⟩⟩
  · simpa only [bounded, Nat.choose_one_right] using h p 1 le_rfl hp D hD
  · simpa only [bounded, Nat.choose_symm (show 1 ≤ p by omega), Nat.choose_one_right] using
      h p (p - 1) (by omega) (by omega) D hD

theorem shifted_identity :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (s : ℕ) (v : Fin s → ℝ),
      let w := fun z : Fin s → ℤ =>
        (1 + (v + integerPoint z) ⬝ᵥ (v + integerPoint z)) ^ (-((s : ℝ) / 2 + 1 / 4))
      Summable w ∧ (∑' z, w z) ≤ 1 + C * Real.exp (-c * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_shifted_row_tsum_bound.{0}
  refine ⟨C, c, hC, hc, fun s v => ?_⟩
  simpa using h (Fin s) s (by simp) 1 (by rw [sub_self]; exact Matrix.PosSemidef.zero) v

theorem index_two :
    {L : Submodule ℤ (Fin 2 → ℤ) | latticeIndex L = 2}.ncard = 3 := by
  rw [ncard_index_eq 2 (by decide)]
  decide

end Optimlib.Examples.HeightCount

#print axioms Optimlib.ShiftedGaussian.inverse_power_sum_le
#print axioms Optimlib.ShiftedGaussian.exists_small_time_bound
#print axioms Optimlib.ShiftedGaussian.exists_large_time_bound
#print axioms Optimlib.ShiftedGaussian.exists_inverse_power_bound
#print axioms Optimlib.ShiftedGaussian.sum_le
#print axioms Optimlib.ShiftedGaussian.sum_le_exp
#print axioms Optimlib.ShiftedGaussian.sum_quadratic_le
#print axioms Optimlib.RationalSubspace.exists_shifted_row_bound
#print axioms Optimlib.RationalSubspace.exists_shifted_row_tsum_bound
#print axioms Optimlib.RationalSubspace.one_le_det_one_add_gram
#print axioms Optimlib.RationalSubspace.exists_gram_bound
#print axioms Optimlib.RationalSubspace.exists_gram_tsum_bound
#print axioms Optimlib.RationalSubspace.sum_inv_sqrt_le
#print axioms Optimlib.RationalSubspace.sum_inv_pow_le
#print axioms Optimlib.RationalSubspace.latticeIndex
#print axioms Optimlib.RationalSubspace.exists_index_step_ncard
#print axioms Optimlib.RationalSubspace.exists_index_step
#print axioms Optimlib.RationalSubspace.finite_index_eq
#print axioms Optimlib.RationalSubspace.ncard_index_eq
#print axioms Optimlib.RationalSubspace.summable_index_series_excess
#print axioms Optimlib.RationalSubspace.index_sum_le_product
#print axioms Optimlib.RationalSubspace.exists_index_sum_bound
#print axioms Optimlib.RationalSubspace.exists_graph_charts
#print axioms Optimlib.RationalSubspace.exists_graph_count_bound
#print axioms Optimlib.RationalSubspace.exists_height_count_bound
#print axioms Optimlib.Examples.HeightCount.uniform_height_count
#print axioms Optimlib.Examples.HeightCount.lines_and_hyperplanes
#print axioms Optimlib.Examples.HeightCount.shifted_identity
#print axioms Optimlib.Examples.HeightCount.index_two
