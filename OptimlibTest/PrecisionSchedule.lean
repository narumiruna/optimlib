import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.PrecisionSchedule

open ApproximationProfile AuxiliaryRows PairedSavings Finset

theorem two_profiles {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W R K p γ C : ℝ} {T : ℕ} (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ)
    (hW : 1 < W) (hR : 1 ≤ R) (hx : R⁻¹ < ‖x‖) (hy : R⁻¹ < ‖y‖)
    (hK : 1 < K) (hp : 0 < p) (hγ : 0 ≤ γ) (hC : 0 < C)
    (hsize : C * K ^ (p + γ) ≤ T) (hlow : min (F W R x T) (F W R y T) < K) :
    ∃ A, PrecisionScore.IsSelected (fun s => min (F W R x s) (F W R y s)) T K p γ C A := by
  apply PrecisionScore.exists_selected hK hp hγ hC hsize _ _ hlow.le
  · exact ((F_monotone hW hR x).min (F_monotone hW hR y)).monotoneOn _
  · intro i hi
    have hR' := zero_lt_one.trans_le hR
    have h : (R ^ i)⁻¹ ≤ R⁻¹ := inv_anti₀ hR' (le_self_pow₀ hR (mem_Ioc.mp hi).1.ne')
    exact lt_min ((by norm_num : (0 : ℝ) < 0.03).trans_le (F_lower hW hR' (h.trans_lt hx)))
      ((by norm_num : (0 : ℝ) < 0.03).trans_le (F_lower hW hR' (h.trans_lt hy)))

theorem single_stage : Schedule 1 (fun i => if i = 0 then 1 else 1 / 2) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · intro h hh
    split <;> norm_num
  · intro h hh
    have := (mem_Icc.mp hh).1
    simp [show h ≠ 0 by omega]

theorem exact_extra_position :
    netCharge 1 (fun _ => 2) (fun i => if i = 0 then 0 else 1)
      (fun i => if i = 1 then 1.028 else 0) 1 = 1 - 0.028 := by
  norm_num [netCharge]

theorem keep_final_exponent : roundedAlphabet 1 (fun _ => 0.0001) 1 = 0.0001 := by
  simp [roundedAlphabet]

end Optimlib.Examples.PrecisionSchedule

#print axioms Optimlib.RationalSubspace.finite_height_le
#print axioms Optimlib.ApproximationProfile.feasible
#print axioms Optimlib.ApproximationProfile.F
#print axioms Optimlib.ApproximationProfile.G
#print axioms Optimlib.ApproximationProfile.cost_nonneg
#print axioms Optimlib.ApproximationProfile.cost_le_value
#print axioms Optimlib.ApproximationProfile.finite_cost_le
#print axioms Optimlib.ApproximationProfile.F_attained
#print axioms Optimlib.ApproximationProfile.G_eq_of_mem_minimizers
#print axioms Optimlib.ApproximationProfile.G_attained
#print axioms Optimlib.ApproximationProfile.F_le_cost
#print axioms Optimlib.ApproximationProfile.G_le_value
#print axioms Optimlib.ApproximationProfile.F_monotone
#print axioms Optimlib.ApproximationProfile.value_monotone
#print axioms Optimlib.ApproximationProfile.G_monotone
#print axioms Optimlib.ApproximationProfile.G_le_F_add
#print axioms Optimlib.ApproximationProfile.distance_le_of_value_le
#print axioms Optimlib.ApproximationProfile.distance_bot
#print axioms Optimlib.ApproximationProfile.ne_bot_of_distance_le
#print axioms Optimlib.ApproximationProfile.cost_lower
#print axioms Optimlib.ApproximationProfile.F_lower
#print axioms Optimlib.ApproximationProfile.G_bounds
#print axioms Optimlib.PrecisionScore.score
#print axioms Optimlib.PrecisionScore.IsSelected
#print axioms Optimlib.PrecisionScore.score_zero
#print axioms Optimlib.PrecisionScore.comparison_of_score_le
#print axioms Optimlib.PrecisionScore.selected_of_minimal
#print axioms Optimlib.PrecisionScore.exists_selected
#print axioms Optimlib.PrecisionScore.exists_power_selected
#print axioms Optimlib.AuxiliaryRows.Schedule
#print axioms Optimlib.AuxiliaryRows.weight
#print axioms Optimlib.AuxiliaryRows.count
#print axioms Optimlib.AuxiliaryRows.occurrences
#print axioms Optimlib.AuxiliaryRows.cost
#print axioms Optimlib.AuxiliaryRows.selectionBound
#print axioms Optimlib.AuxiliaryRows.weight_zero
#print axioms Optimlib.AuxiliaryRows.one_le_weight
#print axioms Optimlib.AuxiliaryRows.count_mul_le
#print axioms Optimlib.AuxiliaryRows.increment
#print axioms Optimlib.AuxiliaryRows.weighted_step
#print axioms Optimlib.AuxiliaryRows.weighted_product
#print axioms Optimlib.AuxiliaryRows.cost_self
#print axioms Optimlib.AuxiliaryRows.cost_le
#print axioms Optimlib.AuxiliaryRows.selection_sum_le
#print axioms Optimlib.AuxiliaryRows.selectionBound_le
#print axioms Optimlib.AuxiliaryRows.initial_weight
#print axioms Optimlib.AuxiliaryRows.distinct_cost
#print axioms Optimlib.AuxiliaryRows.bounds
#print axioms Optimlib.PairedSavings.netCharge
#print axioms Optimlib.PairedSavings.netCharge_le
#print axioms Optimlib.PairedSavings.exact_netCharge_le
#print axioms Optimlib.PairedSavings.exponent_le
#print axioms Optimlib.PairedSavings.roundDown
#print axioms Optimlib.PairedSavings.roundedAlphabet
#print axioms Optimlib.PairedSavings.rounded_gaps
#print axioms Optimlib.PairedSavings.rounded_netCharge_le
#print axioms Optimlib.PairedSavings.rounded_exponent_le
#print axioms Optimlib.PairedSavings.weighted_charge_le
#print axioms Optimlib.PairedSavings.coefficient_charge_le
#print axioms Optimlib.Examples.PrecisionSchedule.two_profiles
#print axioms Optimlib.Examples.PrecisionSchedule.single_stage
#print axioms Optimlib.Examples.PrecisionSchedule.exact_extra_position
#print axioms Optimlib.Examples.PrecisionSchedule.keep_final_exponent
