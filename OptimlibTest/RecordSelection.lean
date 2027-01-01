import Optimlib

set_option autoImplicit false

open Optimlib.RecordSelection

namespace Optimlib.Examples.RecordSelection

theorem isolated_records :
    chargedTimes (fun t => if t = 1 then 3 / 2 else if t = 3 then 3 else 1) 1 3 = {1, 3} := by
  ext t
  simp only [chargedTimes, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h : 0 < t ∧ t ≤ 3
  · obtain ⟨_, _⟩ := h
    interval_cases t <;> norm_num [charge, clip, runningMax]
  · omega

end Optimlib.Examples.RecordSelection

#print axioms Optimlib.RecordSelection.runningMax
#print axioms Optimlib.RecordSelection.clip
#print axioms Optimlib.RecordSelection.charge
#print axioms Optimlib.RecordSelection.chargedTimes
#print axioms Optimlib.RecordSelection.group
#print axioms Optimlib.RecordSelection.score
#print axioms Optimlib.RecordSelection.runningMax_mono
#print axioms Optimlib.RecordSelection.le_runningMax
#print axioms Optimlib.RecordSelection.charge_nonneg
#print axioms Optimlib.RecordSelection.sum_charge
#print axioms Optimlib.RecordSelection.sum_chargedTimes
#print axioms Optimlib.RecordSelection.sum_charge_le_sub
#print axioms Optimlib.RecordSelection.strict_record
#print axioms Optimlib.RecordSelection.exists_heavy_group
#print axioms Optimlib.RecordSelection.exists_last_charged
#print axioms Optimlib.RecordSelection.score_step
#print axioms Optimlib.RecordSelection.group_deficit
#print axioms Optimlib.RecordSelection.IsSelected
#print axioms Optimlib.RecordSelection.exists_selected
#print axioms Optimlib.PenalizedMinimizer.objective
#print axioms Optimlib.PenalizedMinimizer.decreasing_differences
#print axioms Optimlib.PenalizedMinimizer.cost_gap
#print axioms Optimlib.PenalizedMinimizer.mixed_le
#print axioms Optimlib.PenalizedMinimizer.nested
#print axioms Optimlib.PenalizedMinimizer.rational_inf_sup
#print axioms Optimlib.PenalizedMinimizer.cost
#print axioms Optimlib.PenalizedMinimizer.distance
#print axioms Optimlib.PenalizedMinimizer.distance_antitone
#print axioms Optimlib.PenalizedMinimizer.value
#print axioms Optimlib.PenalizedMinimizer.IsSubmodular
#print axioms Optimlib.PenalizedMinimizer.IsChoice
#print axioms Optimlib.PenalizedMinimizer.IsChoice.le
#print axioms Optimlib.PenalizedMinimizer.IsChoice.unique
#print axioms Optimlib.PenalizedMinimizer.IsChoice.eq_of_finrank_eq
#print axioms Optimlib.PenalizedMinimizer.IsChoice.cost_eq_of_finrank_eq
#print axioms Optimlib.PenalizedMinimizer.cost_le_of_le
#print axioms Optimlib.HeightRange.Approximates
#print axioms Optimlib.HeightRange.HasLowHeight
#print axioms Optimlib.HeightRange.HasHighCost
#print axioms Optimlib.HeightRange.InRemainingRange
#print axioms Optimlib.HeightRange.remaining_range
#print axioms Optimlib.HeightRange.remaining_range_of_pairs
#print axioms Optimlib.Examples.RecordSelection.isolated_records
