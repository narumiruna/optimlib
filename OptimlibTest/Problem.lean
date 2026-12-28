/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

namespace Optimlib.Examples

open Set

theorem infeasible_problem (f : ℝ → ℝ) :
    minimizers f ∅ = ∅ ∧ localMinimizers f ∅ = ∅ ∧ optimalValue f ∅ = ⊤ := by
  simp [minimizers, localMinimizers]

theorem infeasible_comparison :
    IsMinOn (fun _ : ℝ => (1 : ℝ)) (Ici 1) 0 ∧
      (0 : ℝ) ∉ minimizers (fun _ => 1) (Ici 1) ∧
      (0 : ℝ) ∉ localMinimizers (fun _ => 1) (Ici 1) := by
  simp [isMinOn_iff, mem_minimizers_iff, mem_localMinimizers_iff]

theorem identity_unbounded : optimalValue id (univ : Set ℝ) = ⊥ := by
  apply eq_bot_iff.mpr
  by_contra! h
  obtain ⟨r, _, hr⟩ := EReal.lt_iff_exists_real_btwn.mp h
  exact (not_lt_of_ge (optimalValue_le id (mem_univ r))) hr

theorem open_interval_unattained :
    optimalValue id (Ioo 0 1 : Set ℝ) = 0 ∧ minimizers id (Ioo 0 1 : Set ℝ) = ∅ := by
  have hval : optimalValue id (Ioo 0 1 : Set ℝ) = 0 := by
    refine le_antisymm ?_ (le_optimalValue_iff.mpr fun x hx => by simpa using hx.1.le)
    by_contra! h
    obtain ⟨r, hr, hu⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min h zero_lt_one)
    have hm : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨by simpa using hr, EReal.coe_lt_coe_iff.mp (by simpa using (lt_min_iff.mp hu).2)⟩
    exact (not_lt_of_ge (optimalValue_le id hm)) (lt_min_iff.mp hu).1
  refine ⟨hval, eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨h, h'⟩ := mem_minimizers_iff_optimalValue.mp hx
  exact h.1.ne (EReal.coe_eq_coe_iff.mp (by simpa [hval] using h'))

theorem square_on_interval : minimizers (fun x : ℝ => x ^ 2) (Icc 1 2) = {1} := by
  have h : (1 : ℝ) ∈ minimizers (fun x => x ^ 2) (Icc 1 2) := by
    refine ⟨by norm_num, fun y hy => ?_⟩
    exact pow_le_pow_left₀ zero_le_one hy.1 2
  ext x
  rw [mem_singleton_iff]
  refine ⟨fun hx => ?_, by rintro rfl; exact h⟩
  have heq : x ^ 2 = 1 ^ 2 := eq_of_mem_minimizers hx h
  nlinarith [show 1 ≤ x from hx.1.1]

theorem neg_square_maximum :
    IsMaxOn (fun x : ℝ => -(x ^ 2)) (Icc 1 2) 1 := by
  refine (mem_minimizers_neg_iff.mp ?_).2
  simp only [neg_neg, square_on_interval, mem_singleton_iff]

theorem continuous_has_local_solution {f : ℝ → ℝ} (hf : Continuous f) :
    (localMinimizers f (Icc 1 2)).Nonempty :=
  (minimizers_nonempty_of_isCompact isCompact_Icc (nonempty_Icc.mpr (by norm_num))
    hf.continuousOn).mono (minimizers_subset_localMinimizers f _)

end Optimlib.Examples

#print axioms Optimlib.existsUnique_norm_eq_iInf_of_closed_convex
#print axioms Optimlib.minimizers
#print axioms Optimlib.mem_minimizers_iff
#print axioms Optimlib.eq_of_mem_minimizers
#print axioms Optimlib.mem_minimizers_neg_iff
#print axioms Optimlib.optimalValue
#print axioms Optimlib.optimalValue_empty
#print axioms Optimlib.optimalValue_le
#print axioms Optimlib.le_optimalValue_iff
#print axioms Optimlib.mem_minimizers_iff_optimalValue
#print axioms Optimlib.localMinimizers
#print axioms Optimlib.mem_localMinimizers_iff
#print axioms Optimlib.minimizers_subset_localMinimizers
#print axioms Optimlib.minimizers_nonempty_of_isCompact
#print axioms Optimlib.Examples.infeasible_problem
#print axioms Optimlib.Examples.infeasible_comparison
#print axioms Optimlib.Examples.identity_unbounded
#print axioms Optimlib.Examples.open_interval_unattained
#print axioms Optimlib.Examples.square_on_interval
#print axioms Optimlib.Examples.neg_square_maximum
#print axioms Optimlib.Examples.continuous_has_local_solution
