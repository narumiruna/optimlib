module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedSavings

open Finset

theorem tail_charge_le {L : ℕ} {d : ℝ} {z : ℕ → ℝ} {T : Finset ℕ}
    (hd : 0 ≤ d) (hz : ∀ i < L, z i ≤ z (i + 1)) (hT : T ⊆ range L)
    (ht : ∀ i ∈ T, z (i + 1) - z 0 ≤ d ∨ z L - z i ≤ d) :
    (∑ i ∈ T, (z (i + 1) - z i)) ≤ 2 * d := by
  let y (i : ℕ) := min (z i) (z 0 + d) + max (z i) (z L - d)
  calc
    _ ≤ ∑ i ∈ T, (y (i + 1) - y i) := by
      refine sum_le_sum fun i hi => ?_
      have h := hz i (mem_range.mp (hT hi))
      dsimp [y]
      rw [add_sub_add_comm]
      rcases ht i hi with hl | hr
      · exact le_add_of_le_of_nonneg
          (sub_le_sub (le_min le_rfl (sub_le_iff_le_add'.mp hl)) (min_le_left _ _))
          (sub_nonneg.mpr (max_le_max_right _ h))
      · exact le_add_of_nonneg_of_le (sub_nonneg.mpr (min_le_min_right _ h))
          (sub_le_sub (le_max_left _ _) (max_le le_rfl (sub_le_comm.mp hr)))
    _ ≤ ∑ i ∈ range L, (y (i + 1) - y i) := by
      refine sum_le_sum_of_subset_of_nonneg hT fun i hi _ => ?_
      have h := hz i (mem_range.mp hi)
      exact sub_nonneg.mpr (add_le_add (min_le_min_right _ h) (max_le_max_right _ h))
    _ ≤ 2 * d := by
      rw [sum_range_sub]
      dsimp [y]
      rw [min_eq_left (le_add_of_nonneg_right hd), max_eq_left (sub_le_self _ hd),
        add_sub_add_comm, two_mul]
      exact add_le_add (sub_le_iff_le_add'.mpr (min_le_right _ _))
        (sub_le_comm.mpr (le_max_right _ _))

end Optimlib.PairedSavings
