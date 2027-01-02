module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Finset

theorem exists_representatives_of_integer_fibers {α β : Type*} (s : Finset α) (g : α → β)
    (u : α → ℝ) {σ : ℝ} (hσ : 1 ≤ σ) (hu : ∀ i ∈ s, ∃ z : ℤ, u i = (z : ℝ))
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, g i = g j → |u i - u j| ≤ σ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, g i = g j → u i = u j → i = j) :
    ∃ t : Finset α, t ⊆ s ∧ Set.InjOn g (t : Set α) ∧ (s.card : ℝ) ≤ 2 * σ * (t.card : ℝ) ∧
      ∀ i ∈ s, ∃ j ∈ t, g j = g i := by
  classical
  have hsurj : Set.SurjOn g s (s.image g) := surjOn_iff_subset_image.mpr (Subset.refl _)
  obtain ⟨t, ht, hg, he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  refine ⟨t, ht, hg, ?_, fun i hi => mem_image.mp (he.symm ▸ mem_image_of_mem g hi)⟩
  rw [← card_image_of_injOn hg, he, card_eq_sum_card_image g s, Nat.cast_sum,
    mul_comm (2 * σ), ← nsmul_eq_mul, ← sum_const]
  choose! z hz using hu
  refine sum_le_sum fun b hb => ?_
  let F := {i ∈ s | g i = b}
  have hF : F.Nonempty := filter_nonempty_iff.mpr (mem_image.mp hb)
  obtain ⟨i, hi, hmin⟩ := F.exists_min_image z hF
  obtain ⟨j, hj, hmax⟩ := F.exists_max_image z hF
  have hcard : F.card ≤ (Icc (z i) (z j)).card := by
    refine card_le_card_of_injOn z (fun k hk => mem_Icc.mpr ⟨hmin k hk, hmax k hk⟩) ?_
    intro k hk l hl hkl
    obtain ⟨hk, hk'⟩ := mem_filter.mp hk
    obtain ⟨hl, hl'⟩ := mem_filter.mp hl
    apply hinj k hk l hl (hk'.trans hl'.symm)
    rw [hz k hk, hz l hl, hkl]
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (Int.le_add_one (hmin j hj)),
    Int.cast_sub, Int.cast_add, Int.cast_one, add_sub_right_comm, two_mul]
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  rw [← hz i hi, ← hz j hj]
  exact add_le_add ((le_abs_self _).trans (hdiam j hj i hi (hj'.trans hi'.symm))) hσ

end Optimlib
