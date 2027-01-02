module

public import Optimlib.Analysis.AuxiliaryRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset
open scoped Classical

namespace Optimlib.AuxiliaryRows

variable {α : Type} [Fintype α] {M L i : ℕ} {p : ℕ → ℝ}

omit [Fintype α] in
private theorem prod_by_stage (s : Finset α) (h : α → ℕ) (hh : ∀ a, h a ∈ Icc 1 i)
    (f : ℕ → ℝ) :
    (∏ a ∈ s, f (h a)) = ∏ j ∈ Icc 1 i, f j ^ #{a ∈ s | h a = j} := by
  rw [← prod_fiberwise_of_maps_to' (s := s) (fun a _ => hh a) f]
  simp only [prod_const]

private theorem card_occurrences_compl (t : Finset ↥(occurrences M p i)) {j : ℕ}
    (hj : j ∈ Icc 1 i) :
    #{a ∈ tᶜ | a.val.1 = j} = count M p i j - #{a ∈ t | a.val.1 = j} := by
  apply Nat.eq_sub_of_add_eq
  rw [card_filter, card_filter, sum_compl_add_sum,
    sum_coe_sort (occurrences M p i) (fun x => if x.1 = j then (1 : ℕ) else 0),
    occurrences, sum_sigma]
  simp [apply_ite Finset.card, hj]

theorem weighted_occurrences (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ≤ L)
    (h : α → ℕ) (hh : ∀ a, h a ∈ Icc 1 i) (hα : Fintype.card α ≤ M) (s : Finset α)
    (t : Finset ↥(occurrences M p i)) (ht : t.card ≤ M) {b : ℕ → ℝ}
    (hb : ∀ j ∈ Icc 1 i, 0 ≤ b j ∧ b j ≤ 1) :
    (∏ a ∈ sᶜ, (b (h a) + p (h a))) * (∏ a ∈ tᶜ, (1 - b a.val.1)) ≤
      (∏ a ∈ sᶜ, (p (h a) * weight (i - h a))) *
        ∏ j ∈ Icc 1 (i - 1), (1 - b j) ^ count M p (i - 1) j := by
  have haux : (∏ a ∈ tᶜ, (1 - b a.val.1)) =
      ∏ j ∈ Icc 1 i, (1 - b j) ^ (count M p i j - #{a ∈ t | a.val.1 = j}) := by
    rw [prod_by_stage tᶜ (fun a => a.val.1) (fun a => (mem_sigma.mp a.property).1)
      (fun j => 1 - b j)]
    exact prod_congr rfl fun j hj => congrArg _ (card_occurrences_compl t hj)
  have hprev : (∏ j ∈ Icc 1 (i - 1), (1 - b j) ^ count M p (i - 1) j) =
      ∏ j ∈ Icc 1 i, (1 - b j) ^ count M p (i - 1) j := by
    refine prod_subset (Icc_subset_Icc le_rfl (Nat.sub_le _ _)) ?_
    intro j hj hj'
    have hn : ¬ j ≤ i - 1 := fun hle => hj' (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hle⟩)
    simp [count, hn]
  rw [prod_by_stage sᶜ h hh (fun j => b j + p j), haux, ← prod_mul_distrib,
    prod_by_stage sᶜ h hh (fun j => p j * weight (i - j)), hprev]
  simpa only [mul_comm (weight _) (p _)] using weighted_product hM hp hi hb
    (j := fun j => #{a ∈ sᶜ | h a = j}) (g := fun j => #{a ∈ t | a.val.1 = j})
    (fun _ _ => (card_le_univ _).trans hα) (fun _ _ => (card_filter_le _ _).trans ht)

theorem selection_sum_subtype (hp : Schedule L p) (hi : i ∈ Icc 1 L) (M : ℕ) :
    (∑ t : Finset ↥(occurrences M p i), ∏ a ∈ t, cost p i a.val.1) ≤
      selectionBound M L p i := by
  have h := selection_sum_le hp hi M
  rw [← prod_one_add, ← prod_coe_sort, prod_one_add, powerset_univ] at h
  exact h

end Optimlib.AuxiliaryRows
