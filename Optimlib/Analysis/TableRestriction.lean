module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset
open scoped Classical

private theorem card_sparse_sets (α : Type) [Fintype α] (m : ℕ) :
    (univ.filter fun s : Finset α => s.card ≤ m).card ≤ (Fintype.card α + 1) ^ m := by
  calc
    _ = ∑ j ∈ range (m + 1), (Fintype.card α).choose j := by
      simpa only [mem_range, Nat.lt_succ_iff, univ_filter_card_eq, card_powersetCard,
        card_univ] using (sum_card_fiberwise_eq_card_filter (univ : Finset (Finset α))
          (range (m + 1)) Finset.card).symm
    _ ≤ _ := by
      rw [add_pow]
      refine sum_le_sum fun j hj => ?_
      rw [one_pow, mul_one, Nat.cast_id]
      exact (Nat.choose_le_pow _ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))))

private theorem card_graph_le_restriction {I Q : Type} (T : Finset (I → Q))
    {u v : Finset I} (huv : u ⊆ v) :
    (T.image fun y => u.image fun i => (i, y i)).card ≤
      (T.image fun y (i : ↥v) => y i.val).card := by
  refine card_le_card_of_surjOn
    (fun z : ↥v → Q => u.attach.image fun i => (i.val, z ⟨i.val, huv i.property⟩)) ?_
  intro G hG
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hG
  refine ⟨fun i => y i.val, mem_image_of_mem _ hy, ?_⟩
  simpa only [image_image, Function.comp_def] using
    congrArg (fun s : Finset I => s.image fun i => (i, y i)) (attach_image_val (s := u))

theorem card_le_restriction {I Q A Θ : Type} [Fintype I] [Fintype A]
    {M e K : ℕ} (hM : M ≤ Fintype.card I) (T : Finset (I → Q))
    (f : Finset ((I × Q) ⊕ A) → Finset Θ) (hf : ∀ s, (f s).card ≤ K)
    (P : Θ → (I → Q) → Prop) (huniq : ∀ θ y z, P θ y → P θ z → y = z)
    (h : ∀ y ∈ T, ∃ (s : Finset I) (t : Finset A), s.card ≤ M ∧ t.card ≤ e ∧
      ∃ θ ∈ f ((s.image fun i => (i, y i)).disjSum t), P θ y) :
    ∃ s : Finset I, s.card = M ∧ T.card ≤
      (Fintype.card I + 1) ^ M * (Fintype.card A + 1) ^ e * K *
        (T.image fun y (i : ↥s) => y i.val).card := by
  have hM' : M ≤ (univ : Finset I).card := by simpa using hM
  obtain ⟨s, hs, hmax⟩ := (univ.powersetCard M).exists_max_image
    (fun u : Finset I => (T.image fun y (i : ↥u) => y i.val).card) (powersetCard_nonempty.mpr hM')
  refine ⟨s, mem_powersetCard_univ.mp hs, ?_⟩
  let sets := (univ.filter fun u : Finset I => u.card ≤ M) ×ˢ
    (univ.filter fun t : Finset A => t.card ≤ e)
  let candidates := sets.biUnion fun p =>
    (T.image fun y => p.1.image fun i => (i, y i)).biUnion fun G => f (G.disjSum p.2)
  refine le_trans (b := candidates.card) (card_le_card_of_forall_subsingleton' P ?_ ?_) ?_
  · intro y hy
    obtain ⟨u, t, hu, ht, θ, hθ, hp⟩ := h y hy
    refine ⟨θ, mem_biUnion.mpr ⟨(u, t), ?_, mem_biUnion.mpr ⟨_, mem_image_of_mem _ hy, hθ⟩⟩, hp⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu⟩, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  · exact fun θ _ _ hy _ hz => huniq θ _ _ hy.2 hz.2
  · rw [mul_assoc _ K, mul_comm K]
    refine (card_biUnion_le_card_mul sets _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro p hp
      have hu := (mem_filter.mp (mem_product.mp hp).1).2
      obtain ⟨v, huv, -, hv⟩ := exists_subsuperset_card_eq (subset_univ _) hu hM'
      refine (card_biUnion_le_card_mul _ _ K (fun _ _ => hf _)).trans (Nat.mul_le_mul_right _ ?_)
      exact (card_graph_le_restriction T huv).trans (hmax v (mem_powersetCard_univ.mpr hv))
    · unfold sets
      rw [card_product]
      exact Nat.mul_le_mul (card_sparse_sets I M) (card_sparse_sets A e)

end Optimlib.PolynomialCount
