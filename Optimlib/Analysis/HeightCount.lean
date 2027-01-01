module

public import Optimlib.Analysis.GraphCharts
public import Optimlib.Analysis.HeightUnion
public import Optimlib.Analysis.GraphCount

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Module

theorem exists_height_count_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type*) [Fintype ι] (s : ℕ),
      1 ≤ s → s ≤ Fintype.card ι → ∀ D : ℝ, 1 ≤ D →
        ((bounded ι s D).ncard : ℝ) ≤ C * (Fintype.card ι).choose s * D ^ Fintype.card ι := by
  classical
  obtain ⟨C, hC, hcount⟩ := exists_graph_count_bound
  refine ⟨C, hC, ?_⟩
  intro ι _ s hs hsp D hD
  let a := Fintype.card ι - s
  let U := bounded ι s D
  let : Fintype U := (finite_bounded ι s D).fintype
  obtain ⟨e, he⟩ := exists_graph_charts ι s
  choose S M hM using fun E : U => he E.val E.property.1 E.property.2.1
  let fiber := fun I => Finset.univ.filter fun E : U => S E = I
  have hf (I) : ((fiber I).card : ℝ) ≤ C * D ^ Fintype.card ι := by
    have hinj : Set.InjOn M ↑(fiber I) := by
      intro E hE F hF heq
      have hS : S E = S F := (mem_filter.mp hE).2.trans (mem_filter.mp hF).2.symm
      refine Subtype.ext (Submodule.ext fun x => ?_)
      rw [(hM E).2.2, (hM F).2.2, hS, heq]
    rw [← card_image_of_injOn hinj]
    conv_rhs => rw [← Nat.add_sub_of_le hsp]
    apply hcount s a hs D hD
    intro N hN
    obtain ⟨E, _, rfl⟩ := mem_image.mp hN
    exact ⟨(hM E).1, (hM E).2.1.trans_le E.property.2.2⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise (f := S) (t := Finset.univ) (fun _ _ => mem_univ _), Nat.cast_sum]
  refine (sum_le_sum (s := Finset.univ) (fun I _ => hf I)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset_len]
  ring

end Optimlib.RationalSubspace
