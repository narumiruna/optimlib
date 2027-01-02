module

public import Optimlib.Analysis.RowCover

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows.RowTest

open Finset
open scoped Classical

variable {Ω Θ α : Type} [Fintype α] {M L i K D : ℕ} {p : ℕ → ℝ} {r : RowTest Ω Θ}

def graph {β : Type} (x : α → Ω) (y : β → Ω) [Fintype β] :
    Finset ((α ⊕ β) × Ω) :=
  univ.image (fun a => (a, Sum.elim x y a))

private def selectedGraph {β : Type} (s : Finset α) (t : Finset β) (z : (↥s ⊕ ↥t) → Ω) :
    Finset ((α ⊕ β) × Ω) :=
  univ.image (fun a => (Sum.map Subtype.val Subtype.val a, z a))

private theorem exists_selectedGraph {β : Type} [Fintype β] {x : α → Ω} {y : β → Ω}
    {v : Finset ((α ⊕ β) × Ω)} (hv : v ⊆ graph x y) :
    ∃ (s : Finset α) (t : Finset β), s.card + t.card = v.card ∧
      selectedGraph s t (restrictPair s t x y) = v ∧ ∀ b ∈ t, (Sum.inr b, y b) ∈ v := by
  obtain ⟨u, rfl⟩ := subset_univ_image_iff.mp hv
  refine ⟨u.toLeft, u.toRight, ?_, ?_, fun b hb =>
    mem_image.mpr ⟨.inr b, mem_toRight.mp hb, rfl⟩⟩
  · rw [card_toLeft_add_card_toRight]
    exact (card_image_of_injective u (fun _ _ e => congrArg Prod.fst e)).symm
  · ext ⟨a, b⟩
    cases a <;> simp [selectedGraph, restrictPair, Sum.exists, Subtype.exists]

theorem cover_of_catalogue [Fintype Ω] (hv : r.Valid L p) (hi : i ∈ Icc 1 L)
    (h : α → ℕ) (hh : ∀ a, h a ∈ Icc 1 i)
    (f : Finset ((α ⊕ ↥(occurrences M p i)) × Ω) → Finset Θ)
    (hn : ∀ s, (f s).card ≤ K)
    (hf : ∀ x y, r.Joint M p i h x y → ∃ s ⊆ graph x y, s.card ≤ D ∧ ∃ θ ∈ f s,
      (∀ a, r.upper i (h a) θ (x a)) ∧ (∀ b : ↥(occurrences M p i), r.lower i b.val.1 θ (y b)) ∧
      ∀ b : ↥(occurrences M p i), (Sum.inr b, y b) ∈ s → r.upper i b.val.1 θ (y b)) :
    Nonempty (r.Cover M p i D K h) := by
  refine ⟨⟨fun s t z => (f (selectedGraph s t z)).filter fun θ =>
    ∀ a, r.upper (i - 1) (transfer h s t a) θ (z a),
    fun _ _ _ => (card_filter_le _ _).trans (hn _),
    fun _ _ _ _ hθ => (mem_filter.mp hθ).2, ?_⟩⟩
  intro x y hxy
  obtain ⟨v, hsub, hd, θ, hθ, hx, hy, ht⟩ := hf x y hxy
  obtain ⟨s, t, hc, he, hm⟩ := exists_selectedGraph hsub
  refine ⟨s, t, hc.trans_le hd, θ, mem_filter.mpr ⟨?_, ?_⟩, fun a _ => hx a, fun b _ => hy b⟩
  · rwa [he]
  · rintro (a | b)
    · exact hv.push i hi _ (hh a.val) θ _ (hx a.val)
    · exact hv.push i hi _ (mem_sigma.mp b.val.property).1 θ _ (ht b.val (hm b.val b.property))

end Optimlib.AuxiliaryRows.RowTest
