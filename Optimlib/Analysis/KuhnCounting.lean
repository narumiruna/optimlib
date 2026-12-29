/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.KuhnAdjacency

/-!
# Counting colored facets

Count cell-facet incidences with the first `d` colors. On the cell side a repeated
color gives two choices of a facet. On the facet side internal facets count twice.
Neither count yet needs a boundary condition on the coloring.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.Kuhn

open Finset
open scoped Classical

variable {d m : ℕ} {s c : Finset (Vertex d)}

/-- A grid labeling by coordinates. Values away from valid vertices are immaterial. -/
abbrev Coloring (d : ℕ) := Vertex d → Fin (d + 1)

/-- A vertex may be labeled only by a strictly positive barycentric coordinate. -/
def Sperner (m : ℕ) (color : Coloring d) : Prop := ∀ x, Valid m x → 0 < gap m x (color x)

/-- Cells carrying all `d + 1` colors. -/
noncomputable def fullCells (m : ℕ) (color : Coloring d) :=
  (cells d m).filter fun c => c.image color = univ

/-- Facets carrying the first `d` colors. -/
noncomputable def marked (m : ℕ) (color : Coloring d) :=
  (facets d m).filter fun s => s.image color = univ.erase (Fin.last d)

/-- The marked facets of one cell. -/
noncomputable def markedIn (m : ℕ) (color : Coloring d) (c : Finset (Vertex d)) :=
  (marked m color).filter fun s => s ⊆ c

/-- The marked facets on the boundary of the ambient simplex. -/
noncomputable def markedBoundary (m : ℕ) (color : Coloring d) :=
  (marked m color).filter (Boundary m)

variable {color : Coloring d}

private theorem mem_markedIn (hc : c ∈ cells d m) : s ∈ markedIn m color c ↔
    s ⊆ c ∧ s.card = d ∧ s.image color = univ.erase (Fin.last d) := by
  simp only [markedIn, marked, mem_filter, facets, mem_pieces]
  exact ⟨fun ⟨⟨⟨_, hcard⟩, him⟩, hsub⟩ => ⟨hsub, hcard, him⟩,
    fun ⟨hsub, hcard, him⟩ => ⟨⟨⟨(mem_pieces.mp hc).1.mono hsub, hcard⟩, him⟩, hsub⟩⟩

private theorem markedIn_inj (hc : c ∈ cells d m) (hs : s ∈ markedIn m color c) :
    Set.InjOn color s := by
  obtain ⟨_, hcard, him⟩ := (mem_markedIn hc).mp hs
  apply card_image_iff.mp
  rw [him, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hcard]
  omega

private theorem markedIn_eq_erase (hc : c ∈ cells d m) (hs : s ∈ markedIn m color c)
    {x} (hx : x ∈ c) (hxs : x ∉ s) : s = c.erase x := by
  obtain ⟨hsub, hcard, _⟩ := (mem_markedIn hc).mp hs
  apply eq_of_subset_of_card_le (subset_erase.mpr ⟨hsub, hxs⟩)
  rw [card_erase_of_mem hx, (mem_pieces.mp hc).2, hcard]
  omega

private theorem card_markedIn_full (hc : c ∈ cells d m) (hfull : c.image color = univ) :
    (markedIn m color c).card = 1 := by
  obtain ⟨x, hx, he⟩ := mem_image.mp (show Fin.last d ∈ c.image color by simp [hfull])
  have hinj : Set.InjOn color c := card_image_iff.mp (by
    rw [hfull, card_univ, Fintype.card_fin, (mem_pieces.mp hc).2])
  apply card_eq_one.mpr
  refine ⟨c.erase x, ?_⟩
  ext s
  rw [mem_singleton]
  constructor
  · intro hs
    apply markedIn_eq_erase hc hs hx
    intro hxs
    have hi := mem_image_of_mem color hxs
    rw [((mem_markedIn hc).mp hs).2.2, he] at hi
    exact notMem_erase _ _ hi
  · rintro rfl
    refine (mem_markedIn hc).mpr ⟨erase_subset _ _, ?_, ?_⟩
    · rw [card_erase_of_mem hx, (mem_pieces.mp hc).2]; omega
    · ext i
      rw [mem_erase, mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨fun heq => (mem_erase.mp hy).1 (hinj (mem_erase.mp hy).2 hx (heq.trans he.symm)),
          mem_univ _⟩
      · rintro ⟨hne, hi⟩
        rw [← hfull] at hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
        exact ⟨y, mem_erase.mpr ⟨fun h => hne (h ▸ he), hy⟩, rfl⟩

private theorem card_markedIn_repeat (hc : c ∈ cells d m) (hfull : c.image color ≠ univ)
    (hs : s ∈ markedIn m color c) : (markedIn m color c).card = 2 := by
  obtain ⟨hsub, hcard, him⟩ := (mem_markedIn hc).mp hs
  have hone : (c \ s).card = 1 := by
    rw [card_sdiff_of_subset hsub, (mem_pieces.mp hc).2, hcard]; omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hone
  obtain ⟨hvc, hvs⟩ := mem_sdiff.mp (show v ∈ c \ s by simp [hv])
  have hc' : insert v s = c := by
    rw [← singleton_union, ← hv, sdiff_union_of_subset hsub]
  have hvlast : color v ≠ Fin.last d := by
    intro he
    apply hfull
    rw [← hc', image_insert, him, he, insert_erase (mem_univ _)]
  obtain ⟨w, hws, he⟩ := mem_image.mp (show color v ∈ s.image color by
    rw [him]; exact mem_erase.mpr ⟨hvlast, mem_univ _⟩)
  have hwc := hsub hws
  have hvw : v ≠ w := fun heq => hvs (heq ▸ hws)
  have hdup : c.erase w ∈ markedIn m color c := by
    refine (mem_markedIn hc).mpr ⟨erase_subset _ _, ?_, ?_⟩
    · rw [card_erase_of_mem hwc, (mem_pieces.mp hc).2]; omega
    · rw [← him]
      ext i
      simp only [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyc := (mem_erase.mp hy).2
        rw [← hc'] at hyc
        rcases mem_insert.mp hyc with rfl | hys
        · exact ⟨w, hws, he⟩
        · exact ⟨y, hys, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        by_cases hyw : y = w
        · subst y
          exact ⟨v, mem_erase.mpr ⟨hvw, hvc⟩, he.symm⟩
        · exact ⟨y, mem_erase.mpr ⟨hyw, hsub hy⟩, rfl⟩
  have hpair : markedIn m color c = {s, c.erase w} := by
    ext t
    rw [mem_insert, mem_singleton]
    constructor
    · intro ht
      by_cases hvt : v ∈ t
      · right
        exact markedIn_eq_erase hc ht hwc fun hwt =>
          hvw (markedIn_inj hc ht hvt hwt he.symm)
      · exact .inl ((markedIn_eq_erase hc ht hvc hvt).trans (markedIn_eq_erase hc hs hvc hvs).symm)
    · rintro (rfl | rfl)
      · exact hs
      · exact hdup
  rw [hpair, card_pair (show s ≠ c.erase w from fun heq => notMem_erase _ _ (heq ▸ hws))]

/-- A fully colored cell contributes one marked facet. Every other cell contributes
zero or two, depending on whether all the first `d` colors occur. -/
theorem card_markedIn (hc : c ∈ cells d m) (color : Coloring d) :
    (c.image color = univ ∧ (markedIn m color c).card = 1) ∨
    (c.image color ≠ univ ∧ ((markedIn m color c).card = 0 ∨ (markedIn m color c).card = 2)) := by
  by_cases hf : c.image color = univ
  · exact .inl ⟨hf, card_markedIn_full hc hf⟩
  refine .inr ⟨hf, ?_⟩
  rcases eq_empty_or_nonempty (markedIn m color c) with he | ⟨s, hs⟩
  · exact .inl (card_eq_zero.mpr he)
  · exact .inr (card_markedIn_repeat hc hf hs)

private theorem parity_filter {α : Type*} (t : Finset α) (f : α → ℕ) (P : α → Prop)
    [DecidablePred P] (h : ∀ x ∈ t, f x % 2 = if P x then 1 else 0) :
    (∑ x ∈ t, f x) % 2 = (t.filter P).card % 2 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha' : a ∉ t.filter P := fun he => ha (mem_filter.mp he).1
    have h₁ := h a (mem_insert_self _ _)
    have h₂ := ih fun x hx => h x (mem_insert_of_mem hx)
    rw [sum_insert ha, filter_insert]
    split_ifs at h₁ ⊢
    · rw [card_insert_of_notMem ha']; omega
    · omega

/-- Double counting cancels internal facets and cells with a repeated color. -/
theorem fullCells_mod_two (hd : 0 < d) (hm : 0 < m) (color : Coloring d) :
    (fullCells m color).card % 2 = (markedBoundary m color).card % 2 := by
  have hc := parity_filter (cells d m) (fun c => (markedIn m color c).card)
    (fun c => c.image color = univ) (by
      intro c h
      rcases card_markedIn h color with ⟨hf, he⟩ | ⟨hf, he⟩
      · rw [ite_eq_left hf, he]
      · rw [ite_eq_right hf]; omega)
  have hs := parity_filter (marked m color) (fun s => (incident m s).card) (Boundary m) (by
    intro s h
    rcases card_incident hd hm (mem_filter.mp h).1 with ⟨hb, he⟩ | ⟨hb, he⟩
    · rw [ite_eq_left hb, he]
    · rw [ite_eq_right hb, he])
  have hcount : (∑ c ∈ cells d m, (markedIn m color c).card) =
      ∑ s ∈ marked m color, (incident m s).card :=
    by
      simpa only [bipartiteAbove, bipartiteBelow, markedIn, incident] using
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := cells d m) (t := marked m color)
          (fun c s => s ⊆ c))
  exact hc.symm.trans ((congrArg (· % 2) hcount).trans hs)

end Optimlib.Kuhn
