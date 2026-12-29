/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.KuhnChain

/-!
# Adjacency in the ordered Kuhn grid

In cyclic coordinates a facet misses one rank. The surrounding increment sets differ
by a pair of steps. There are just two orders for the pair. Swapping a step with the
origin moves it from one end of the ordinary walk to the other. An order fails exactly
when it would cross the boundary of the ordered simplex.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.Kuhn

open Finset

variable {d m : ℕ} {p q : Vertex d} {s c : Finset (Vertex d)}
  {A : Finset (Fin (d + 1))} {i j : Fin (d + 1)}

/-- The cells incident to a face. -/
noncomputable def incident (m : ℕ) (s : Finset (Vertex d)) :=
  (cells d m).filter fun c => s ⊆ c

/-- A two-step gap in a chain, including the wrap from the last vertex to the first. -/
structure Opening (s : Finset (Vertex d)) (p : Vertex d) (A : Finset (Fin (d + 1)))
    (i j : Fin (d + 1)) : Prop where
  ne : i ≠ j
  left : i ∉ A
  right : j ∉ A
  lower : ∃ q ∈ s, chart p q = A
  upper : insert i (insert j A) = univ ∨ ∃ q ∈ s, chart p q = insert i (insert j A)
  separated : ∀ q ∈ s, chart p q ⊆ A ∨ insert i (insert j A) ⊆ chart p q

theorem Opening.swap (h : Opening s p A i j) : Opening s p A j i := by
  refine ⟨h.ne.symm, h.right, h.left, h.lower, ?_, ?_⟩
  · rw [insert_comm]; exact h.upper
  · rw [insert_comm]; exact h.separated

/-- Every facet has a unique missing rank, bracketed by a two-step gap. -/
theorem exists_opening (hs : s ∈ facets d m) (hp : p ∈ s) :
    ∃ A i j, Opening s p A i j := by
  obtain ⟨h, hc⟩ := mem_pieces.mp hs
  have sub : s.image (rank p) ⊆ range (d + 1) :=
    image_subset_iff.mpr fun q _ => mem_range.mpr (rank_lt p q)
  have hmiss : (range (d + 1) \ s.image (rank p)).card = 1 := by
    rw [card_sdiff_of_subset sub, card_range, card_image_iff.mpr (h.rank_inj hp), hc]
    omega
  obtain ⟨k, hk⟩ := card_eq_one.mp hmiss
  obtain ⟨hklt, hknot⟩ := mem_sdiff.mp (show k ∈ range (d + 1) \ s.image (rank p) by simp [hk])
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hknot (mem_image.mpr ⟨p, hp, by simp [rank]⟩)
  have hkd := mem_range.mp hklt
  have he {n} (hn : n < d + 1) (hne : n ≠ k) : ∃ q ∈ s, rank p q = n := by
    rw [← mem_image]
    by_contra hbad
    exact hne (mem_singleton.mp (hk ▸ mem_sdiff.mpr ⟨mem_range.mpr hn, hbad⟩))
  obtain ⟨a, ha, hra⟩ := he (n := k - 1) (by omega) (by omega)
  let L := chart p a
  have hL : L.card = k - 1 := hra
  have hb : ∃ U : Finset (Fin (d + 1)), U.card = k + 1 ∧ L ⊆ U ∧
      (U = univ ∨ ∃ b ∈ s, chart p b = U) := by
    by_cases htop : k = d
    · exact ⟨univ, by rw [card_univ, Fintype.card_fin, htop], subset_univ _, .inl rfl⟩
    · obtain ⟨b, hb, hrb⟩ := he (n := k + 1) (by omega) (by omega)
      exact ⟨chart p b, hrb, h.chart_subset hp ha hb (by omega), .inr ⟨b, hb, rfl⟩⟩
  obtain ⟨U, hU, hlu, hu⟩ := hb
  have htwo : (U \ L).card = 2 := by rw [card_sdiff_of_subset hlu, hU, hL]; omega
  obtain ⟨i, j, hij, heq⟩ := card_eq_two.mp htwo
  have hi := (mem_sdiff.mp (show i ∈ U \ L by simp [heq])).2
  have hj := (mem_sdiff.mp (show j ∈ U \ L by simp [heq])).2
  have heU : insert i (insert j L) = U := by
    rw [← singleton_union j L, ← insert_union, ← heq, sdiff_union_of_subset hlu]
  refine ⟨L, i, j, hij, hi, hj, ⟨a, ha, rfl⟩, by rw [heU]; exact hu, ?_⟩
  intro x hx
  have hxne : rank p x ≠ k := fun he => hknot (mem_image.mpr ⟨x, hx, he⟩)
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact .inl (h.chart_subset hp hx ha (by omega))
  · right
    rw [heU]
    rcases hu with rfl | ⟨b, hb, rfl⟩
    · rw [card_univ, Fintype.card_fin] at hU
      have := rank_lt p x
      omega
    · change rank p b = k + 1 at hU
      exact h.chart_subset hp hb hx (by omega)

/-- A single ordinary coordinate increment between two ordered vertices. -/
def Increment (x : Vertex d) (i : Fin (d + 1)) (y : Vertex d) : Prop :=
  ∀ k, y k = x k + if k = i then 1 else 0

private theorem increment_insert (p : Vertex d) (hi : i ≠ 0) (ha : i ∉ A) :
    Increment (step p A) i (step p (insert i A)) := by
  intro k
  by_cases hk : k = i
  · subst k
    simp only [step, bit, mem_insert, hi.symm, false_or, true_or, ite_true, ite_eq_right ha]
    omega
  · simp [step, bit, hi.symm, hk]

namespace Opening

private theorem ends (h : Opening s p A i j) (hs : Piece m s) (hp : p ∈ s) :
    step p A ∈ s ∧ step p (insert i (insert j A)) ∈ s := by
  constructor
  · obtain ⟨x, hx, he⟩ := h.lower
    rw [← he, hs.recover hp hx]
    exact hx
  · rcases h.upper with he | ⟨x, hx, he⟩
    · have htop : step p univ = p := by funext k; simp [step, bit]
      rw [he, htop]
      exact hp
    · rw [← he, hs.recover hp hx]
      exact hx

/-- Deleting an interior vertex leaves a choice between the orders `i,j` and
`j,i` of the adjacent increments. The two intermediate points are exactly the
candidates in `Opening.mem_incident_iff`, before testing legality. -/
theorem swap_interior (h : Opening s p A i j) (hs : Piece m s) (hp : p ∈ s)
    (hi : i ≠ 0) (hj : j ≠ 0) :
    ∃ x ∈ s, ∃ y ∈ s,
      Increment x i (step p (insert i A)) ∧ Increment (step p (insert i A)) j y ∧
      Increment x j (step p (insert j A)) ∧ Increment (step p (insert j A)) i y := by
  obtain ⟨hl, hu⟩ := h.ends hs hp
  refine ⟨_, hl, _, hu, increment_insert p hi h.left, ?_, increment_insert p hj h.right, ?_⟩
  · rw [insert_comm i j]
    exact increment_insert p hj (by simp [h.ne.symm, h.right])
  · exact increment_insert p hi (by simp [h.ne, h.left])

/-- When a step crosses the origin, it moves from the beginning to the end of
the walk. One candidate precedes the least remaining point by a `j`-step; the
other follows the greatest remaining point by that same step. -/
theorem rotate_endpoint (h : Opening s p A 0 j) (hs : Piece m s) (hp : p ∈ s) :
    ∃ x ∈ s, ∃ y ∈ s, (∀ q ∈ s, x ≤ q ∧ q ≤ y) ∧
      Increment (step p (insert 0 A)) j x ∧ Increment y j (step p (insert j A)) := by
  obtain ⟨hl, hu⟩ := h.ends hs hp
  refine ⟨_, hu, _, hl, ?_, ?_, increment_insert p h.ne.symm h.right⟩
  · intro q hq
    have hsep := h.separated q hq
    rw [← hs.recover hp hq]
    have mono {B C : Finset (Fin (d + 1))} (he : B ⊆ C) (k) : bit B k ≤ bit C k := by
      by_cases hk : k ∈ B
      · simp [bit, hk, he hk]
      · simp only [bit, ite_eq_right hk]; split <;> omega
    have bounds (B : Finset (Fin (d + 1))) (k) : 0 ≤ bit B k ∧ bit B k ≤ 1 := by
      unfold bit; split <;> omega
    have h0 : bit A 0 = 0 := ite_eq_right h.left
    have h1 : bit (insert 0 (insert j A)) 0 = 1 := ite_eq_left (mem_insert_self _ _)
    suffices ∀ k, step p (insert 0 (insert j A)) k ≤ step p (chart p q) k ∧
        step p (chart p q) k ≤ step p A k from ⟨fun k => (this k).1, fun k => (this k).2⟩
    intro k
    simp only [step, h0, h1]
    have := bounds (chart p q) 0
    have := bounds (chart p q) k
    have := bounds (insert 0 (insert j A)) k
    have := bounds A k
    rcases hsep with hle | hle
    · have hq0 := mono hle 0
      rw [h0] at hq0
      have := mono hle k
      omega
    · have hq0 := mono hle 0
      rw [h1] at hq0
      have := mono hle k
      omega
  · rw [insert_comm 0 j]
    exact increment_insert p h.ne.symm (by simp [h.ne.symm, h.right])

private theorem proper (h : Opening s p A i j) : insert i A ≠ univ := by
  have : j ∉ insert i A := by simp [h.ne.symm, h.right]
  exact fun he => this (he.symm ▸ mem_univ _)

private theorem new_vertex (h : Opening s p A i j) : step p (insert i A) ∉ s := by
  intro hx
  have hsep := h.separated _ hx
  rw [chart_step p h.proper] at hsep
  rcases hsep with hsub | hsub
  · exact h.left (hsub (mem_insert_self _ _))
  · have hj := hsub (mem_insert_of_mem (mem_insert_self j A))
    simp [h.ne.symm, h.right] at hj

private theorem distinct (h : Opening s p A i j) :
    insert (step p (insert i A)) s ≠ insert (step p (insert j A)) s := by
  intro eq
  have he := congrArg (chart p) ((insert_inj h.new_vertex).mp eq)
  rw [chart_step p h.proper, chart_step p h.swap.proper] at he
  exact h.ne ((insert_inj h.left).mp he)

private theorem permitted (h : Opening s p A i j) (hs : s ∈ facets d m) (hp : p ∈ s)
    (ha : Allowed m p (insert i A)) : insert (step p (insert i A)) s ∈ incident m s := by
  obtain ⟨hface, hcard⟩ := mem_pieces.mp hs
  have hnew := (hface.valid p hp).step_iff.mpr ha
  have hnear (x) (hx : x ∈ s) : Near x (step p (insert i A)) := by
    rw [← hface.recover hp hx, near_step_iff]
    rcases h.separated x hx with he | he
    · exact .inl (he.trans (subset_insert _ _))
    · exact .inr ((insert_subset_insert _ (subset_insert _ _)).trans he)
  refine mem_filter.mpr ⟨mem_pieces.mpr ⟨⟨?_, ?_⟩, ?_⟩, subset_insert _ _⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hxs
    · exact hnew
    · exact hface.valid _ hxs
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hxs <;> rcases mem_insert.mp hy with rfl | hys
    · exact (near_step_iff _).mpr (.inl (Subset.refl _))
    · exact (hnear _ hys).symm
    · exact hnear _ hxs
    · exact hface.near _ hxs _ hys
  · rw [card_insert_of_notMem h.new_vertex, hcard]

private theorem missing_step (h : Opening s p A i j) (hp : p ∈ s) (hc : c ∈ incident m s) :
    ∃ x ∈ c, chart p x = insert i A ∨ chart p x = insert j A := by
  obtain ⟨hc, hsc⟩ := mem_filter.mp hc
  have hpiece := (mem_pieces.mp hc).1
  have hu : (insert i (insert j A)).card = A.card + 2 := by
    rw [card_insert_of_notMem (by simp [h.ne, h.left]), card_insert_of_notMem h.right]
  have hk : A.card + 1 < d + 1 := by
    have hle := card_le_univ (insert i (insert j A))
    rw [hu, Fintype.card_fin] at hle
    omega
  obtain ⟨x, hx, hr⟩ := mem_image.mp (show A.card + 1 ∈ c.image (rank p) by
    rw [ranks_of_mem_cells hc (hsc hp)]; exact mem_range.mpr hk)
  obtain ⟨a, ha, he⟩ := h.lower
  have hsub : A ⊆ chart p x := by
    rw [← he]
    exact hpiece.chart_subset (hsc hp) (hsc ha) hx (by rw [hr, rank, he]; omega)
  have hsup : chart p x ⊆ insert i (insert j A) := by
    rcases h.upper with htop | ⟨b, hb, hb'⟩
    · rw [htop]; exact subset_univ _
    · rw [← hb']
      exact hpiece.chart_subset (hsc hp) hx (hsc hb) (by rw [hr, rank, hb', hu]; omega)
  have hone : (chart p x \ A).card = 1 := by
    rw [card_sdiff_of_subset hsub, ← rank, hr]; omega
  obtain ⟨k, heq⟩ := card_eq_one.mp hone
  have hmem := mem_sdiff.mp (show k ∈ chart p x \ A by simp [heq])
  have hor : k = i ∨ k = j := by simpa [hmem.2] using hsup hmem.1
  have he' := sdiff_union_of_subset hsub
  rw [heq, singleton_union] at he'
  refine ⟨x, hx, ?_⟩
  rcases hor with rfl | rfl
  · exact .inl he'.symm
  · exact .inr he'.symm

/-- Exactly the two possible intermediate vertices, tested for legality. In cyclic
coordinates this covers both adjacent transpositions and endpoint rotations. -/
theorem mem_incident_iff (h : Opening s p A i j) (hs : s ∈ facets d m) (hp : p ∈ s) :
    c ∈ incident m s ↔
      (Allowed m p (insert i A) ∧ c = insert (step p (insert i A)) s) ∨
      (Allowed m p (insert j A) ∧ c = insert (step p (insert j A)) s) := by
  constructor
  · intro hc
    obtain ⟨x, hx, he⟩ := h.missing_step hp hc
    obtain ⟨hc, hsub⟩ := mem_filter.mp hc
    obtain ⟨hcell, hcard⟩ := mem_pieces.mp hc
    have aux {u v} (h' : Opening s p A u v) (he' : chart p x = insert u A) :
        Allowed m p (insert u A) ∧ c = insert (step p (insert u A)) s := by
      have hstep := hcell.recover (hsub hp) hx
      rw [he'] at hstep
      refine ⟨(hcell.valid p (hsub hp)).step_iff.mp (hstep.symm ▸ hcell.valid x hx), ?_⟩
      symm
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hstep.symm ▸ hx, hsub⟩)
      rw [card_insert_of_notMem h'.new_vertex, (mem_pieces.mp hs).2, hcard]
    exact he.imp (aux h) (aux h.swap)
  · rintro (⟨ha, rfl⟩ | ⟨ha, rfl⟩)
    · exact h.permitted hs hp ha
    · exact h.swap.permitted hs hp ha

private theorem blocked (h : Opening s p A i j) (hs : Piece m s) (hp : p ∈ s)
    (hbad : ¬ Allowed m p (insert i A)) :
    gap m p i = 0 ∧ finRotate _ i = j ∧ Boundary m s := by
  have ok (q) (hq : q ∈ s) : Allowed m p (chart p q) :=
    (hs.valid _ hp).step_iff.mp (by rw [hs.recover hp hq]; exact hs.valid _ hq)
  have hlo : Allowed m p A := by
    obtain ⟨q, hq, rfl⟩ := h.lower
    exact ok q hq
  have hhi : Allowed m p (insert i (insert j A)) := by
    rcases h.upper with he | ⟨q, hq, he⟩
    · rw [he]; exact fun _ _ _ => mem_univ _
    · rw [← he]; exact ok q hq
  unfold Allowed at hbad
  push Not at hbad
  obtain ⟨k, hk, hin, hout⟩ := hbad
  have hki : k = i := (mem_insert.mp hin).resolve_right
    (fun hka => hout (mem_insert_of_mem (hlo k hk hka)))
  subst k
  have hj : finRotate _ i = j := by
    have hb := hhi i hk (mem_insert_self _ _)
    rw [insert_comm] at hb
    exact (mem_insert.mp hb).resolve_right hout
  refine ⟨hk, hj, i, fun q hq => ?_⟩
  rw [← hs.recover hp hq, gap_step, hk, hj]
  rcases h.separated q hq with hl | hu
  · have hni : i ∉ chart p q := fun hi => h.left (hl hi)
    have hnj : j ∉ chart p q := fun hj => h.right (hl hj)
    simp [bit, hni, hnj]
  · have hi := hu (mem_insert_self i _)
    have hj := hu (mem_insert_of_mem (mem_insert_self j _))
    simp [bit, hi, hj]

private theorem one_allowed (h : Opening s p A i j) (hm : 0 < m) (hs : Piece m s)
    (hp : p ∈ s) : Allowed m p (insert i A) ∨ Allowed m p (insert j A) := by
  by_contra! hn
  obtain ⟨hi, hi', _⟩ := h.blocked hs hp hn.1
  obtain ⟨hj, hj', _⟩ := h.swap.blocked hs hp hn.2
  rw [gap, hi'] at hi
  rw [gap, hj'] at hj
  by_cases hlast : i = Fin.last d
  · rw [ite_eq_left hlast] at hi
    split at hj <;> omega
  by_cases hlast' : j = Fin.last d
  · rw [ite_eq_right hlast] at hi
    rw [ite_eq_left hlast'] at hj
    omega
  have h1 := coe_finRotate_of_ne_last hlast
  have h2 := coe_finRotate_of_ne_last hlast'
  rw [hi'] at h1
  rw [hj'] at h2
  omega

private theorem breaks_tie (h : Opening s p A i j) (hd : 0 < d) (hs : s ∈ facets d m)
    (hp : p ∈ s) (ha : Allowed m p (insert i A)) {k}
    (hk : ∀ q ∈ s, gap m q k = 0) : finRotate _ k = i := by
  obtain ⟨hc, _⟩ := mem_filter.mp (h.permitted hs hp ha)
  have hz : gap m (step p (insert i A)) k ≠ 0 := by
    intro he
    apply not_boundary_of_mem_cells hd hc
    refine ⟨k, fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hxs
    · exact he
    · exact hk _ hxs
  have hpos := ((mem_pieces.mp hc).1.valid _ (mem_insert_self _ _)).2 k
  obtain ⟨a, ha, he⟩ := h.lower
  have hlow := hk a ha
  rw [← (mem_pieces.mp hs).1.recover hp ha, he, gap_step, hk p hp] at hlow
  rw [gap_step, hk p hp] at hz hpos
  by_contra hn
  have hsame : bit (insert i A) (finRotate _ k) = bit A (finRotate _ k) := by
    simp only [bit, mem_insert, hn, false_or]
  have hle : bit A k ≤ bit (insert i A) k := by
    by_cases hk' : k ∈ A
    · simp [bit, hk']
    · simp only [bit, ite_eq_right hk']; split <;> omega
  omega

private theorem singleton (h : Opening s p A i j) (hs : s ∈ facets d m) (hp : p ∈ s)
    (hi : Allowed m p (insert i A)) (hj : ¬ Allowed m p (insert j A)) :
    (incident m s).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨insert (step p (insert i A)) s, ?_⟩
  ext c
  rw [h.mem_incident_iff hs hp]
  simp [hi, hj]

end Opening

/-- A positive-scale facet belongs to one cell exactly on the boundary, and to two
cells otherwise. The positive-dimension hypothesis excludes the empty face. -/
theorem card_incident (hd : 0 < d) (hm : 0 < m) (hs : s ∈ facets d m) :
    (Boundary m s ∧ (incident m s).card = 1) ∨
    (¬ Boundary m s ∧ (incident m s).card = 2) := by
  have hface := (mem_pieces.mp hs).1
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < s.card by rw [(mem_pieces.mp hs).2]; exact hd)
  obtain ⟨A, i, j, h⟩ := exists_opening hs hp
  by_cases hi : Allowed m p (insert i A)
  · by_cases hj : Allowed m p (insert j A)
    · right
      constructor
      · rintro ⟨k, hk⟩
        exact h.ne ((h.breaks_tie hd hs hp hi hk).symm.trans (h.swap.breaks_tie hd hs hp hj hk))
      · have he : incident m s = {insert (step p (insert i A)) s, insert (step p (insert j A)) s} := by
          ext c
          rw [h.mem_incident_iff hs hp]
          simp [hi, hj]
        rw [he, card_pair h.distinct]
    · exact .inl ⟨(h.swap.blocked hface hp hj).2.2, h.singleton hs hp hi hj⟩
  · have hj := (h.one_allowed hm hface hp).resolve_left hi
    exact .inl ⟨(h.blocked hface hp hi).2.2, h.swap.singleton hs hp hj hi⟩

end Optimlib.Kuhn
