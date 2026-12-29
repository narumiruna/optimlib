/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.SpernerGrid

open Finset Kuhn

/-- The dimension-zero base case is an actual labeled point, not an empty cell. -/
theorem point_count :
    Sperner 4 (d := 0) (fun _ => 0) ∧ (fullCells 4 (d := 0) (fun _ => 0)).card = 1 := by
  constructor
  · intro x _
    change 0 < gap 4 x (Fin.last 0)
    rw [gap_last, show Fin.last 0 = 0 from rfl]
    omega
  · rw [fullCells_zero, card_singleton]

private theorem two_cells {d m : ℕ} {s c t : Finset (Vertex d)} (hd : 0 < d) (hm : 0 < m)
    (hne : c ≠ t) (hc : s ⊆ c) (ht : s ⊆ t) (hs : s ∈ facets d m)
    (h₁ : c ∈ cells d m) (h₂ : t ∈ cells d m) : incident m s = {c, t} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨h₁, hc⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨h₂, ht⟩))) ?_
  rw [card_pair hne]
  rcases card_incident hd hm hs with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

/-- Each interior point of this two-step interval has both neighboring edges. -/
theorem interval_middle :
    incident 2 ({![0, 1]} : Finset (Vertex 1)) =
      {{![0, 0], ![0, 1]}, {![0, 1], ![0, 2]}} := by
  apply two_cells (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals
    rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩

/-- The right endpoint has just one incident edge. -/
theorem interval_endpoint : (incident 2 ({![0, 2]} : Finset (Vertex 1))).card = 1 := by
  have hs : ({![0, 2]} : Finset (Vertex 1)) ∈ facets 1 2 := by
    rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩
  have hb : Boundary 2 ({![0, 2]} : Finset (Vertex 1)) := by unfold Boundary; decide
  exact ((card_incident (by decide) (by decide) hs).resolve_right (fun h => h.1 hb)).2

/-- The same diagonal admits both orders of the two increments. -/
theorem triangle_swap :
    incident 2 ({![0, 0, 1], ![0, 1, 2]} : Finset (Vertex 2)) =
      {{![0, 0, 1], ![0, 1, 1], ![0, 1, 2]}, {![0, 0, 1], ![0, 0, 2], ![0, 1, 2]}} := by
  apply two_cells (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals
    rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩

/-- Rotating the second coordinate step from the beginning to the end. -/
theorem triangle_rotation :
    incident 2 ({![0, 0, 1], ![0, 1, 1]} : Finset (Vertex 2)) =
      {{![0, 0, 0], ![0, 0, 1], ![0, 1, 1]}, {![0, 0, 1], ![0, 1, 1], ![0, 1, 2]}} := by
  apply two_cells (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals
    rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩

/-- Along the equal-coordinate wall only one intermediate point is legal.
Checking just the endpoints of the walk would give a spurious second triangle. -/
theorem equal_coordinate_wall :
    incident 2 ({![0, 0, 0], ![0, 1, 1]} : Finset (Vertex 2)) =
      {{![0, 0, 0], ![0, 0, 1], ![0, 1, 1]}} ∧ ¬ Valid 2 (d := 2) ![0, 1, 0] := by
  have hs : ({![0, 0, 0], ![0, 1, 1]} : Finset (Vertex 2)) ∈ facets 2 2 := by
    rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩
  have hb : Boundary 2 ({![0, 0, 0], ![0, 1, 1]} : Finset (Vertex 2)) := ⟨1, by decide⟩
  have he := ((card_incident (by decide) (by decide) hs).resolve_right (fun h => h.1 hb)).2
  refine ⟨?_, by unfold Valid; decide⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [he, card_singleton])
  rw [singleton_subset_iff, incident, mem_filter, mem_pieces]
  exact ⟨⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩, by decide⟩

/-- A zero scale collapses the interval. The remaining grid point is a facet but
belongs to no edge. -/
theorem zero_mesh : ({![0, 0]} : Finset (Vertex 1)) ∈ facets 1 0 ∧ cells 1 0 = ∅ := by
  constructor
  · rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩
  · apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨v, σ, _, hv, hw⟩ := mem_cells_iff.mp hs
    have hz (k i) : v k i = 0 := by
      obtain ⟨h0, hmono, hlast⟩ := valid_iff.mp (hv k)
      have := hmono (Fin.zero_le i)
      have := hmono (Fin.le_last i)
      omega
    have h := hw 0 (σ 0).succ
    rw [hz, hz, ite_eq_left rfl] at h
    omega

/-- Three changes of color on the interval, not just an existence witness. -/
theorem alternating_interval :
    let label : Coloring 1 := fun x => if x 1 = 0 ∨ x 1 = 2 then 1 else 0
    Odd (fullCells 3 label).card ∧ 3 ≤ (fullCells 3 label).card := by
  intro label
  have hc : Sperner 3 label := by
    intro x hx
    have h0 := hx.1
    have h1 := hx.2 0
    have he0 : gap 3 x 0 = x 1 - x 0 := gap_castSucc 3 x (0 : Fin 1)
    have he1 : gap 3 x 1 = x 0 + 3 - x 1 := gap_last 3 x
    unfold label
    split <;> omega
  refine ⟨odd_fullCells (by decide) hc, ?_⟩
  let t : Finset (Finset (Vertex 1)) :=
    {{![0, 0], ![0, 1]}, {![0, 1], ![0, 2]}, {![0, 2], ![0, 3]}}
  have hsub : t ⊆ fullCells 3 label := by
    simp only [t, insert_subset_iff, singleton_subset_iff, fullCells, mem_filter, cells, mem_pieces]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    all_goals first | (unfold Valid; decide) | (unfold Near; decide) | (unfold label; decide) | decide
  exact le_trans (show 3 ≤ t.card by unfold t; decide) (card_le_card hsub)

/-- A legal two-dimensional rule: use the first strictly positive difference. -/
def triangleColor (x : Vertex 2) : Fin 3 :=
  if x 1 = 0 then (if x 2 = 0 then 2 else 1) else 0

/-- Arbitrarily fine triangular grids have odd parity for this rule. -/
theorem triangle_odd {m : ℕ} (hm : 0 < m) : Odd (fullCells m triangleColor).card := by
  apply odd_fullCells hm
  intro x hx
  have h0 := hx.1
  have h1 := hx.2 0
  have h2 := hx.2 1
  have he0 : gap m x 0 = x 1 - x 0 := gap_castSucc m x (0 : Fin 2)
  have he1 : gap m x 1 = x 2 - x 1 := gap_castSucc m x (1 : Fin 2)
  have he2 : gap m x 2 = x 0 + m - x 2 := gap_last m x
  unfold triangleColor
  split_ifs <;> omega

/-- The labels 1, 0, 0 give two marked edges but not a fully labeled triangle. -/
theorem repeated_color :
    (markedIn 2 triangleColor {![0, 0, 1], ![0, 1, 1], ![0, 1, 2]}).card = 2 := by
  have hc : ({![0, 0, 1], ![0, 1, 1], ![0, 1, 2]} : Finset (Vertex 2)) ∈ cells 2 2 := by
    rw [mem_pieces]
    exact ⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩
  have he := card_markedIn hc triangleColor
  have hnf : ({![0, 0, 1], ![0, 1, 1], ![0, 1, 2]} : Finset (Vertex 2)).image triangleColor ≠
      univ := by decide
  have hp : 0 < (markedIn 2 triangleColor {![0, 0, 1], ![0, 1, 1], ![0, 1, 2]}).card := by
    apply card_pos.mpr
    refine ⟨{![0, 0, 1], ![0, 1, 1]}, ?_⟩
    rw [markedIn, mem_filter, marked, mem_filter, mem_pieces]
    exact ⟨⟨⟨⟨by unfold Valid; decide, by unfold Near; decide⟩, by decide⟩, by decide⟩, by decide⟩
  exact (he.resolve_left (fun h => hnf h.1)).2.resolve_left hp.ne'

/-- Dropping the positive-coordinate condition permits a constant label and no full cell. -/
theorem bad_constant : ¬ Sperner 2 (d := 1) (fun _ => 0) ∧
    fullCells 2 (d := 1) (fun _ => 0) = ∅ := by
  constructor
  · intro h
    exact (show ¬ 0 < gap 2 (d := 1) ![0, 0] 0 by decide)
      (h ![0, 0] (by unfold Valid; decide))
  · apply eq_empty_of_forall_notMem
    intro c hc
    have he := (mem_filter.mp hc).2
    obtain ⟨x, _, hx⟩ := mem_image.mp (he.symm ▸ mem_univ 1)
    exact (show (0 : Fin 2) ≠ 1 by decide) hx

/-- The real simplex interface produces a positive first coordinate within one
mesh step of the endpoint where that coordinate vanishes. -/
theorem interval_cluster {m : ℕ} (hm : 0 < m) :
    ∃ x ∈ probabilitySimplex (Fin 2), 0 < x 0 ∧ x 0 ≤ 1 / (m : ℝ) := by
  let label : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun x => if 0 < x 0 then 0 else 1
  have hc : ∀ x ∈ probabilitySimplex (Fin 2), 0 < x (label x) := by
    intro x hx
    have hsum := hx.2
    rw [Fin.sum_univ_two] at hsum
    unfold label
    by_cases hp : 0 < x 0
    · rw [ite_eq_left hp]; exact hp
    · rw [ite_eq_right hp]; linarith
  obtain ⟨v, hv, he, hdist⟩ := exists_sperner_cluster (d := 1) hm label hc
  have hz : v 1 0 = 0 := by
    have h1 := he 1
    unfold label at h1
    split at h1
    · contradiction
    · exact le_antisymm (le_of_not_gt (by assumption)) ((hv 1).1 0)
  refine ⟨v 0, hv 0, ?_, ?_⟩
  · simpa only [he] using hc _ (hv 0)
  · simpa only [hz, sub_zero] using (abs_le.mp (hdist 0 1 0)).2

end Optimlib.Examples.SpernerGrid

#print axioms Optimlib.Kuhn.Vertex
#print axioms Optimlib.Kuhn.gap
#print axioms Optimlib.Kuhn.Valid
#print axioms Optimlib.Kuhn.gap_castSucc
#print axioms Optimlib.Kuhn.gap_last
#print axioms Optimlib.Kuhn.valid_iff
#print axioms Optimlib.Kuhn.sum_gap
#print axioms Optimlib.Kuhn.Near
#print axioms Optimlib.Kuhn.Near.symm
#print axioms Optimlib.Kuhn.Near.ordered
#print axioms Optimlib.Kuhn.Near.gap_sub_le
#print axioms Optimlib.Kuhn.Piece
#print axioms Optimlib.Kuhn.Piece.mono
#print axioms Optimlib.Kuhn.pieces
#print axioms Optimlib.Kuhn.cells
#print axioms Optimlib.Kuhn.facets
#print axioms Optimlib.Kuhn.Boundary
#print axioms Optimlib.Kuhn.mem_pieces
#print axioms Optimlib.Kuhn.bit
#print axioms Optimlib.Kuhn.step
#print axioms Optimlib.Kuhn.chart
#print axioms Optimlib.Kuhn.mem_chart
#print axioms Optimlib.Kuhn.chart_self
#print axioms Optimlib.Kuhn.chart_ne_univ
#print axioms Optimlib.Kuhn.chart_step
#print axioms Optimlib.Kuhn.Near.step_chart
#print axioms Optimlib.Kuhn.near_step_iff
#print axioms Optimlib.Kuhn.gap_step
#print axioms Optimlib.Kuhn.Allowed
#print axioms Optimlib.Kuhn.Valid.step_iff
#print axioms Optimlib.Kuhn.rank
#print axioms Optimlib.Kuhn.rank_lt
#print axioms Optimlib.Kuhn.Piece.recover
#print axioms Optimlib.Kuhn.Piece.nested
#print axioms Optimlib.Kuhn.Piece.chart_subset
#print axioms Optimlib.Kuhn.Piece.rank_inj
#print axioms Optimlib.Kuhn.ranks_of_mem_cells
#print axioms Optimlib.Kuhn.Walk
#print axioms Optimlib.Kuhn.Walk.value
#print axioms Optimlib.Kuhn.mem_cells_iff
#print axioms Optimlib.Kuhn.rotate_ne
#print axioms Optimlib.Kuhn.not_boundary_of_mem_cells
#print axioms Optimlib.Kuhn.incident
#print axioms Optimlib.Kuhn.Opening
#print axioms Optimlib.Kuhn.Opening.swap
#print axioms Optimlib.Kuhn.exists_opening
#print axioms Optimlib.Kuhn.Increment
#print axioms Optimlib.Kuhn.Opening.swap_interior
#print axioms Optimlib.Kuhn.Opening.rotate_endpoint
#print axioms Optimlib.Kuhn.Opening.mem_incident_iff
#print axioms Optimlib.Kuhn.card_incident
#print axioms Optimlib.Kuhn.Coloring
#print axioms Optimlib.Kuhn.Sperner
#print axioms Optimlib.Kuhn.fullCells
#print axioms Optimlib.Kuhn.marked
#print axioms Optimlib.Kuhn.markedIn
#print axioms Optimlib.Kuhn.markedBoundary
#print axioms Optimlib.Kuhn.card_markedIn
#print axioms Optimlib.Kuhn.fullCells_mod_two
#print axioms Optimlib.Kuhn.lift
#print axioms Optimlib.Kuhn.lift_castSucc
#print axioms Optimlib.Kuhn.lift_last
#print axioms Optimlib.Kuhn.lift_zero
#print axioms Optimlib.Kuhn.lift_injective
#print axioms Optimlib.Kuhn.gap_lift
#print axioms Optimlib.Kuhn.valid_lift_iff
#print axioms Optimlib.Kuhn.piece_lift_iff
#print axioms Optimlib.Kuhn.lower
#print axioms Optimlib.Kuhn.Sperner.lower_color
#print axioms Optimlib.Kuhn.Sperner.lower
#print axioms Optimlib.Kuhn.Sperner.last_of_markedBoundary
#print axioms Optimlib.Kuhn.Sperner.markedBoundary_eq
#print axioms Optimlib.Kuhn.Sperner.card_markedBoundary
#print axioms Optimlib.Kuhn.fullCells_zero
#print axioms Optimlib.Kuhn.odd_fullCells
#print axioms Optimlib.Kuhn.barycentric
#print axioms Optimlib.Kuhn.Valid.barycentric_mem
#print axioms Optimlib.Kuhn.Near.barycentric_sub_le
#print axioms Optimlib.exists_sperner_cluster
#print axioms Optimlib.Examples.SpernerGrid.point_count
#print axioms Optimlib.Examples.SpernerGrid.interval_middle
#print axioms Optimlib.Examples.SpernerGrid.interval_endpoint
#print axioms Optimlib.Examples.SpernerGrid.triangle_swap
#print axioms Optimlib.Examples.SpernerGrid.triangle_rotation
#print axioms Optimlib.Examples.SpernerGrid.equal_coordinate_wall
#print axioms Optimlib.Examples.SpernerGrid.zero_mesh
#print axioms Optimlib.Examples.SpernerGrid.alternating_interval
#print axioms Optimlib.Examples.SpernerGrid.triangleColor
#print axioms Optimlib.Examples.SpernerGrid.triangle_odd
#print axioms Optimlib.Examples.SpernerGrid.repeated_color
#print axioms Optimlib.Examples.SpernerGrid.bad_constant
#print axioms Optimlib.Examples.SpernerGrid.interval_cluster
