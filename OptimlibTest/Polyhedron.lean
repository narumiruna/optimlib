/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Polyhedral descriptions, recession directions and elimination

The examples use mixed Euclidean systems on the real line and projections of
ordinary products. The projection of a half-strip has a one-sided kernel ray.
-/

set_option autoImplicit false

open Set

namespace Optimlib.Examples.Polyhedron

local notation "NoRows" => EuclideanSpace ℝ Empty
local notation "TwoRows" => EuclideanSpace ℝ (Fin 2)

/-- Neither inequality nor equality rows are required. Every direction is feasible. -/
theorem empty_rows :
    let A : ℝ →L[ℝ] NoRows := 0
    Mixed.polyhedron A 0 A 0 = univ ∧ IsPolyhedralSet (Mixed.polyhedron A 0 A 0) ∧
      recessionCone (Mixed.polyhedron A 0 A 0) = univ := by
  intro A
  have h : Mixed.polyhedron A 0 A 0 = univ := by
    ext x
    simp [Mixed.polyhedron, A]
  exact ⟨h, Mixed.isPolyhedralSet_polyhedron A 0 A 0,
    (Mixed.recessionCone_polyhedron ⟨0, le_rfl, rfl⟩).trans h⟩

/-- The two equality rows both fix `x = 1`; both homogeneous rows fix `v = 0`. -/
theorem repeated_equalities :
    let A := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 1] : TwoRows)
    let B : ℝ →L[ℝ] NoRows := 0
    let P := Mixed.polyhedron B 0 A !₂[1, 1]
    IsPolyhedralSet P ∧ P = {1} ∧ recessionCone P = {0} := by
  intro A B P
  have h : P = {1} := by
    ext x
    simp [P, Mixed.polyhedron, B, A, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.ext_iff, Fin.forall_fin_two]
  refine ⟨Mixed.isPolyhedralSet_polyhedron _ _ _ _, h, ?_⟩
  rw [Mixed.recessionCone_polyhedron (show P.Nonempty by rw [h]; exact singleton_nonempty _)]
  ext x
  simp [Mixed.polyhedron, B, A, ContinuousLinearMap.toSpanSingleton_apply]

/-- Opposite rows represent an interval, even if its endpoints are reversed. -/
theorem interval_rows (a b : ℝ) :
    let B := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, -1] : TwoRows)
    Mixed.polyhedron B !₂[b, -a] (0 : ℝ →L[ℝ] NoRows) 0 = Icc a b := by
  intro B
  ext x
  change ((∀ i, B x i ≤ (!₂[b, -a] : TwoRows) i) ∧ (0 : NoRows) = 0) ↔ a ≤ x ∧ x ≤ b
  simp [Fin.forall_fin_two, B, ContinuousLinearMap.toSpanSingleton_apply, and_comm]

/-- `x ≤ 0` and `x ≥ 1` are incompatible. Homogenization gives only zero,
whereas every direction preserves the empty set. -/
theorem contradictory_rows :
    let B := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, -1] : TwoRows)
    let A : ℝ →L[ℝ] NoRows := 0
    let P := Mixed.polyhedron B !₂[0, -1] A 0
    IsPolyhedralSet P ∧ P = ∅ ∧ recessionCone P = univ ∧
      Mixed.polyhedron B 0 A 0 = {0} ∧ recessionCone P ≠ Mixed.polyhedron B 0 A 0 := by
  intro B A P
  have hp : P = ∅ := (interval_rows 1 0).trans (Icc_eq_empty_of_lt zero_lt_one)
  have hr : recessionCone P = univ := by simp [hp, recessionCone]
  have hh : Mixed.polyhedron B 0 A 0 = {0} := by
    have hz : (!₂[0, -(0 : ℝ)] : TwoRows) = 0 := by ext i; fin_cases i <;> simp
    simpa only [hz, Icc_self] using interval_rows 0 0
  refine ⟨Mixed.isPolyhedralSet_polyhedron _ _ _ _, hp, hr, hh, ?_⟩
  rw [hr, hh]
  exact fun h => one_ne_zero (show (1 : ℝ) ∈ ({0} : Set ℝ) by rw [← h]; exact mem_univ _)

/-- A triangle with one row independent of the ordinate and two opposite bounds on it. -/
def triangle : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3}

/-- All three rows act on the ordinary product, not a product inner product space. -/
theorem triangle_polyhedral : IsPolyhedralSet triangle := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  convert (IsPolyhedralSet.halfSpace (-X) (-1)).inter
    ((IsPolyhedralSet.halfSpace (X - Y) 0).inter (IsPolyhedralSet.halfSpace Y 3)) using 1
  ext p
  change 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 3 ↔ -p.1 ≤ -1 ∧ p.1 - p.2 ≤ 0 ∧ p.2 ≤ 3
  rw [neg_le_neg_iff, sub_nonpos]

/-- The lower endpoint comes from the unchanged row. Comparing the other two
rows gives the upper endpoint. Both endpoints have feasible lifts. -/
theorem triangle_projection :
    Prod.fst '' triangle = Icc 1 3 ∧ IsPolyhedralSet (Icc (1 : ℝ) 3) := by
  have h : Prod.fst '' triangle = Icc 1 3 := by
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hxy, hy⟩, rfl⟩
      exact ⟨hx, hxy.trans hy⟩
    · rintro ⟨hl, hu⟩
      exact ⟨(x, x), ⟨hl, le_rfl, hu⟩, rfl⟩
  exact ⟨h, h ▸ triangle_polyhedral.fst⟩

/-- The projected interval admits a mixed description and its homogeneous system
has only the zero solution. -/
theorem projected_mixed_system :
    ∃ (κ τ : Type) (_ : Fintype κ) (_ : Fintype τ)
      (B : ℝ →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
      (A : ℝ →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ),
      Prod.fst '' triangle = Mixed.polyhedron B d A b ∧ Mixed.polyhedron B 0 A 0 = {0} := by
  obtain ⟨κ, τ, hk, ht, B, d, A, b, he⟩ :=
    isPolyhedralSet_iff_exists_polyhedron.mp triangle_polyhedral.fst
  refine ⟨κ, τ, hk, ht, B, d, A, b, he, ?_⟩
  have hn : (Mixed.polyhedron B d A b).Nonempty := by
    rw [← he, triangle_projection.1]
    exact ⟨1, le_rfl, by norm_num⟩
  rw [← Mixed.recessionCone_polyhedron hn, ← he, triangle_projection.1]
  exact (isBounded_iff_recessionCone_eq_singleton (C := Icc (1 : ℝ) 3)
    ⟨1, le_rfl, by norm_num⟩ isClosed_Icc (convex_Icc _ _)).mp isCompact_Icc.isBounded

/-- The vertical ray in the kernel does not contain its negative. Projection is
still polyhedral and closed; the lower bound on the ordinate needs no upper bound. -/
theorem one_sided_kernel :
    let C := Icc (1 : ℝ) 3 ×ˢ Ici (0 : ℝ)
    let L := ContinuousLinearMap.fst ℝ ℝ ℝ
    L '' C = Icc 1 3 ∧ IsPolyhedralSet (L '' C) ∧ IsClosed (L '' C) ∧
      ¬ (∀ d ∈ recessionCone C, L d = 0 → -d ∈ recessionCone C) := by
  intro C L
  have hpos : IsPolyhedralSet (Ici (0 : ℝ)) := by
    convert IsPolyhedralSet.halfSpace (-ContinuousLinearMap.id ℝ ℝ) 0 using 1
    ext x
    change 0 ≤ x ↔ -x ≤ 0
    rw [neg_nonpos]
  have hp := (triangle_projection.2.prod hpos).image L
  refine ⟨?_, hp, hp.isClosed, ?_⟩
  · exact fst_image_prod (Icc (1 : ℝ) 3) (nonempty_Ici (a := (0 : ℝ)))
  · intro hk
    have hd : (0, 1) ∈ recessionCone C := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ t ht
      change x + t * 0 ∈ Icc 1 3 ∧ 0 ≤ y + t * 1
      simpa using And.intro hx (add_nonneg hy ht)
    have h := hk _ hd rfl (1, 0) (by norm_num [C]) 1 zero_le_one
    norm_num [C] at h

/-- Restrict the graph of `x ↦ -2x` to the projected interval. Its second
projection has the two endpoints in reverse order. -/
theorem negative_linear_graph :
    let G := {p : ℝ × ℝ | -2 * p.1 = p.2}
    let D := G ∩ (Prod.fst ⁻¹' Icc 1 3)
    IsPolyhedralSet G ∧ Convex ℝ G ∧ IsPolyhedralSet (Prod.snd '' D) ∧
      Prod.snd '' D = Icc (-6) (-2) := by
  intro G D
  have hg : IsPolyhedralSet G := IsPolyhedralSet.graph ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hd : IsPolyhedralSet D := hg.inter
    (triangle_projection.2.preimage (ContinuousLinearMap.fst ℝ ℝ ℝ))
  refine ⟨hg, hg.convex, hd.snd, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hxy, hx⟩, rfl⟩
    change -2 * x = y at hxy
    change 1 ≤ x ∧ x ≤ 3 at hx
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    refine ⟨(-y / 2, y), ⟨?_, ?_⟩, rfl⟩
    · change -2 * (-y / 2) = y
      ring
    · change 1 ≤ -y / 2 ∧ -y / 2 ≤ 3
      constructor <;> linarith

/-- The graph theorem does not hold for arbitrary continuous maps. -/
theorem square_graph_not_polyhedral :
    ¬ IsPolyhedralSet {p : ℝ × ℝ | p.1 ^ 2 = p.2} := by
  intro h
  have hm := h.convex (x := (-1, 1)) (y := (1, 1)) (by norm_num) (by norm_num)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hm

end Optimlib.Examples.Polyhedron

#print axioms Optimlib.IsPolyhedralSet
#print axioms Optimlib.IsPolyhedralSet.of_forall
#print axioms Optimlib.IsPolyhedralSet.halfSpace
#print axioms Optimlib.IsPolyhedralSet.isClosed
#print axioms Optimlib.IsPolyhedralSet.convex
#print axioms Optimlib.IsPolyhedralSet.inter
#print axioms Optimlib.IsPolyhedralSet.iInter
#print axioms Optimlib.IsPolyhedralSet.preimage
#print axioms Optimlib.IsPolyhedralSet.prod
#print axioms Optimlib.IsPolyhedralSet.le
#print axioms Optimlib.IsPolyhedralSet.exists_le
#print axioms Optimlib.IsPolyhedralSet.eq
#print axioms Optimlib.Mixed.mem_polyhedron_iff_le
#print axioms Optimlib.Mixed.isPolyhedralSet_polyhedron
#print axioms Optimlib.isPolyhedralSet_iff_exists_polyhedron
#print axioms Optimlib.Mixed.recessionCone_polyhedron
#print axioms Optimlib.IsPolyhedralSet.exists_add_smul
#print axioms Optimlib.IsPolyhedralSet.snd
#print axioms Optimlib.IsPolyhedralSet.fst
#print axioms Optimlib.IsPolyhedralSet.graph
#print axioms Optimlib.IsPolyhedralSet.image
#print axioms Optimlib.Examples.Polyhedron.empty_rows
#print axioms Optimlib.Examples.Polyhedron.repeated_equalities
#print axioms Optimlib.Examples.Polyhedron.interval_rows
#print axioms Optimlib.Examples.Polyhedron.contradictory_rows
#print axioms Optimlib.Examples.Polyhedron.triangle
#print axioms Optimlib.Examples.Polyhedron.triangle_polyhedral
#print axioms Optimlib.Examples.Polyhedron.triangle_projection
#print axioms Optimlib.Examples.Polyhedron.projected_mixed_system
#print axioms Optimlib.Examples.Polyhedron.one_sided_kernel
#print axioms Optimlib.Examples.Polyhedron.negative_linear_graph
#print axioms Optimlib.Examples.Polyhedron.square_graph_not_polyhedral
