/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push

/-!
# Integer vertices and local coordinates of the Kuhn triangulation

Coordinate zero is a fixed origin. A simplex is a chain in one unit cube. To describe
its vertices relative to *any* of them, also allow a step at zero: this subtracts one
from all the other coordinates. Thus moving the first step to the end of a chain
requires no special convention at an endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.Kuhn

open Finset

/-- Integer coordinates, including the fixed origin at index zero. -/
abbrev Vertex (d : ℕ) := Fin (d + 1) → ℤ

variable {d m : ℕ} {x p q : Vertex d} {s t : Finset (Vertex d)}

/-- The successive differences, including the last difference from the right endpoint. -/
def gap (m : ℕ) (x : Vertex d) (i : Fin (d + 1)) : ℤ :=
  x (finRotate _ i) + (if i = Fin.last d then (m : ℤ) else 0) - x i

/-- The ordered simplex on the integer grid. -/
def Valid (m : ℕ) (x : Vertex d) : Prop := x 0 = 0 ∧ ∀ i, 0 ≤ gap m x i

theorem gap_castSucc (m : ℕ) (x : Vertex d) (i : Fin d) :
    gap m x i.castSucc = x i.succ - x i.castSucc := by
  have h : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [gap, h, ite_eq_right (Fin.castSucc_lt_last i).ne, add_zero]

theorem gap_last (m : ℕ) (x : Vertex d) :
    gap m x (Fin.last d) = x 0 + m - x (Fin.last d) := by
  rw [gap, finRotate_last, ite_eq_left rfl]

/-- Equivalently, the free coordinates are ordered between zero and `m`. -/
theorem valid_iff : Valid m x ↔ x 0 = 0 ∧ Monotone x ∧ x (Fin.last d) ≤ m := by
  simp only [Valid, Fin.monotone_iff_le_succ]
  refine ⟨fun ⟨h, hg⟩ => ⟨h, fun i => ?_, ?_⟩, fun ⟨h, hx, hm⟩ => ⟨h, ?_⟩⟩
  · simpa only [gap_castSucc, sub_nonneg] using hg i.castSucc
  · simpa only [gap_last, h, zero_add, sub_nonneg] using hg (Fin.last d)
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [gap_last, h, zero_add, sub_nonneg] using hm
    | cast i => simpa only [gap_castSucc, sub_nonneg] using hx i

/-- The integer barycentric coordinates always sum to the grid scale. -/
theorem sum_gap (m : ℕ) (x : Vertex d) : ∑ i, gap m x i = (m : ℤ) := by
  simp only [gap, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp]
  simp

/-- The coordinates of the difference take at most two consecutive values. -/
def Near (p q : Vertex d) : Prop := ∀ i j, q i - p i ≤ q j - p j + 1

theorem Near.symm (h : Near p q) : Near q p := by
  intro i j
  have := h j i
  omega

/-- Two normalized vertices in a simplex are comparable within one unit step. -/
theorem Near.ordered (h : Near p q) (hp : p 0 = 0) (hq : q 0 = 0) :
    (∀ i, p i ≤ q i ∧ q i ≤ p i + 1) ∨ (∀ i, q i ≤ p i ∧ p i ≤ q i + 1) := by
  by_cases he : ∀ i, p i ≤ q i
  · left
    intro i
    have := h i 0
    exact ⟨he i, by omega⟩
  · push Not at he
    obtain ⟨j, hj⟩ := he
    right
    intro i
    have := h i j
    have := h 0 i
    omega

/-- The barycentric coordinates of two vertices in one simplex differ by at most one. -/
theorem Near.gap_sub_le (h : Near p q) (m : ℕ) (i : Fin (d + 1)) :
    gap m q i - gap m p i ≤ 1 := by
  have := h (finRotate _ i) i
  unfold gap
  omega

/-- A face of any dimension, specified by its grid vertices. -/
structure Piece (m : ℕ) (s : Finset (Vertex d)) : Prop where
  valid : ∀ x ∈ s, Valid m x
  near : ∀ p ∈ s, ∀ q ∈ s, Near p q

theorem Piece.mono (hs : Piece m s) (ht : t ⊆ s) : Piece m t :=
  ⟨fun x hx => hs.valid x (ht hx), fun p hp q hq => hs.near p (ht hp) q (ht hq)⟩

/-- All grid faces with `n` vertices. -/
noncomputable def pieces (d m n : ℕ) : Finset (Finset (Vertex d)) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (d + 1) => Icc (0 : ℤ) m)).powerset.filter
    (fun s => Piece m s ∧ s.card = n)

/-- The full-dimensional grid cells. -/
noncomputable abbrev cells (d m : ℕ) := pieces d m (d + 1)

/-- The codimension-one grid faces. -/
noncomputable abbrev facets (d m : ℕ) := pieces d m d

/-- The face lies in one of the facets of the ambient simplex. -/
def Boundary (m : ℕ) (s : Finset (Vertex d)) : Prop := ∃ i, ∀ x ∈ s, gap m x i = 0

theorem mem_pieces {n : ℕ} : s ∈ pieces d m n ↔ Piece m s ∧ s.card = n := by
  classical
  rw [pieces, mem_filter]
  refine ⟨And.right, fun h => ⟨mem_powerset.mpr ?_, h⟩⟩
  intro y hy
  obtain ⟨h0, hmono, hm⟩ := valid_iff.mp (h.1.valid y hy)
  exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr
    ⟨h0 ▸ hmono (Fin.zero_le i), (hmono (Fin.le_last i)).trans hm⟩

variable {A B : Finset (Fin (d + 1))}

/-- The indicator of an increment, as an integer. -/
def bit (A : Finset (Fin (d + 1))) (i : Fin (d + 1)) : ℤ := if i ∈ A then 1 else 0

/-- Increment the coordinates in `A` and normalize the origin back to zero. -/
def step (p : Vertex d) (A : Finset (Fin (d + 1))) : Vertex d :=
  fun i => p i + bit A i - bit A 0

/-- The coordinates incremented between `p` and `q` in cyclic order. -/
def chart (p q : Vertex d) : Finset (Fin (d + 1)) :=
  univ.filter fun i => ∃ j, q j - p j < q i - p i

@[simp] theorem mem_chart {i : Fin (d + 1)} : i ∈ chart p q ↔ ∃ j, q j - p j < q i - p i := by
  simp [chart]

@[simp] theorem chart_self (p : Vertex d) : chart p p = ∅ := by
  ext
  simp

theorem chart_ne_univ (p q : Vertex d) : chart p q ≠ univ := by
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun i => q i - p i) univ_nonempty
  intro he
  obtain ⟨j, hj⟩ := mem_chart.mp (show i ∈ chart p q by rw [he]; exact mem_univ i)
  exact (hi j (mem_univ j)).not_gt hj

theorem chart_step (p : Vertex d) (ha : A ≠ univ) : chart p (step p A) = A := by
  obtain ⟨j, _, hj⟩ := (ssubset_iff_of_subset (subset_univ A)).mp (ssubset_univ_iff.mpr ha)
  ext i
  rw [mem_chart]
  constructor
  · rintro ⟨k, hk⟩
    by_contra hn
    simp only [step, bit, ite_eq_right hn] at hk
    split_ifs at hk <;> omega
  · intro hi
    refine ⟨j, ?_⟩
    simp only [step, bit, ite_eq_right hj, ite_eq_left hi]
    omega

theorem Near.step_chart (h : Near p q) (hp : p 0 = 0) (hq : q 0 = 0) :
    step p (chart p q) = q := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image (fun j => q j - p j) univ_nonempty
  have hb (i) : bit (chart p q) i = q i - p i - (q j - p j) := by
    have hl := hj i (mem_univ i)
    have hu := h i j
    unfold bit
    split_ifs with hi
    · obtain ⟨k, hk⟩ := mem_chart.mp hi
      have := hj k (mem_univ k)
      omega
    · have hn : ¬ q j - p j < q i - p i := fun hlt => hi (mem_chart.mpr ⟨j, hlt⟩)
      omega
  funext i
  rw [step, hb, hb, hp, hq]
  omega

/-- The local chart turns the chain condition into inclusion of increment sets. -/
theorem near_step_iff (p : Vertex d) :
    Near (step p A) (step p B) ↔ A ⊆ B ∨ B ⊆ A := by
  have aux {S T : Finset (Fin (d + 1))} (h : S ⊆ T) : Near (step p S) (step p T) := by
    have hb (i) : 0 ≤ bit T i - bit S i ∧ bit T i - bit S i ≤ 1 := by
      by_cases hi : i ∈ S
      · simp [bit, hi, h hi]
      · simp only [bit, ite_eq_right hi]; split <;> omega
    intro i j
    have := hb i
    have := hb j
    unfold step
    omega
  refine ⟨fun h => ?_, fun h => h.elim aux fun he => (aux he).symm⟩
  by_contra! hn
  obtain ⟨i, hi, hni⟩ := not_subset.mp hn.1
  obtain ⟨j, hj, hnj⟩ := not_subset.mp hn.2
  have hbad := h j i
  simp only [step, bit, ite_eq_left hi, ite_eq_right hni, ite_eq_left hj, ite_eq_right hnj] at hbad
  omega

theorem gap_step (m : ℕ) (p : Vertex d) (A : Finset (Fin (d + 1))) (i) :
    gap m (step p A) i = gap m p i + bit A (finRotate _ i) - bit A i := by
  unfold gap step
  omega

/-- An increment set must respect each equality between consecutive coordinates. -/
def Allowed (m : ℕ) (p : Vertex d) (A : Finset (Fin (d + 1))) : Prop :=
  ∀ i, gap m p i = 0 → i ∈ A → finRotate _ i ∈ A

theorem Valid.step_iff (hp : Valid m p) : Valid m (step p A) ↔ Allowed m p A := by
  constructor
  · intro h i hi hA
    by_contra hn
    have := h.2 i
    rw [gap_step, hi, bit, bit, ite_eq_left hA, ite_eq_right hn] at this
    omega
  · refine fun h => ⟨by simp [step, hp.1], fun i => ?_⟩
    rw [gap_step]
    have := hp.2 i
    by_cases hi : gap m p i = 0 ∧ i ∈ A
    · rw [hi.1, bit, bit, ite_eq_left hi.2, ite_eq_left (h i hi.1 hi.2)]; omega
    · by_cases ha : i ∈ A
      · have hn : gap m p i ≠ 0 := fun he => hi ⟨he, ha⟩
        rw [bit, bit, ite_eq_left ha]
        split <;> omega
      · rw [bit, bit, ite_eq_right ha]
        split <;> omega

end Optimlib.Kuhn
