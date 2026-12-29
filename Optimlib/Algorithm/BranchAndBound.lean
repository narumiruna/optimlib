/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.Basic

/-!
# Branch-and-bound on a finite tree

Each split carries a proposed lower bound. Search visits the left child first and
passes its incumbent to the right child. A bound can prune a whole subtree, but only
once a feasible incumbent is available. Correctness needs exact coverage and valid
bounds; the visit bound holds even for invalid input.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

/-- A finite binary search tree. A leaf is either infeasible or a single candidate. -/
inductive BranchTree (X : Type*) where
  | infeasible
  | point (x : X)
  | split (lower : ℝ) (left right : BranchTree X)

namespace BranchTree

variable {X : Type*}

/-- Feasible candidates below a node. Children may overlap. -/
def points : BranchTree X → Set X
  | .infeasible => ∅
  | .point x => {x}
  | .split _ l r => l.points ∪ r.points

/-- Coverage excludes both missing feasible points and spurious candidates. -/
def Covers (t : BranchTree X) (S : Set X) : Prop := t.points = S

theorem points_finite (t : BranchTree X) : t.points.Finite := by
  induction t with
  | infeasible => exact Set.finite_empty
  | point x => exact Set.finite_singleton x
  | split _ _ _ hl hr => exact hl.union hr

/-- The bound at each split must hold throughout its own subtree. -/
def ValidBounds (f : X → ℝ) : BranchTree X → Prop
  | .infeasible | .point _ => True
  | .split b l r => (∀ x ∈ l.points ∪ r.points, b ≤ f x) ∧ ValidBounds f l ∧ ValidBounds f r

/-- A domain has a covering tree with valid bounds exactly when it is finite. -/
theorem exists_cover_iff_finite (f : X → ℝ) (S : Set X) :
    (∃ t : BranchTree X, t.Covers S ∧ t.ValidBounds f) ↔ S.Finite := by
  constructor
  · rintro ⟨t, hc, _⟩
    rw [← show t.points = S from hc]
    exact t.points_finite
  · intro h
    induction S, h using Set.Finite.induction_on with
    | empty => exact ⟨.infeasible, rfl, trivial⟩
    | @insert x s _ hs ih =>
      obtain ⟨t, hc, hv⟩ := ih
      obtain ⟨b, hb⟩ := ((hs.insert x).image f).bddBelow
      have he : (point x).points ∪ t.points = insert x s := by
        rw [points, show t.points = s from hc, Set.singleton_union]
      refine ⟨.split b (.point x) t, he, fun y hy => ?_, trivial, hv⟩
      exact hb ⟨y, he ▸ hy, rfl⟩

/-- A tie also permits pruning: no point below the node can improve the incumbent. -/
def CanPrune (f : X → ℝ) (b : ℝ) (best : Option X) : Prop :=
  ∃ x, best = some x ∧ f x ≤ b

/-- Number of nodes remaining in an unvisited subtree. -/
def nodes : BranchTree X → ℕ
  | .infeasible | .point _ => 1
  | .split _ l r => l.nodes + r.nodes + 1

theorem nodes_decrease (b : ℝ) (l r : BranchTree X) :
    l.nodes < (split b l r).nodes ∧ r.nodes < (split b l r).nodes := by
  rw [nodes]
  omega

open Classical in
/-- Depth-first search with an optional incumbent. The second component counts visits,
including the root of a pruned subtree but not its descendants. -/
noncomputable def search (f : X → ℝ) : BranchTree X → Option X → Option X × ℕ
  | .infeasible, best => (best, 1)
  | .point x, best => (if CanPrune f (f x) best then best else some x, 1)
  | .split b l r, best =>
    if CanPrune f b best then (best, 1)
    else
      let a := search f l best
      let c := search f r a.1
      (c.1, a.2 + c.2 + 1)

/-- Search terminates within the size of the tree, independently of the bounds. -/
theorem search_visits_le_nodes (f : X → ℝ) (t : BranchTree X) (best : Option X) :
    (search f t best).2 ≤ t.nodes := by
  induction t generalizing best with
  | infeasible | point => simp [search, nodes]
  | split b l r hl hr =>
    rw [search, nodes]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.add_le_add (hl best) (hr _))

/-- `none` certifies infeasibility. A returned point must be feasible and optimal. -/
def IsResult (f : X → ℝ) (S : Set X) : Option X → Prop
  | none => S = ∅
  | some x => x ∈ minimizers f S

variable {f : X → ℝ} {S T : Set X} {best : Option X} {t : BranchTree X}

/-- A valid lower bound and the pruning test justify keeping the incumbent unchanged. -/
theorem IsResult.prune (hi : IsResult f S best) {b : ℝ} (hp : CanPrune f b best)
    (hb : ∀ y ∈ T, b ≤ f y) : IsResult f (S ∪ T) best := by
  obtain ⟨x, rfl, hx⟩ := hp
  change x ∈ minimizers f S at hi
  refine ⟨Or.inl hi.1, fun y hy => ?_⟩
  exact hy.elim (fun h => hi.2 h) (fun h => hx.trans (hb y h))

/-- Searching a subtree extends the incumbent's optimality to the union of the
previously processed set and all candidates in this subtree. -/
theorem search_correct (hv : ValidBounds f t) (hi : IsResult f S best) :
    IsResult f (S ∪ t.points) (search f t best).1 := by
  induction t generalizing S best with
  | infeasible => simpa [search, points] using hi
  | point x =>
    simp only [search, points]
    split
    · exact hi.prune ‹_› (by simp)
    · rename_i hn
      refine ⟨Or.inr rfl, fun y hy => ?_⟩
      rcases hy with hy | hy
      · cases best with
        | none =>
          change S = ∅ at hi
          exact (Set.notMem_empty y (hi ▸ hy)).elim
        | some z =>
          change z ∈ minimizers f S at hi
          exact (le_of_not_ge fun h => hn ⟨z, rfl, h⟩).trans (hi.2 hy)
      · obtain rfl : y = x := hy
        exact le_rfl
  | split b l r hl hr =>
    rw [ValidBounds] at hv
    rw [search, points]
    split
    · exact hi.prune ‹_› hv.1
    · rw [← Set.union_assoc]
      exact hr hv.2.2 (hl hv.2.1 hi)

end BranchTree

variable {X : Type*} {f : X → ℝ} {S : Set X} {t : BranchTree X}

/-- Search the tree without a starting incumbent. -/
noncomputable def branchAndBound (f : X → ℝ) (t : BranchTree X) : Option X :=
  (t.search f none).1

/-- On a covering tree with valid bounds, branch-and-bound returns a minimizer or
certifies that the feasible domain is empty. -/
theorem branchAndBound_correct (hc : t.Covers S) (hv : t.ValidBounds f) :
    (∃ x ∈ minimizers f S, branchAndBound f t = some x) ∨
      (S = ∅ ∧ branchAndBound f t = none) := by
  have h : BranchTree.IsResult f S (branchAndBound f t) := by
    have hi : BranchTree.IsResult f ∅ none := rfl
    simpa only [Set.empty_union, show t.points = S from hc, branchAndBound] using
      BranchTree.search_correct hv hi
  cases he : branchAndBound f t with
  | none =>
    rw [he] at h
    exact Or.inr ⟨h, rfl⟩
  | some x =>
    rw [he] at h
    exact Or.inl ⟨x, h, rfl⟩

end Optimlib
