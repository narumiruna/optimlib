/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LocalExtr

@[expose] public section

namespace Optimlib

variable {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}

/-- The feasible global minimizers. `IsMinOn` by itself does not require feasibility. -/
def minimizers (f : X → ℝ) (S : Set X) : Set X := {x | x ∈ S ∧ IsMinOn f S x}

theorem mem_minimizers_iff : x ∈ minimizers f S ↔ x ∈ S ∧ IsMinOn f S x := Iff.rfl

theorem eq_of_mem_minimizers (hx : x ∈ minimizers f S) (hy : y ∈ minimizers f S) :
    f x = f y :=
  le_antisymm (hx.2 hy.1) (hy.2 hx.1)

/-- Maximize `f` by minimizing `-f` on the same feasible set. -/
theorem mem_minimizers_neg_iff :
    x ∈ minimizers (fun y => -f y) S ↔ x ∈ S ∧ IsMaxOn f S x := by
  simp only [mem_minimizers_iff, isMinOn_iff, isMaxOn_iff, neg_le_neg_iff]

/-- Infimum of the attainable values, including `⊤` for infeasibility and `⊥` for
unboundedness below. A finite value need not be attained. -/
noncomputable def optimalValue (f : X → ℝ) (S : Set X) : EReal := ⨅ x ∈ S, (f x : EReal)

@[simp] theorem optimalValue_empty (f : X → ℝ) : optimalValue f ∅ = ⊤ := by
  simp [optimalValue]

theorem optimalValue_le (f : X → ℝ) (hx : x ∈ S) : optimalValue f S ≤ f x :=
  iInf₂_le x hx

theorem le_optimalValue_iff {a : EReal} :
    a ≤ optimalValue f S ↔ ∀ x ∈ S, a ≤ (f x : EReal) :=
  ⟨fun h _ hx => h.trans (optimalValue_le f hx), le_iInf₂⟩

theorem mem_minimizers_iff_optimalValue :
    x ∈ minimizers f S ↔ x ∈ S ∧ optimalValue f S = f x := by
  refine and_congr_right fun hx => ⟨fun h => le_antisymm (optimalValue_le f hx) ?_, ?_⟩
  · exact le_optimalValue_iff.mpr fun _ hy => EReal.coe_le_coe (h hy)
  · exact fun h _ hy => EReal.coe_le_coe_iff.mp (h.ge.trans (optimalValue_le f hy))

variable [TopologicalSpace X]

/-- The feasible local minimizers, relative to the topology on the feasible set. -/
def localMinimizers (f : X → ℝ) (S : Set X) : Set X := {x | x ∈ S ∧ IsLocalMinOn f S x}

theorem mem_localMinimizers_iff :
    x ∈ localMinimizers f S ↔ x ∈ S ∧ IsLocalMinOn f S x := Iff.rfl

theorem minimizers_subset_localMinimizers (f : X → ℝ) (S : Set X) :
    minimizers f S ⊆ localMinimizers f S :=
  fun _ hx => ⟨hx.1, hx.2.isLocalMinOn⟩

theorem minimizers_nonempty_of_isCompact (hS : IsCompact S) (hne : S.Nonempty)
    (hf : ContinuousOn f S) : (minimizers f S).Nonempty :=
  hS.exists_isMinOn hne hf

end Optimlib
