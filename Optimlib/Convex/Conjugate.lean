/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.Extr

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

section Domain

variable {α : Type*} {f : α → EReal} {x : α} {s : Set α}

/-- The effective domain excludes `⊤`. For a proper function its values are finite. -/
def effectiveDomain (f : α → EReal) : Set α := {x | f x ≠ ⊤}

theorem mem_effectiveDomain : x ∈ effectiveDomain f ↔ f x ≠ ⊤ := Iff.rfl

/-- A proper function never takes `⊥` and has at least one finite value. -/
structure IsProperFunction (f : α → EReal) : Prop where
  ne_bot : ∀ x, f x ≠ ⊥
  nonempty : (effectiveDomain f).Nonempty

theorem IsProperFunction.coe_toReal (hf : IsProperFunction f) (hx : x ∈ effectiveDomain f) :
    ((f x).toReal : EReal) = f x :=
  EReal.coe_toReal hx (hf.ne_bot x)

/-- Real heights keep the epigraph in a real vector space when `α` is one. -/
def realEpigraph (f : α → EReal) : Set (α × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}

theorem mem_realEpigraph {p : α × ℝ} : p ∈ realEpigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

theorem mem_effectiveDomain_iff_exists_mem_realEpigraph :
    x ∈ effectiveDomain f ↔ ∃ t : ℝ, (x, t) ∈ realEpigraph f :=
  ⟨fun hx => ⟨_, EReal.le_coe_toReal hx⟩,
    fun ⟨t, ht⟩ => ne_top_of_le_ne_top (EReal.coe_ne_top t) ht⟩

/-- The convex-analysis indicator is zero on `s` and `⊤` elsewhere. -/
noncomputable def convexIndicator (s : Set α) (x : α) : EReal := by
  classical
  exact if x ∈ s then 0 else ⊤

@[simp] theorem convexIndicator_of_mem (hx : x ∈ s) : convexIndicator s x = 0 := by
  simp [convexIndicator, hx]

@[simp] theorem convexIndicator_of_notMem (hx : x ∉ s) : convexIndicator s x = ⊤ := by
  simp [convexIndicator, hx]

@[simp] theorem effectiveDomain_convexIndicator (s : Set α) :
    effectiveDomain (convexIndicator s) = s := by
  ext x
  by_cases hx : x ∈ s <;> simp [mem_effectiveDomain, hx]

@[simp] theorem isProperFunction_convexIndicator_iff :
    IsProperFunction (convexIndicator s) ↔ s.Nonempty := by
  constructor
  · intro h
    simpa using h.nonempty
  · intro hs
    refine ⟨fun x => ?_, by simpa using hs⟩
    by_cases hx : x ∈ s <;> simp [hx]

end Domain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → EReal} {x u : H}

/-- The support function of `s`, with value `⊥` for the empty set. -/
noncomputable def supportFunction (s : Set H) (u : H) : EReal :=
  ⨆ x ∈ s, (⟪u, x⟫ : EReal)

/-- Convex subgradients are global affine lower bounds based at a finite value. -/
def convexSubdiff (f : H → EReal) (x : H) : Set H :=
  {u | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ y, f x + (⟪u, y - x⟫ : EReal) ≤ f y}

theorem mem_convexSubdiff : u ∈ convexSubdiff f x ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ y, f x + (⟪u, y - x⟫ : EReal) ≤ f y := Iff.rfl

/-- A point minimizes a proper function exactly when zero is a subgradient. -/
theorem zero_mem_convexSubdiff_iff (hf : IsProperFunction f) (x : H) :
    0 ∈ convexSubdiff f x ↔ IsMinOn f Set.univ x := by
  simp only [mem_convexSubdiff, inner_zero_left, EReal.coe_zero, add_zero, isMinOn_univ_iff]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, hf.ne_bot x, h⟩⟩
  obtain ⟨y, hy⟩ := hf.nonempty
  exact ne_top_of_le_ne_top hy (h y)

/-- Fenchel conjugation subtracts the function value only from a finite inner product. -/
noncomputable def fenchelConjugate (f : H → EReal) (u : H) : EReal :=
  ⨆ x, (⟪u, x⟫ : EReal) - f x

theorem inner_sub_le_fenchelConjugate (f : H → EReal) (x u : H) :
    (⟪u, x⟫ : EReal) - f x ≤ fenchelConjugate f u :=
  le_iSup (fun y => (⟪u, y⟫ : EReal) - f y) x

/-- An upper bound on the conjugate is equivalent to an affine minorant. -/
theorem fenchelConjugate_le_coe_iff {r : ℝ} :
    fenchelConjugate f u ≤ (r : EReal) ↔ ∀ y, (↑(⟪u, y⟫ - r) : EReal) ≤ f y := by
  rw [fenchelConjugate, iSup_le_iff]
  refine forall_congr' fun y => ?_
  rw [EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top r)) (.inr (EReal.coe_ne_bot r)),
    EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    add_comm]

theorem fenchelConjugate_convexIndicator (s : Set H) :
    fenchelConjugate (convexIndicator s) = supportFunction s := by
  funext u
  unfold fenchelConjugate supportFunction
  refine iSup_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

theorem IsProperFunction.fenchelConjugate_ne_bot (hf : IsProperFunction f) (u : H) :
    fenchelConjugate f u ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf.nonempty
  refine ne_bot_of_le_ne_bot ?_ (inner_sub_le_fenchelConjugate f x u)
  rw [← hf.coe_toReal hx, ← EReal.coe_sub]
  exact EReal.coe_ne_bot _

/-- Fenchel–Young inequality. Properness excludes the indeterminate sum `⊤ + ⊥`. -/
theorem fenchelYoung (hf : IsProperFunction f) (x u : H) :
    (⟪u, x⟫ : EReal) ≤ f x + fenchelConjugate f u := by
  rw [add_comm,
    ← EReal.sub_le_iff_le_add (.inl (hf.ne_bot x)) (.inr (hf.fenchelConjugate_ne_bot u))]
  exact inner_sub_le_fenchelConjugate f x u

/-- Equality in Fenchel–Young holds exactly at a convex subgradient. -/
theorem fenchelYoung_eq_iff (hf : IsProperFunction f) (x u : H) :
    (⟪u, x⟫ : EReal) = f x + fenchelConjugate f u ↔ u ∈ convexSubdiff f x := by
  by_cases hx : f x = ⊤
  · simp [mem_convexSubdiff, hx, EReal.top_add_of_ne_bot (hf.fenchelConjugate_ne_bot u)]
  rw [le_antisymm_iff, and_iff_right (fenchelYoung hf x u), mem_convexSubdiff,
    and_iff_right hx, and_iff_right (hf.ne_bot x), ← hf.coe_toReal hx, add_comm,
    ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub, fenchelConjugate_le_coe_iff]
  refine forall_congr' fun y => ?_
  rw [← EReal.coe_add, inner_sub_right, sub_sub_eq_add_sub, add_comm ⟪u, y⟫, add_sub_assoc]

end Optimlib
