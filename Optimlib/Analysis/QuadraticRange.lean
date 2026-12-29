/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The joint range of two real quadratic forms

Dines' theorem needs neither a topology on the domain nor closedness of the range.
A rotation in the span of two inputs reduces addition to the collinear case.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (Q R : QuadraticForm ℝ E)

/-- The pairs of values attained at a common input. -/
def quadraticJointRange : Set (ℝ × ℝ) := Set.range fun x => (Q x, R x)

theorem zero_mem_quadraticJointRange : (0 : ℝ × ℝ) ∈ quadraticJointRange Q R :=
  ⟨0, by simp⟩

variable {Q R}

theorem smul_mem_quadraticJointRange {p : ℝ × ℝ} (hp : p ∈ quadraticJointRange Q R)
    {a : ℝ} (ha : 0 ≤ a) : a • p ∈ quadraticJointRange Q R := by
  obtain ⟨x, rfl⟩ := hp
  exact ⟨Real.sqrt a • x, by simp [QuadraticMap.map_smul, Real.mul_self_sqrt ha]⟩

private theorem add_of_collinear {p q : ℝ × ℝ} (hp : p ∈ quadraticJointRange Q R)
    (hq : q ∈ quadraticJointRange Q R) (h : p.1 * q.2 = p.2 * q.1) :
    p + q ∈ quadraticJointRange Q R := by
  by_cases hz : p + q = 0
  · rw [hz]
    exact zero_mem_quadraticJointRange Q R
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a • (p + q) = p := by
    by_cases h₁ : p.1 + q.1 = 0
    · have h₂ : p.2 + q.2 ≠ 0 := fun he => hz (Prod.ext h₁ he)
      refine ⟨p.2 / (p.2 + q.2), Prod.ext ?_ (div_mul_cancel₀ _ h₂)⟩
      change p.2 / (p.2 + q.2) * (p.1 + q.1) = p.1
      field_simp
      linarith
    · refine ⟨p.1 / (p.1 + q.1), Prod.ext (div_mul_cancel₀ _ h₁) ?_⟩
      change p.1 / (p.1 + q.1) * (p.2 + q.2) = p.2
      field_simp
      linarith
  rcases lt_or_ge 0 a with hpos | hneg
  · have hm := smul_mem_quadraticJointRange hp (inv_nonneg.mpr hpos.le)
    rwa [← ha, inv_smul_smul₀ hpos.ne'] at hm
  · have hb : (1 - a) • (p + q) = q := by rw [sub_smul, ha, one_smul, add_sub_cancel_left]
    have hpos : 0 < 1 - a := by linarith
    have hm := smul_mem_quadraticJointRange hq (inv_nonneg.mpr hpos.le)
    rwa [← hb, inv_smul_smul₀ hpos.ne'] at hm

private theorem line_value (F : QuadraticForm ℝ E) (x y : E) (t : ℝ) :
    F (x + t • y) = F x + t * t * F y + t * QuadraticMap.polar F x y := by
  rw [QuadraticMap.map_add F, F.map_smul, F.polar_smul_right, smul_eq_mul, smul_eq_mul]

private theorem rotated_sum (F : QuadraticForm ℝ E) (x y : E) (t : ℝ) :
    F (x + t • y) + F (y + (-t) • x) = (1 + t ^ 2) * (F x + F y) := by
  rw [line_value, line_value, QuadraticMap.polar_comm F y x]
  ring

/-- Add two pairs by rotating the inputs until the two outputs are collinear.
The unnormalized rotation multiplies the sum by `1 + t²`. -/
theorem add_mem_quadraticJointRange {p q : ℝ × ℝ} (hp : p ∈ quadraticJointRange Q R)
    (hq : q ∈ quadraticJointRange Q R) : p + q ∈ quadraticJointRange Q R := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  let D (t : ℝ) := Q (x + t • y) * R (y + (-t) • x) - R (x + t • y) * Q (y + (-t) • x)
  have hc : Continuous D := by
    simp only [D, line_value]
    fun_prop
  have he : D (-1) = -D 1 := by
    simp only [D, neg_neg, one_smul]
    simp only [neg_smul, one_smul, ← sub_eq_add_neg, Q.map_sub x y,
      R.map_sub x y, add_comm y x]
    ring
  have hz : 0 ∈ Set.uIcc (D (-1)) (D 1) := by
    rw [he, Set.mem_uIcc]
    rcases le_total 0 (D 1) with h | h
    · exact Or.inl ⟨neg_nonpos.mpr h, h⟩
    · exact Or.inr ⟨h, neg_nonneg.mpr h⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hc.continuousOn hz
  have hsum := add_of_collinear (Q := Q) (R := R) ⟨x + t • y, rfl⟩
    ⟨y + (-t) • x, rfl⟩ (sub_eq_zero.mp ht)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hm := smul_mem_quadraticJointRange hsum (inv_nonneg.mpr hpos.le)
  simpa only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, rotated_sum,
    inv_mul_cancel_left₀ hpos.ne'] using hm

/-- Dines' theorem: the joint range of two real quadratic forms is convex. -/
theorem convex_quadraticJointRange (Q R : QuadraticForm ℝ E) :
    Convex ℝ (quadraticJointRange Q R) := by
  intro p hp q hq a b ha hb _
  exact add_mem_quadraticJointRange (smul_mem_quadraticJointRange hp ha)
    (smul_mem_quadraticJointRange hq hb)

end Optimlib
