/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TotallyUnimodular
public import Optimlib.Problem.IntegralPolyhedron
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Directed incidence matrices

The edge type is independent of the vertex type. Both loops and parallel edges
are allowed. The balance at a vertex is the net inflow.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Matrix IntegerPolyhedron

variable {V E : Type*} [DecidableEq V] (tail head : E → V)

/-- One integer column per edge, with the head positive and the tail negative. -/
def incidence (tail head : E → V) : Matrix V E ℤ := Matrix.of fun v e =>
  (if v = head e then 1 else 0) - (if v = tail e then 1 else 0)

@[simp] theorem incidence_apply (v : V) (e : E) : incidence tail head v e =
    (if v = head e then 1 else 0) - (if v = tail e then 1 else 0) := rfl

/-- A column whose sum on the selected vertices is nonzero has just one
surviving endpoint. -/
private theorem single_endpoint {k : ℕ} {f : Fin k → V} (hf : Function.Injective f)
    (e : E) (hn : ∑ i, incidence tail head (f i) e ≠ 0) :
    ∃ i, incidence tail head (f i) e ∈ Set.range SignType.cast ∧
      ∀ j, j ≠ i → incidence tail head (f j) e = 0 := by
  by_cases hp : ∃ i, f i = head e
  · obtain ⟨i, hi⟩ := hp
    by_cases hm : ∃ j, f j = tail e
    · obtain ⟨j, hj⟩ := hm
      exact (hn (by simp [← hi, ← hj, hf.eq_iff, Finset.sum_sub_distrib])).elim
    · push Not at hm
      exact ⟨i, ⟨1, by simp [hm, ← hi]⟩, fun j hji => by simp [hm, ← hi, hf.eq_iff, hji]⟩
  · push Not at hp
    by_cases hm : ∃ i, f i = tail e
    · obtain ⟨i, hi⟩ := hm
      exact ⟨i, ⟨-1, by simp [hp, ← hi]⟩, fun j hji => by simp [hp, ← hi, hf.eq_iff, hji]⟩
    · push Not at hm
      exact (hn (by simp [hp, hm])).elim

/-- Every square minor of the directed incidence matrix is zero or a sign. -/
theorem incidence_tu : (incidence tail head).IsTotallyUnimodular := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ => ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    by_cases hz : ∀ j, ∑ i, incidence tail head (f i) (g j) = 0
    · refine ⟨0, ?_⟩
      rw [SignType.coe_zero, eq_comm, ← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
      ext j
      simpa [vecMul_apply, dotProduct] using hz j
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      obtain ⟨i, hi, he⟩ := single_endpoint tail head hf (g j) hj
      rw [det_succ_column _ j, Fintype.sum_eq_single i]
      · change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        refine mul_mem (mul_mem (pow_mem ?_ _) hi) ?_
        · exact ⟨-1, by simp⟩
        · exact ih _ _ (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
      · intro i' h
        rw [submatrix_apply, he i' h, mul_zero, zero_mul]

variable [Fintype E]

/-- A real flow with integer net inflow and capacity data. -/
def flowFeasible (tail head : E → V) (d : V → ℤ) (u : E → ℤ) : Set (EuclideanSpace ℝ E) :=
  {x | (incidence tail head).map (Int.castRingHom ℝ) *ᵥ x.ofLp = integerPoint d ∧
    0 ≤ x ∧ x.ofLp ≤ integerPoint u}

theorem mem_flowFeasible_iff {d : V → ℤ} {u : E → ℤ} {x : EuclideanSpace ℝ E} :
    x ∈ flowFeasible tail head d u ↔
    (incidence tail head).map (Int.castRingHom ℝ) *ᵥ x.ofLp = integerPoint d ∧
      0 ≤ x ∧ x.ofLp ≤ integerPoint u := Iff.rfl

theorem mem_flowFeasible_integer_iff {d : V → ℤ} {u z : E → ℤ} :
    ι z ∈ flowFeasible tail head d u ↔ incidence tail head *ᵥ z = d ∧ 0 ≤ z ∧ z ≤ u := by
  rw [mem_flowFeasible_iff]
  change (incidence tail head).map (Int.castRingHom ℝ) *ᵥ integerPoint z = integerPoint d ∧
    (∀ i, (0 : ℝ) ≤ (z i : ℝ)) ∧ (∀ i, (z i : ℝ) ≤ u i) ↔ _
  simp only [← integerPoint_mulVec, funext_iff, integerPoint, Int.cast_inj, Int.cast_le,
    Int.cast_nonneg_iff]
  rfl

end Optimlib
