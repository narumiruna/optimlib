/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.IntegralFlow

/-!
# Bipartite assignment as a unit flow

Orient pairs from left to right. Use capacity one on allowed edges and zero
on the other coordinates. This keeps all assignments in one Euclidean space
when the allowed set changes. Integer feasible points correspond bijectively
to perfect matchings. Real feasibility suffices for an optimal matching.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

open IntegerPolyhedron

variable {L R : Type*}

/-- A perfect matching is a bijection of the two sides using only allowed pairs. -/
def IsPerfectMatching (E : Set (L × R)) (σ : L ≃ R) : Prop := ∀ i, (i, σ i) ∈ E

/-- Send one unit along each matched edge. -/
def matchingVector [DecidableEq R] (σ : L ≃ R) : L × R → ℤ :=
  fun e => if σ e.1 = e.2 then 1 else 0

/-- The selected edges determine the matching uniquely. -/
theorem matchingVector_injective [DecidableEq R] :
    Function.Injective (matchingVector (L := L) (R := R)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  simpa [matchingVector] using congrFun h (i, τ i)

private theorem exists_indicator_of_sum_one {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → ℤ} (hn : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) :
    ∃ i, ∀ j, f j = if i = j then 1 else 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs ▸ one_ne_zero)
  have hle : ∀ j ∈ Finset.univ, (if i = j then 1 else 0) ≤ f j := by
    intro j _
    split
    · subst j
      exact Int.add_one_le_of_lt (lt_of_le_of_ne (hn i) (Ne.symm hi))
    · exact hn j
  exact ⟨i, fun j =>
    ((Finset.sum_eq_sum_iff_of_le hle).mp (by simp [hs]) j (Finset.mem_univ j)).symm⟩

variable [Fintype L] [Fintype R] [DecidableEq R]

/-- The linear cost of the matching flow is the sum over its selected edges. -/
theorem inner_matchingVector (c : EuclideanSpace ℝ (L × R)) (σ : L ≃ R) :
    ⟪c, ι (matchingVector σ)⟫ = ∑ i, c (i, σ i) := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, matchingVector]

variable [DecidableEq L]

/-- Left vertices have net inflow `-1`, right vertices `+1`. -/
noncomputable def assignmentFeasible (E : Set (L × R)) : Set (EuclideanSpace ℝ (L × R)) :=
  flowFeasible (fun e => Sum.inl e.1) (fun e => Sum.inr e.2)
    (Sum.elim (fun _ => -1) (fun _ => 1)) (E.indicator (fun _ => 1))

variable {E : Set (L × R)} {x : EuclideanSpace ℝ (L × R)}

/-- Flow balance is exactly the two unit marginals. Nonnegativity then gives
capacity one, so only the forbidden coordinates need an explicit bound. -/
theorem mem_assignmentFeasible_iff : x ∈ assignmentFeasible E ↔
    0 ≤ x ∧ (∀ i, ∑ j, x (i, j) = 1) ∧ (∀ j, ∑ i, x (i, j) = 1) ∧ ∀ e ∉ E, x e = 0 := by
  rw [assignmentFeasible, mem_flowFeasible_iff, funext_iff, Sum.forall]
  conv_lhs =>
    lhs
    congr
    · simp [integerPoint, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, ite_mul,
        Finset.sum_neg_distrib]
    · simp [integerPoint, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  constructor
  · rintro ⟨⟨hl, hr⟩, hn, hu⟩
    refine ⟨hn, hl, hr, fun e he => le_antisymm ?_ (hn e)⟩
    simpa [integerPoint, he] using hu e
  · rintro ⟨hn, hl, hr, hz⟩
    refine ⟨⟨hl, hr⟩, hn, ?_⟩
    rintro ⟨i, j⟩
    by_cases he : (i, j) ∈ E
    · have h : x (i, j) ≤ ∑ k, x (i, k) :=
        Finset.single_le_sum (fun k _ => hn (i, k)) (Finset.mem_univ j)
      simpa [integerPoint, he, hl] using h
    · simp [integerPoint, he, hz _ he]

/-- With all edges allowed the feasible matrices are doubly stochastic. -/
theorem mem_assignmentFeasible_univ_iff : x ∈ assignmentFeasible Set.univ ↔
    0 ≤ x ∧ (∀ i, ∑ j, x (i, j) = 1) ∧ (∀ j, ∑ i, x (i, j) = 1) := by
  simp [mem_assignmentFeasible_iff]

/-- Every allowed perfect matching supplies a feasible integer flow. -/
theorem IsPerfectMatching.matchingVector_mem {σ : L ≃ R} (hσ : IsPerfectMatching E σ) :
    matchingVector σ ∈ Z (assignmentFeasible E) := by
  rw [mem_Z_iff, mem_assignmentFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    change (0 : ℝ) ≤ (matchingVector σ e : ℝ)
    unfold matchingVector
    split <;> norm_num
  · simp [matchingVector]
  · simp [matchingVector, ← σ.eq_symm_apply]
  · rintro ⟨i, j⟩ he
    have h : σ i ≠ j := fun hij => he (hij ▸ hσ i)
    simp [matchingVector, h]

/-- Every integer assignment selects one edge at each vertex. The column
selections are the inverse of the row selections. -/
theorem mem_Z_assignmentFeasible_iff {z : L × R → ℤ} :
    z ∈ Z (assignmentFeasible E) ↔ ∃! σ : L ≃ R, IsPerfectMatching E σ ∧ z = matchingVector σ := by
  constructor
  · intro hz
    obtain ⟨hn, hl, hr, he⟩ := mem_assignmentFeasible_iff.mp (mem_Z_iff.mp hz)
    have hn' : ∀ e, 0 ≤ z e := fun e => Int.cast_nonneg_iff.mp (hn e)
    simp only [ι_apply, ← Int.cast_sum, Int.cast_eq_one] at hl hr
    choose f hf using fun i => exists_indicator_of_sum_one (fun j => hn' (i, j)) (hl i)
    choose g hg using fun j => exists_indicator_of_sum_one (fun i => hn' (i, j)) (hr j)
    let σ : L ≃ R := {
      toFun := f
      invFun := g
      left_inv i := by simpa [hf] using hg (f i) i
      right_inv j := by simpa [hg] using hf (g j) j
    }
    have hvec : z = matchingVector σ := funext fun e => hf e.1 e.2
    refine ⟨σ, ⟨?_, hvec⟩, fun τ hτ => matchingVector_injective (hτ.2.symm.trans hvec)⟩
    intro i
    by_contra h
    simpa [hvec, matchingVector] using he (i, σ i) h
  · rintro ⟨σ, ⟨hσ, rfl⟩, _⟩
    exact hσ.matchingVector_mem

/-- Integrality holds for every set of allowed pairs, even when it admits no matching. -/
theorem integral_assignmentFeasible (E : Set (L × R)) : Integral (assignmentFeasible E) :=
  integral_flowFeasible _ _ _ _

/-- The assignment LP and IP have the same extended value at any real cost. -/
theorem assignment_optimalValue_eq_integer (E : Set (L × R)) (c : EuclideanSpace ℝ (L × R)) :
    optimalValue (fun x => ⟪c, x⟫) (assignmentFeasible E) =
      optimalValue (fun z => ⟪c, ι z⟫) (Z (assignmentFeasible E)) :=
  optimalValue_eq_integer_of_integral (integral_assignmentFeasible E) c

/-- The LP value is also the minimum cost over allowed bijections, or `⊤` if none exist. -/
theorem assignment_optimalValue_eq_perfectMatching (E : Set (L × R))
    (c : EuclideanSpace ℝ (L × R)) :
    optimalValue (fun x => ⟪c, x⟫) (assignmentFeasible E) =
      optimalValue (fun σ : L ≃ R => ∑ i, c (i, σ i)) {σ | IsPerfectMatching E σ} := by
  rw [assignment_optimalValue_eq_integer]
  apply le_antisymm
  · refine le_optimalValue_iff.mpr fun σ hσ => ?_
    rw [← inner_matchingVector]
    exact optimalValue_le _ (IsPerfectMatching.matchingVector_mem hσ)
  · refine le_optimalValue_iff.mpr fun z hz => ?_
    obtain ⟨σ, ⟨hσ, rfl⟩, _⟩ := mem_Z_assignmentFeasible_iff.mp hz
    rw [inner_matchingVector]
    exact optimalValue_le _ hσ

/-- A feasible fractional assignment implies attainment by a perfect matching. -/
theorem exists_perfectMatching_minimizer (c : EuclideanSpace ℝ (L × R))
    (hne : (assignmentFeasible E).Nonempty) :
    ∃ σ : L ≃ R, IsPerfectMatching E σ ∧
      ι (matchingVector σ) ∈ minimizers (fun x => ⟪c, x⟫) (assignmentFeasible E) := by
  obtain ⟨z, hz, hm⟩ := exists_integral_flow_minimizer _ _ _ _ c hne
  obtain ⟨σ, ⟨hσ, rfl⟩, _⟩ := mem_Z_assignmentFeasible_iff.mp hz
  exact ⟨σ, hσ, hm⟩

/-- Real feasibility and the existence of an allowed bijection are equivalent. -/
theorem assignmentFeasible_nonempty_iff :
    (assignmentFeasible E).Nonempty ↔ ∃ σ : L ≃ R, IsPerfectMatching E σ := by
  constructor
  · intro h
    obtain ⟨σ, hσ, _⟩ := exists_perfectMatching_minimizer 0 h
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, mem_Z_iff.mp hσ.matchingVector_mem⟩

end Optimlib
