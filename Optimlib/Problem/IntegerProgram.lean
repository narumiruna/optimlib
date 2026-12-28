/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.Basic
import Mathlib.Data.Finset.Max

/-!
# Finite integer programs and continuous relaxations

The finite domain lists the feasible integer vectors. The relaxed feasible set must
contain their real images, but need not be bounded or attain its infimum. Both problems
use the same objective on real vectors.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

/-- Every real objective attains its minimum on a nonempty finite domain. -/
theorem minimizers_nonempty_of_finset {X : Type*} {S : Finset X} (f : X → ℝ)
    (hne : S.Nonempty) : (minimizers f S).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image f hne
  exact ⟨x, hx, fun y hy => hmin y hy⟩

variable {ι : Type*}

/-- Embed an integer vector in the real coordinate space of its relaxation. -/
def integerPoint (x : ι → ℤ) : ι → ℝ := fun i => (x i : ℝ)

/-- A relaxation keeps every feasible integer point. -/
def IsIntegerRelaxation (S : Finset (ι → ℤ)) (R : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ S, integerPoint x ∈ R

namespace IsIntegerRelaxation

variable {S : Finset (ι → ℤ)} {R : Set (ι → ℝ)} {x : ι → ℤ} {f : (ι → ℝ) → ℝ} {b : ℝ}

/-- The relaxed infimum is a lower bound, including when the integer problem is infeasible. -/
theorem optimalValue_le_integer (h : IsIntegerRelaxation S R) (f : (ι → ℝ) → ℝ) :
    optimalValue f R ≤ optimalValue (f ∘ integerPoint) S :=
  le_optimalValue_iff.mpr fun y hy => optimalValue_le f (h y hy)

/-- The relaxed value and the incumbent cost bracket the integer optimum. -/
theorem bounds (h : IsIntegerRelaxation S R) (f : (ι → ℝ) → ℝ) (hx : x ∈ S) :
    optimalValue f R ≤ optimalValue (f ∘ integerPoint) S ∧
      optimalValue (f ∘ integerPoint) S ≤ f (integerPoint x) :=
  ⟨h.optimalValue_le_integer f, optimalValue_le (f ∘ integerPoint) (Finset.mem_coe.mpr hx)⟩

/-- A certified lower bound on the relaxation is valid at every integer candidate. -/
theorem lowerBound (h : IsIntegerRelaxation S R) (hb : (b : EReal) ≤ optimalValue f R)
    (hx : x ∈ S) : b ≤ f (integerPoint x) :=
  EReal.coe_le_coe_iff.mp (hb.trans (optimalValue_le f (h x hx)))

/-- An incumbent with zero gap to a relaxation bound solves both problems. -/
theorem optimal_of_gap_eq_zero (h : IsIntegerRelaxation S R) (hx : x ∈ S)
    (hb : (b : EReal) ≤ optimalValue f R) (hgap : f (integerPoint x) - b = 0) :
    x ∈ minimizers (f ∘ integerPoint) S ∧ integerPoint x ∈ minimizers f R := by
  have heq := sub_eq_zero.mp hgap
  refine ⟨⟨hx, fun y hy => heq.le.trans (h.lowerBound hb hy)⟩, h x hx, fun y hy => ?_⟩
  exact heq.le.trans (EReal.coe_le_coe_iff.mp (hb.trans (optimalValue_le f hy)))

end IsIntegerRelaxation

end Optimlib
