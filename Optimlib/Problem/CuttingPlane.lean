/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Optimlib.Problem.IntegerProgram

/-!
# A single Chvátal–Gomory cut

A nonnegative combination of real inequality rows can have an integer normal even when
its multipliers are fractional. In that case rounding the right side down preserves
all integer points. The relaxation may impose other constraints besides these rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The half-space obtained by rounding down the weighted right side of `A x ≤ b`. -/
def cgCut (A : Matrix m n ℝ) (b u : m → ℝ) : Set (n → ℝ) :=
  {x | u ᵥ* A ⬝ᵥ x ≤ (⌊u ⬝ᵥ b⌋ : ℝ)}

variable {A : Matrix m n ℝ} {b u : m → ℝ} {R : Set (n → ℝ)}

/-- With nonnegative multipliers and an integral combined row, every feasible integer
point satisfies the rounded inequality. -/
theorem cgCut_valid {z : n → ℤ} (hu : 0 ≤ u) (ha : u ᵥ* A ∈ Set.range integerPoint)
    (hz : A *ᵥ integerPoint z ≤ b) : integerPoint z ∈ cgCut A b u := by
  obtain ⟨a, ha⟩ := ha
  have hcast : ((a ⬝ᵥ z : ℤ) : ℝ) = integerPoint a ⬝ᵥ integerPoint z :=
    (Int.castRingHom ℝ).map_dotProduct a z
  have h := dotProduct_le_dotProduct_of_nonneg_left hz hu
  rw [dotProduct_mulVec, ← ha, ← hcast] at h
  rw [cgCut, Set.mem_ofPred_eq, ← ha, ← hcast]
  exact Int.cast_le.mpr (Int.le_floor.mpr h)

/-- Intersecting with a valid cut leaves the entire integer domain unchanged. -/
theorem integerPoint_preimage_inter_cgCut (hR : ∀ x ∈ R, A *ᵥ x ≤ b)
    (hu : 0 ≤ u) (ha : u ᵥ* A ∈ Set.range integerPoint) :
    integerPoint ⁻¹' (R ∩ cgCut A b u) = integerPoint ⁻¹' R :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, cgCut_valid hu ha (hR _ h)⟩⟩

/-- The new infimum is at least the old one and is still a lower bound on the integer
infimum. Neither feasible set needs to be finite or nonempty. -/
theorem cgCut_bounds (hR : ∀ x ∈ R, A *ᵥ x ≤ b) (hu : 0 ≤ u)
    (ha : u ᵥ* A ∈ Set.range integerPoint) (f : (n → ℝ) → ℝ) :
    optimalValue f R ≤ optimalValue f (R ∩ cgCut A b u) ∧
      optimalValue f (R ∩ cgCut A b u) ≤ optimalValue (f ∘ integerPoint) (integerPoint ⁻¹' R) := by
  refine ⟨le_optimalValue_iff.mpr fun _ hx => optimalValue_le f hx.1, ?_⟩
  rw [← integerPoint_preimage_inter_cgCut hR hu ha]
  exact le_optimalValue_iff.mpr fun _ hz => optimalValue_le f hz

/-- A valid cut preserves a relaxation of any finite list of integer candidates. -/
theorem IsIntegerRelaxation.inter_cgCut {S : Finset (n → ℤ)} (h : IsIntegerRelaxation S R)
    (hR : ∀ x ∈ R, A *ᵥ x ≤ b) (hu : 0 ≤ u) (ha : u ᵥ* A ∈ Set.range integerPoint) :
    IsIntegerRelaxation S (R ∩ cgCut A b u) :=
  fun z hz => ⟨h z hz, cgCut_valid hu ha (hR _ (h z hz))⟩

end Optimlib
