/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Operators

/-!
# Orthogonal Jordan idempotents

A complete system can have non-primitive members. Coordinates multiply pointwise
in its span, whether or not the ambient product is associative.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E}

/-- A finite family of nonzero, pairwise orthogonal idempotents summing to the unit. -/
structure SpectralIdempotents (h : IsJordanProduct prod e) {ι : Type*} [Fintype ι]
    (c : ι → E) : Prop where
  ne_zero (i : ι) : c i ≠ 0
  idem (i : ι) : prod (c i) (c i) = c i
  orthogonal {i j : ι} : i ≠ j → prod (c i) (c j) = 0
  sum_eq : ∑ i, c i = e

variable {h : IsJordanProduct prod e} {ι : Type*} [Fintype ι] {c : ι → E}

/-- Multiplication by one of the idempotents selects its term. -/
theorem SpectralIdempotents.prod_sum (hc : h.SpectralIdempotents c) (a : ι → ℝ) (i : ι) :
    prod (c i) (∑ j, a j • c j) = a i • c i := by
  rw [← h.leftMul_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [map_smul, leftMul_apply, hc.idem]
  · intro j _ hji
    rw [map_smul, leftMul_apply, hc.orthogonal hji.symm, smul_zero]

/-- The product of two expansions in the same family multiplies their coefficients. -/
theorem SpectralIdempotents.prod_sum_sum (hc : h.SpectralIdempotents c) (a b : ι → ℝ) :
    prod (∑ i, a i • c i) (∑ j, b j • c j) = ∑ i, (a i * b i) • c i := by
  rw [h.comm, ← h.leftMul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, leftMul_apply, h.comm, hc.prod_sum, mul_smul]

end Optimlib.IsJordanProduct
