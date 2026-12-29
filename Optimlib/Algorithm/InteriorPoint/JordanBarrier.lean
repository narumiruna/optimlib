/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.JordanOrthantBarrier
public import Optimlib.Algorithm.InteriorPoint.JordanPSDBarrier
public import Optimlib.Algorithm.InteriorPoint.JordanSOCBarrier

/-!
# Matching barrier degree to the ambient inner product

A gradient scaled by `b` times the negative spectral inverse has degree
`b * ‖e‖²`. This uses the given inner product, not a replacement by the
canonical trace pairing.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)
  {x : E}

/-- The inverse pairing is insensitive to the normalization of the individual
spectral idempotents and to multiplicities. -/
theorem IsJordanProduct.inner_spectralMap_inv (hx : x ∈ interior (h.squareCone : Set E)) :
    ⟪h.spectralMap (·⁻¹) x, x⟫ = ‖e‖ ^ 2 := by
  obtain ⟨n, c, a, hc, he⟩ := h.exists_spectralIdempotents x
  have hp := (h.mem_interior_squareCone_iff_pos hc he).mp hx
  have hm : prod (h.spectralMap (·⁻¹) x) x = e := by
    rw [h.spectralMap_eq_sum _ hc he, he, hc.prod_sum_sum]
    simpa only [inv_mul_cancel₀ (hp _).ne', one_smul] using hc.sum_eq
  rw [← h.inner_unit, hm, real_inner_self_eq_norm_sq]

/-- It suffices to verify the scaled gradient at a single interior point. -/
theorem ConicBarrier.degree_eq_of_spectralGradient {φ : E → ℝ} {H : E → E →L[ℝ] E}
    {ν b : ℝ} (hc : ConicBarrier h.squareCone φ H ν)
    (hx : x ∈ interior (h.squareCone : Set E))
    (hg : gradient φ x = -b • h.spectralMap (·⁻¹) x) :
    ν = b * ‖e‖ ^ 2 := by
  rw [← hc.degree x hx, hg, real_inner_smul_left, h.inner_spectralMap_inv hx,
    neg_mul, neg_neg]

end Optimlib
