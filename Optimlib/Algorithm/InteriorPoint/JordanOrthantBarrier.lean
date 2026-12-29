/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.OrthantBarrier
public import Optimlib.Cone.Symmetric.JordanOrthant

/-!
# Jordan formulas for the orthant logarithmic barrier

On the strictly positive orthant the value and derivatives have scale one
for the canonical determinant and Euclidean inner product. The conic barrier
requires a nonempty index type so that its degree is positive.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}

local notation "D" => interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι))
local notation "J" => orthantJordanProduct_isJordanProduct ι

/-- The sum of negative logarithms is minus the log of the Jordan determinant. -/
theorem lpLogBarrier_eq_neg_log_jordanDet [Nonempty ι] (hx : x ∈ D) :
    lpLogBarrier x = -Real.log ((J).jordanDet x) := by
  rw [lpLogBarrier, orthant_jordanDet, Real.log_prod]
  exact fun i _ => ((mem_interior_nonnegOrthant x).mp hx i).ne'

/-- The orthant gradient is the negative spectral reciprocal. -/
theorem gradient_lpLogBarrier_eq_neg_spectralMap_inv [Nonempty ι] (hx : x ∈ D) :
    gradient lpLogBarrier x = -(J).spectralMap (·⁻¹) x := by
  refine PiLp.ext fun i => ?_
  rw [gradient_lpLogBarrier_apply ((mem_interior_nonnegOrthant x).mp hx),
    PiLp.neg_apply, orthant_spectralMap_apply]

/-- The Hessian applies the quadratic representation of the reciprocal to any direction. -/
theorem lpBarrierHessian_eq_quadraticRepresentation [Nonempty ι] (hx : x ∈ D)
    (d : EuclideanSpace ℝ ι) :
    lpBarrierHessian x d = (J).quadraticRepresentation ((J).spectralMap (·⁻¹) x) d := by
  refine PiLp.ext fun i => ?_
  rw [lpBarrierHessian_apply, orthant_quadraticRepresentation_apply, orthant_spectralMap_apply]
  have hi := (mem_interior_nonnegOrthant x).mp hx i
  field_simp

/-- The barrier degree is the number of coordinates. -/
theorem lpLogBarrier_degree [Nonempty ι] (hx : x ∈ D) :
    -⟪gradient lpLogBarrier x, x⟫ = Fintype.card ι :=
  (orthantBarrier ι).degree x hx

variable (ι) in
/-- The existing LP barrier on the Jordan square cone has degree equal to the Jordan rank. -/
theorem orthantBarrier_jordanRank [Nonempty ι] :
    ConicBarrier (J).squareCone lpLogBarrier lpBarrierHessian (J).jordanRank := by
  rw [orthant_squareCone, orthant_jordanRank]
  exact orthantBarrier ι

end Optimlib
