/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.OrthantBarrier
public import Optimlib.Cone.Symmetric.JordanOrthant

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}

local notation "D" => interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι))
local notation "J" => orthantJordanProduct_isJordanProduct ι

theorem lpLogBarrier_eq_neg_log_jordanDet [Nonempty ι] (hx : x ∈ D) :
    lpLogBarrier x = -Real.log ((J).jordanDet x) := by
  rw [lpLogBarrier, orthant_jordanDet, Real.log_prod]
  exact fun i _ => ((mem_interior_nonnegOrthant x).mp hx i).ne'

theorem gradient_lpLogBarrier_eq_neg_spectralMap_inv [Nonempty ι] (hx : x ∈ D) :
    gradient lpLogBarrier x = -(J).spectralMap (·⁻¹) x := by
  refine PiLp.ext fun i => ?_
  rw [gradient_lpLogBarrier_apply ((mem_interior_nonnegOrthant x).mp hx),
    PiLp.neg_apply, orthant_spectralMap_apply]

theorem lpBarrierHessian_eq_quadraticRepresentation [Nonempty ι] (hx : x ∈ D)
    (d : EuclideanSpace ℝ ι) :
    lpBarrierHessian x d = (J).quadraticRepresentation ((J).spectralMap (·⁻¹) x) d := by
  refine PiLp.ext fun i => ?_
  rw [lpBarrierHessian_apply, orthant_quadraticRepresentation_apply, orthant_spectralMap_apply]
  have hi := (mem_interior_nonnegOrthant x).mp hx i
  field_simp

theorem lpLogBarrier_degree [Nonempty ι] (hx : x ∈ D) :
    -⟪gradient lpLogBarrier x, x⟫ = Fintype.card ι :=
  (orthantBarrier ι).degree x hx

variable (ι) in
theorem orthantBarrier_jordanRank [Nonempty ι] :
    ConicBarrier (J).squareCone lpLogBarrier lpBarrierHessian (J).jordanRank := by
  rw [orthant_squareCone, orthant_jordanRank]
  exact orthantBarrier ι

end Optimlib
