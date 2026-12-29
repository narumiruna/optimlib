/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.LogDetBarrier
public import Optimlib.Cone.Symmetric.JordanPSD

/-!
# Jordan formulas for the PSD log barrier

On the positive definite cone the determinant and the trace pairing both have
scale one. The Hessian acts by congruence, also on directions that do not
commute with the base point.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace MatrixOrder

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : SymmetricMatrix ι}

local notation "K" => (positiveSemidefiniteCone ι : Set (SymmetricMatrix ι))
local notation "J" => jordanProduct_isJordanProduct ι

/-- The extended SDP barrier is finite and agrees with the Jordan formula in the interior. -/
theorem sdpLogBarrier_eq_neg_log_jordanDet [Nonempty ι] (hx : x ∈ interior K) :
    sdpLogBarrier x = ↑(-Real.log ((J).jordanDet x)) := by
  rw [jordanDet_eq_det, sdpLogBarrier_of_posDef (mem_interior_positiveSemidefiniteCone_iff.mp hx)]

/-- The real-valued barrier has logarithmic coefficient one. -/
theorem negLogDet_eq_neg_log_jordanDet [Nonempty ι] (hx : x ∈ interior K) :
    x.negLogDet = -Real.log ((J).jordanDet x) := by
  apply EReal.coe_injective
  rw [← sdpLogBarrier_eq_neg_log_jordanDet hx]
  exact (sdpLogBarrier_of_posDef (mem_interior_positiveSemidefiniteCone_iff.mp hx)).symm

/-- On the interior the spectral reciprocal is the ordinary matrix inverse. -/
theorem toMatrix_spectralMap_inv [Nonempty ι] (hx : x ∈ interior K) :
    ((J).spectralMap (·⁻¹) x).toMatrix = x.toMatrix⁻¹ := by
  have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
  rw [toMatrix_spectralMap, Matrix.nonsing_inv_eq_ringInverse]
  exact cfc_ringInverse_id _ hp.isUnit x.isHermitian

/-- The gradient for the Frobenius pairing is minus the Jordan reciprocal. -/
theorem gradient_negLogDet_eq_neg_spectralMap_inv [Nonempty ι] (hx : x ∈ interior K) :
    gradient negLogDet x = -(J).spectralMap (·⁻¹) x := by
  rw [gradient_negLogDet (mem_interior_positiveSemidefiniteCone_iff.mp hx)]
  exact congrArg Neg.neg (ext (toMatrix_spectralMap_inv hx).symm)

/-- The Hessian in any symmetric direction is the quadratic representation of the reciprocal. -/
theorem logDetHessian_eq_quadraticRepresentation [Nonempty ι] (hx : x ∈ interior K)
    (d : SymmetricMatrix ι) :
    x.logDetHessian d = (J).quadraticRepresentation ((J).spectralMap (·⁻¹) x) d := by
  apply ext
  rw [toMatrix_logDetHessian, toMatrix_quadraticRepresentation, toMatrix_spectralMap_inv hx]

/-- The barrier degree equals the number of matrix rows. -/
theorem negLogDet_degree [Nonempty ι] (hx : x ∈ interior K) :
    -⟪gradient negLogDet x, x⟫ = Fintype.card ι :=
  (conicBarrier_negLogDet ι).degree x hx

variable (ι) in
/-- The existing conic barrier on the Jordan square cone has degree equal to the Jordan rank. -/
theorem conicBarrier_negLogDet_jordanRank [Nonempty ι] :
    ConicBarrier (J).squareCone negLogDet logDetHessian (J).jordanRank := by
  rw [squareCone_eq_positiveSemidefiniteCone, jordanRank_eq_card]
  exact conicBarrier_negLogDet ι

end Optimlib.SymmetricMatrix
