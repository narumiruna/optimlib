/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.LogDetBarrier
public import Optimlib.Cone.Symmetric.JordanPSD

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace MatrixOrder

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : SymmetricMatrix ι}

local notation "K" => (positiveSemidefiniteCone ι : Set (SymmetricMatrix ι))
local notation "J" => jordanProduct_isJordanProduct ι

theorem sdpLogBarrier_eq_neg_log_jordanDet [Nonempty ι] (hx : x ∈ interior K) :
    sdpLogBarrier x = ↑(-Real.log ((J).jordanDet x)) := by
  rw [jordanDet_eq_det, sdpLogBarrier_of_posDef (mem_interior_positiveSemidefiniteCone_iff.mp hx)]

theorem negLogDet_eq_neg_log_jordanDet [Nonempty ι] (hx : x ∈ interior K) :
    x.negLogDet = -Real.log ((J).jordanDet x) := by
  apply EReal.coe_injective
  rw [← sdpLogBarrier_eq_neg_log_jordanDet hx]
  exact (sdpLogBarrier_of_posDef (mem_interior_positiveSemidefiniteCone_iff.mp hx)).symm

theorem toMatrix_spectralMap_inv [Nonempty ι] (hx : x ∈ interior K) :
    ((J).spectralMap (·⁻¹) x).toMatrix = x.toMatrix⁻¹ := by
  have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
  rw [toMatrix_spectralMap, Matrix.nonsing_inv_eq_ringInverse]
  exact cfc_ringInverse_id _ hp.isUnit x.isHermitian

theorem gradient_negLogDet_eq_neg_spectralMap_inv [Nonempty ι] (hx : x ∈ interior K) :
    gradient negLogDet x = -(J).spectralMap (·⁻¹) x := by
  rw [gradient_negLogDet (mem_interior_positiveSemidefiniteCone_iff.mp hx)]
  exact congrArg Neg.neg (ext (toMatrix_spectralMap_inv hx).symm)

theorem logDetHessian_eq_quadraticRepresentation [Nonempty ι] (hx : x ∈ interior K)
    (d : SymmetricMatrix ι) :
    x.logDetHessian d = (J).quadraticRepresentation ((J).spectralMap (·⁻¹) x) d := by
  apply ext
  rw [toMatrix_logDetHessian, toMatrix_quadraticRepresentation, toMatrix_spectralMap_inv hx]

theorem negLogDet_degree [Nonempty ι] (hx : x ∈ interior K) :
    -⟪gradient negLogDet x, x⟫ = Fintype.card ι :=
  (conicBarrier_negLogDet ι).degree x hx

variable (ι) in
theorem conicBarrier_negLogDet_jordanRank [Nonempty ι] :
    ConicBarrier (J).squareCone negLogDet logDetHessian (J).jordanRank := by
  rw [squareCone_eq_positiveSemidefiniteCone, jordanRank_eq_card]
  exact conicBarrier_negLogDet ι

end Optimlib.SymmetricMatrix
