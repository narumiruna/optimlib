/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Trace
public import Optimlib.Cone.Symmetric.JordanPSDFrame
public import Optimlib.Cone.Symmetric.Projection

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectralMap_sqrt (x : SymmetricMatrix ι) :
    (jordanProduct_isJordanProduct ι).spectralMap Real.sqrt x = x.sqrt :=
  ext (toMatrix_spectralMap Real.sqrt x)

variable (ι) in
theorem squareCone_eq_positiveSemidefiniteCone :
    (jordanProduct_isJordanProduct ι).squareCone = positiveSemidefiniteCone ι := by
  apply ProperCone.ext
  intro x
  rw [(jordanProduct_isJordanProduct ι).mem_squareCone]
  constructor
  · rintro ⟨u, rfl⟩
    exact jordanProduct_self_mem u
  · intro hx
    refine ⟨x.sqrt, ext ?_⟩
    rw [toMatrix_jordanProduct_self]
    exact ((sqrt_eq_iff hx _).mp rfl).2

theorem coneProjection_squareCone_eq_posPart (x : SymmetricMatrix ι) :
    coneProjection (jordanProduct_isJordanProduct ι).squareCone x = x.posPart := by
  rw [squareCone_eq_positiveSemidefiniteCone, coneProjection_positiveSemidefiniteCone_eq_posPart]

theorem spectralMap_posPart (x : SymmetricMatrix ι) :
    (jordanProduct_isJordanProduct ι).spectralMap (fun t => max t 0) x = x.posPart := by
  rw [← IsJordanProduct.coneProjection_squareCone, coneProjection_squareCone_eq_posPart]

theorem coneProjection_squareCone_sub_eq_iff_mul_eq_zero {x y : SymmetricMatrix ι}
    (hx : x ∈ positiveSemidefiniteCone ι) (hy : y ∈ positiveSemidefiniteCone ι) :
    coneProjection (jordanProduct_isJordanProduct ι).squareCone (x - y) = x ↔
      x.toMatrix * y.toMatrix = 0 := by
  rw [IsJordanProduct.coneProjection_squareCone_sub_eq_iff, squareCone_eq_positiveSemidefiniteCone,
    and_iff_right hx, and_iff_right hy, jordanProduct_eq_zero_iff_mul_eq_zero hx hy]

variable (ι) in
theorem jordanRank_eq_card :
    (jordanProduct_isJordanProduct ι).jordanRank = Fintype.card ι :=
  (columnProjector_jordanFrame (1 : Matrix.unitaryGroup ι ℝ)).jordanRank_eq

theorem jordanSpectrum_eq_eigenvalues (x : SymmetricMatrix ι) :
    (jordanProduct_isJordanProduct ι).jordanSpectrum x =
      Finset.univ.val.map x.isHermitian.eigenvalues :=
  (columnProjector_jordanFrame _).jordanSpectrum_eq (eq_sum_columnProjector x)

theorem jordanTrace_eq_trace (x : SymmetricMatrix ι) :
    (jordanProduct_isJordanProduct ι).jordanTrace x = x.toMatrix.trace := by
  rw [(columnProjector_jordanFrame _).jordanTrace_eq_sum (eq_sum_columnProjector x)]
  exact x.isHermitian.trace_eq_sum_eigenvalues.symm

theorem jordanTrace_jordanProduct (x y : SymmetricMatrix ι) :
    (jordanProduct_isJordanProduct ι).jordanTrace (jordanProduct x y) = ⟪x, y⟫ := by
  rw [jordanTrace_eq_trace, ← (jordanProduct_isJordanProduct ι).inner_unit x y,
    inner_eq_trace, toMatrix_one, Matrix.mul_one]

theorem jordanDet_eq_det (x : SymmetricMatrix ι) :
    (jordanProduct_isJordanProduct ι).jordanDet x = x.toMatrix.det := by
  rw [(columnProjector_jordanFrame _).jordanDet_eq_prod (eq_sum_columnProjector x)]
  exact x.isHermitian.det_eq_prod_eigenvalues.symm

end Optimlib.SymmetricMatrix
