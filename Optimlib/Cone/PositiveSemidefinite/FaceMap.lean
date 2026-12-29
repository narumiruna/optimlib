/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.PositiveSemidefinite.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rectangular coordinates for semidefinite faces

Lifting and compression are adjoint for the trace pairing. With orthonormal columns,
lifting identifies the smaller PSD cone with matrices supported on the column space.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Congruence by a rectangular matrix, from column coordinates to ambient coordinates. -/
noncomputable def psdLift (U : Matrix ι κ ℝ) : SymmetricMatrix κ →L[ℝ] SymmetricMatrix ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Z => SymmetricMatrix.ofMatrix (U * Z.toMatrix * Uᵀ) (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose U Z.isHermitian)
    map_add' := by
      intro Z W
      apply SymmetricMatrix.ext
      simp only [SymmetricMatrix.toMatrix_ofMatrix, SymmetricMatrix.toMatrix_add,
        Matrix.mul_add, Matrix.add_mul]
    map_smul' := by
      intro a Z
      apply SymmetricMatrix.ext
      simp only [RingHom.id_apply, SymmetricMatrix.toMatrix_ofMatrix,
        SymmetricMatrix.toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul] }

/-- Restrict the quadratic form to vectors of the form `U v`. -/
noncomputable def psdCompress (U : Matrix ι κ ℝ) : SymmetricMatrix ι →L[ℝ] SymmetricMatrix κ :=
  psdLift Uᵀ

@[simp] theorem toMatrix_psdLift (U : Matrix ι κ ℝ) (Z : SymmetricMatrix κ) :
    (psdLift U Z).toMatrix = U * Z.toMatrix * Uᵀ := rfl

@[simp] theorem toMatrix_psdCompress (U : Matrix ι κ ℝ) (X : SymmetricMatrix ι) :
    (psdCompress U X).toMatrix = Uᵀ * X.toMatrix * U := by
  rw [psdCompress, toMatrix_psdLift, Matrix.transpose_transpose]

/-- Cyclic invariance of the trace identifies the adjoint of the lift. -/
theorem adjoint_psdLift (U : Matrix ι κ ℝ) : (psdLift U).adjoint = psdCompress U := by
  refine ContinuousLinearMap.ext fun X => ext_inner_right ℝ fun Z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, SymmetricMatrix.inner_eq_trace,
    SymmetricMatrix.inner_eq_trace, toMatrix_psdLift, toMatrix_psdCompress,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]

/-- The lift is the trace adjoint of compression. -/
theorem adjoint_psdCompress (U : Matrix ι κ ℝ) : (psdCompress U).adjoint = psdLift U := by
  rw [← adjoint_psdLift, ContinuousLinearMap.adjoint_adjoint]

/-- The lift preserves positive semidefiniteness, including for rank-deficient `U`. -/
theorem psdLift_mem (U : Matrix ι κ ℝ) {Z : SymmetricMatrix κ}
    (hZ : Z ∈ positiveSemidefiniteCone κ) : psdLift U Z ∈ positiveSemidefiniteCone ι := by
  rw [mem_positiveSemidefiniteCone, toMatrix_psdLift]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    ((mem_positiveSemidefiniteCone Z).mp hZ).mul_mul_conjTranspose_same U

/-- Compression preserves positive semidefiniteness. -/
theorem psdCompress_mem (U : Matrix ι κ ℝ) {X : SymmetricMatrix ι}
    (hX : X ∈ positiveSemidefiniteCone ι) : psdCompress U X ∈ positiveSemidefiniteCone κ := by
  rw [mem_positiveSemidefiniteCone, toMatrix_psdCompress]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    ((mem_positiveSemidefiniteCone X).mp hX).conjTranspose_mul_mul_same U

/-- In a PSD matrix a zero diagonal entry forces its entire column to vanish. -/
theorem psd_apply_eq_zero_of_diag_eq_zero {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    {i : ι} (hi : X i i = 0) (j : ι) : X j i = 0 := by
  classical
  have h : X *ᵥ Pi.single i 1 = 0 := hX.dotProduct_mulVec_zero_iff.mp (by
    rw [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hi])
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h j

/-- The lift from zero column coordinates produces only the zero matrix. -/
theorem psdLift_eq_zero_of_isEmpty [IsEmpty κ] (U : Matrix ι κ ℝ) (Z : SymmetricMatrix κ) :
    psdLift U Z = 0 := by
  ext i j
  simp [Matrix.mul_apply]

/-- Lifting after compression recovers a symmetric matrix fixed by `U Uᵀ` on the left. -/
theorem psdLift_psdCompress (U : Matrix ι κ ℝ) {X : SymmetricMatrix ι}
    (hX : U * Uᵀ * X.toMatrix = X.toMatrix) : psdLift U (psdCompress U X) = X := by
  have hX' : X.toMatrix * (U * Uᵀ) = X.toMatrix := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, X.isSymm.eq] using
      congrArg Matrix.transpose hX
  apply SymmetricMatrix.ext
  rw [toMatrix_psdLift, toMatrix_psdCompress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX,
    Matrix.mul_assoc, hX']

variable [DecidableEq κ] {U : Matrix ι κ ℝ}

/-- With orthonormal columns, compression is a left inverse to lifting. -/
theorem psdCompress_psdLift (hU : Uᵀ * U = 1) (Z : SymmetricMatrix κ) :
    psdCompress U (psdLift U Z) = Z := by
  apply SymmetricMatrix.ext
  rw [toMatrix_psdCompress, toMatrix_psdLift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- A matrix has range in the column space exactly when the column projector fixes it. -/
theorem range_mulVecLin_le_iff_projector_mul (hU : Uᵀ * U = 1) (X : Matrix ι ι ℝ) :
    LinearMap.range X.mulVecLin ≤ LinearMap.range U.mulVecLin ↔ U * Uᵀ * X = X := by
  constructor
  · intro h
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, hw⟩ := h (LinearMap.mem_range_self X.mulVecLin v)
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, ← hw,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hU, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

/-- The exact PSD image is specified by a column-space constraint; no closure is needed. -/
theorem psdLift_image (hU : Uᵀ * U = 1) :
    psdLift U '' (positiveSemidefiniteCone κ : Set (SymmetricMatrix κ)) =
      {X | X ∈ positiveSemidefiniteCone ι ∧
        LinearMap.range X.toMatrix.mulVecLin ≤ LinearMap.range U.mulVecLin} := by
  ext X
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨psdLift_mem U hZ, ?_⟩
    rw [toMatrix_psdLift, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro ⟨hX, hr⟩
    exact ⟨psdCompress U X, psdCompress_mem U hX,
      psdLift_psdCompress U ((range_mulVecLin_le_iff_projector_mul hU _).mp hr)⟩

end Optimlib
