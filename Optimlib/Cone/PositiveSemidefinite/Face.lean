/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Face
public import Optimlib.Cone.PositiveSemidefinite.FaceMap
import Optimlib.Cone.PositiveSemidefinite.Jordan
import Optimlib.Algorithm.InteriorPoint.Semidefinite

/-!
# Faces of the positive semidefinite cone

An orthonormal column frame gives an exposed face. Conversely the positive eigenspace
of any relative interior point of a nonempty face gives coordinates for the whole face.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {U : Matrix ι κ ℝ}

/-- The orthogonal projector onto the complementary subspace is positive semidefinite. -/
theorem one_sub_psdLift_one_mem (hU : Uᵀ * U = 1) :
    1 - psdLift U 1 ∈ positiveSemidefiniteCone ι := by
  let W := (1 : SymmetricMatrix ι) - psdLift U 1
  have hw : W.toMatrix * W.toMatrix = W.toMatrix := by
    have hP : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc U Uᵀ U, hU, Matrix.mul_one]
    simp only [W, SymmetricMatrix.toMatrix_sub, SymmetricMatrix.toMatrix_one, toMatrix_psdLift,
      Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hP, sub_self, sub_zero]
  rw [mem_positiveSemidefiniteCone]
  simpa only [W.isHermitian.eq, hw] using Matrix.posSemidef_conjTranspose_mul_self W.toMatrix

/-- The complementary projector exposes precisely the matrices with range in `range U`. -/
theorem psdLift_image_eq_supportFace (hU : Uᵀ * U = 1) :
    psdLift U '' (positiveSemidefiniteCone κ : Set (SymmetricMatrix κ)) =
      (supportFace (positiveSemidefiniteCone ι) (1 - psdLift U 1) : Set (SymmetricMatrix ι)) := by
  rw [psdLift_image hU]
  ext X
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_supportFace]
  refine and_congr_right fun hX => ?_
  rw [range_mulVecLin_le_iff_projector_mul hU,
    SymmetricMatrix.inner_eq_zero_iff_mul_eq_zero (one_sub_psdLift_one_mem hU) hX,
    SymmetricMatrix.toMatrix_sub, SymmetricMatrix.toMatrix_one, toMatrix_psdLift,
    SymmetricMatrix.toMatrix_one, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
  exact eq_comm

/-- Every orthonormal lift of a PSD cone is exposed in the ambient PSD cone. -/
theorem psdLift_image_isExposed (hU : Uᵀ * U = 1) :
    IsExposed ℝ (positiveSemidefiniteCone ι : Set (SymmetricMatrix ι))
      (psdLift U '' (positiveSemidefiniteCone κ : Set (SymmetricMatrix κ))) := by
  rw [psdLift_image_eq_supportFace hU]
  apply supportFace_isExposed
  rw [innerDual_positiveSemidefiniteCone]
  exact one_sub_psdLift_one_mem hU

/-- The lifted PSD cone is a face, including for a frame with no columns. -/
theorem psdLift_image_isConeFace (hU : Uᵀ * U = 1) :
    IsConeFace (positiveSemidefiniteCone ι)
      (psdLift U '' (positiveSemidefiniteCone κ : Set (SymmetricMatrix κ))) :=
  ⟨(positiveSemidefiniteCone κ).convex.linear_image (psdLift U).toLinearMap,
    (psdLift_image_isExposed hU).isExtreme⟩

/-- A positive definite point in the reduced coordinates generates the whole lifted face. -/
theorem psdLift_image_eq_minimalFace (hU : Uᵀ * U = 1) {Z : SymmetricMatrix κ}
    (hZ : Z.toMatrix.PosDef) :
    psdLift U '' (positiveSemidefiniteCone κ : Set (SymmetricMatrix κ)) =
      minimalFace (positiveSemidefiniteCone ι) {psdLift U Z} := by
  apply (psdLift_image_isConeFace hU).eq_minimalFace_singleton
  rw [intrinsicInterior_image_linear _ (positiveSemidefiniteCone κ).convex]
  exact ⟨Z, interior_subset_intrinsicInterior (mem_interior_positiveSemidefiniteCone_iff.mpr hZ),
    rfl⟩

/-- Select the eigenvectors with strictly positive eigenvalues. Compression to their
span is positive definite and lifting back recovers the original PSD matrix. -/
theorem exists_psdCompress_posDef {X : SymmetricMatrix ι} (hX : X ∈ positiveSemidefiniteCone ι) :
    ∃ (s : Finset ι) (U : Matrix ι s ℝ), Uᵀ * U = 1 ∧
      (psdCompress U X).toMatrix.PosDef ∧ psdLift U (psdCompress U X) = X := by
  let d := X.isHermitian.eigenvalues
  let V := X.isHermitian.eigenvectorUnitary.val
  let s := Finset.univ.filter fun i => 0 < d i
  let U := V.submatrix id (Subtype.val : s → ι)
  have hV : Vᵀ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self X.isHermitian.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    unfold U
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hV,
      Matrix.submatrix_one _ Subtype.val_injective]
  let D := Matrix.diagonal fun i : s => d i
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i => (Finset.mem_filter.mp i.property).2
  let Z := SymmetricMatrix.ofMatrix D hD.isHermitian
  have hZX : psdLift U Z = X := by
    apply SymmetricMatrix.ext
    rw [toMatrix_psdLift]
    conv_rhs => rw [X.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    change U * D * Uᵀ = V * Matrix.diagonal d * Vᵀ
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, U, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort s (fun k => V i k * d k * V j k)]
    refine Finset.sum_subset (Finset.subset_univ s) fun k hk hks => ?_
    have hz : d k = 0 := le_antisymm (le_of_not_gt fun h => hks (Finset.mem_filter.mpr ⟨hk, h⟩))
      ((mem_positiveSemidefiniteCone_iff_eigenvalues_nonneg X).mp hX k)
    rw [hz, mul_zero, zero_mul]
  refine ⟨s, U, hU, ?_⟩
  rw [← hZX, psdCompress_psdLift hU]
  exact ⟨hD, rfl⟩

/-- Every nonempty PSD face is the exact image of a PSD cone on a subset of the indices.
The subset can be the whole index set. No closedness or coordinate alignment is assumed. -/
theorem IsConeFace.exists_psdLift {F : Set (SymmetricMatrix ι)}
    (hF : IsConeFace (positiveSemidefiniteCone ι) F) (hne : F.Nonempty) :
    ∃ (s : Finset ι) (U : Matrix ι s ℝ), Uᵀ * U = 1 ∧
      F = psdLift U '' (positiveSemidefiniteCone s : Set (SymmetricMatrix s)) := by
  obtain ⟨X, hi⟩ := Set.Nonempty.intrinsicInterior hF.1 hne
  obtain ⟨s, U, hU, hZ, hX⟩ := exists_psdCompress_posDef (hF.2.subset (intrinsicInterior_subset hi))
  refine ⟨s, U, hU, ?_⟩
  rw [hF.eq_minimalFace_singleton hi, psdLift_image_eq_minimalFace hU hZ, hX]

/-- In particular, every nonempty face of the real PSD cone is exposed. -/
theorem IsConeFace.isExposed_psd {F : Set (SymmetricMatrix ι)}
    (hF : IsConeFace (positiveSemidefiniteCone ι) F) (hne : F.Nonempty) :
    IsExposed ℝ (positiveSemidefiniteCone ι : Set (SymmetricMatrix ι)) F := by
  obtain ⟨s, U, hU, rfl⟩ := hF.exists_psdLift hne
  exact psdLift_image_isExposed hU

end Optimlib
