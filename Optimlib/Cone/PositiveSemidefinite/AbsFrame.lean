/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.PositiveSemidefinite.Spectral
import Optimlib.Analysis.Averaged

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralAbs (X : SymmetricMatrix ι) : SymmetricMatrix ι :=
  ofMatrix (CFC.abs X.toMatrix) (CFC.abs_nonneg _).posSemidef.isHermitian

@[simp] theorem toMatrix_spectralAbs (X : SymmetricMatrix ι) :
    X.spectralAbs.toMatrix = CFC.abs X.toMatrix := rfl

omit [DecidableEq ι] in
theorem posSemidef_square (X : SymmetricMatrix ι) : (X.toMatrix * X.toMatrix).PosSemidef := by
  simpa only [X.isHermitian.eq] using posSemidef_conjTranspose_mul_self X.toMatrix

theorem spectralAbs_eq_sqrt (X : SymmetricMatrix ι) :
    X.spectralAbs = (ofMatrix _ X.posSemidef_square.isHermitian).sqrt := by
  apply ext
  rw [toMatrix_sqrt_of_mem X.posSemidef_square, toMatrix_spectralAbs, CFC.abs,
    Matrix.star_eq_conjTranspose, X.isHermitian.eq, toMatrix_ofMatrix]

theorem spectralAbs_eq_iff (X Y : SymmetricMatrix ι) :
    X.spectralAbs = Y ↔ Y.toMatrix.PosSemidef ∧ Y.toMatrix * Y.toMatrix = X.toMatrix * X.toMatrix := by
  rw [spectralAbs_eq_sqrt]
  exact sqrt_eq_iff X.posSemidef_square Y

theorem spectralAbs_mul_self (X : SymmetricMatrix ι) :
    X.spectralAbs.toMatrix * X.spectralAbs.toMatrix = X.toMatrix * X.toMatrix :=
  ((spectralAbs_eq_iff X _).mp rfl).2

@[simp] theorem spectralAbs_neg (X : SymmetricMatrix ι) : (-X).spectralAbs = X.spectralAbs :=
  ext (CFC.abs_neg _)

@[simp] theorem spectralAbs_one : (1 : SymmetricMatrix ι).spectralAbs = 1 := ext CFC.abs_one

@[simp] theorem spectralAbs_zero : (0 : SymmetricMatrix ι).spectralAbs = 0 := ext CFC.abs_zero

theorem spectralAbs_eq_two_smul_posPart_sub (X : SymmetricMatrix ι) :
    X.spectralAbs = (2 : ℝ) • X.posPart - X := by
  apply ext
  rw [toMatrix_sub, toMatrix_smul, toMatrix_posPart,
    ← CFC.halfAbsAddSelf_eq_posPart X.toMatrix X.isHermitian, CFC.halfAbsAddSelf, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, add_sub_cancel_right]
  rfl

theorem lipschitzWith_spectralAbs : LipschitzWith 1 (spectralAbs (ι := ι)) := by
  have hf : IsFirmlyNonexpansive (posPart (ι := ι)) := by
    intro X Y
    rw [real_inner_comm, ← coneProjection_positiveSemidefiniteCone_eq_posPart,
      ← coneProjection_positiveSemidefiniteCone_eq_posPart]
    exact coneProjection_norm_sub_sq_le_inner _ _ _
  rw [show spectralAbs (ι := ι) = fun X => X.posPart + X.posPart - X by
    funext X; rw [spectralAbs_eq_two_smul_posPart_sub, two_smul]]
  exact isFirmlyNonexpansive_iff_reflection.mp hf

private theorem frame_mul (U : Matrix.unitaryGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    (star U.val * A * U.val) * (star U.val * B * U.val) = star U.val * (A * B) * U.val := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U.val, U.property.2,
    Matrix.mul_one, Matrix.mul_assoc (star U.val) A]

def inFrame (U : Matrix.unitaryGroup ι ℝ) : SymmetricMatrix ι →ₗᵢ[ℝ] SymmetricMatrix ι where
  toFun X := ofMatrix _ (isHermitian_conjTranspose_mul_mul U.val X.isHermitian)
  map_add' X Y := by
    apply ext
    simp only [toMatrix_ofMatrix, toMatrix_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply ext
    simp only [toMatrix_ofMatrix, toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_eq_trace, inner_eq_trace]
    change ((star U.val * X.toMatrix * U.val) * (star U.val * X.toMatrix * U.val)).trace = _
    rw [frame_mul, Matrix.trace_mul_cycle, U.property.2, Matrix.one_mul]

theorem toMatrix_inFrame (U : Matrix.unitaryGroup ι ℝ) (X : SymmetricMatrix ι) :
    (inFrame U X).toMatrix = star U.val * X.toMatrix * U.val := rfl

@[simp] theorem inFrame_one (X : SymmetricMatrix ι) : inFrame 1 X = X := by
  apply ext
  simp [toMatrix_inFrame]

@[simp] theorem inFrame_apply_one (U : Matrix.unitaryGroup ι ℝ) : inFrame U 1 = 1 := by
  apply ext
  rw [toMatrix_inFrame, toMatrix_one, Matrix.mul_one, U.property.1]

theorem inFrame_eigenvectorUnitary (X : SymmetricMatrix ι) :
    (inFrame X.isHermitian.eigenvectorUnitary X).toMatrix = diagonal X.isHermitian.eigenvalues := by
  rw [toMatrix_inFrame]
  simpa only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
    X.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

theorem spectralAbs_inFrame (U : Matrix.unitaryGroup ι ℝ) (X : SymmetricMatrix ι) :
    (inFrame U X).spectralAbs = inFrame U X.spectralAbs := by
  apply (spectralAbs_eq_iff _ _).mpr
  refine ⟨(CFC.abs_nonneg X.toMatrix).posSemidef.conjTranspose_mul_mul_same U.val, ?_⟩
  rw [toMatrix_inFrame, toMatrix_inFrame, frame_mul, frame_mul, spectralAbs_mul_self]

theorem inFrame_spectralAbs {U : Matrix.unitaryGroup ι ℝ} {X : SymmetricMatrix ι} {d : ι → ℝ}
    (hU : (inFrame U X).toMatrix = diagonal d) :
    (inFrame U X.spectralAbs).toMatrix = diagonal fun i => |d i| := by
  rw [← spectralAbs_inFrame]
  have hp : (diagonal fun i => |d i|).PosSemidef := PosSemidef.diagonal fun i => abs_nonneg _
  suffices (inFrame U X).spectralAbs = ofMatrix _ hp.isHermitian from congrArg toMatrix this
  apply (spectralAbs_eq_iff _ _).mpr
  refine ⟨hp, ?_⟩
  simp only [toMatrix_ofMatrix, hU, diagonal_mul_diagonal, abs_mul_abs_self]

def kernelCompression (d : ι → ℝ) : SymmetricMatrix ι →L[ℝ] SymmetricMatrix {i // d i = 0} :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => ofMatrix _ (X.isHermitian.submatrix Subtype.val)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [DecidableEq ι] in
theorem toMatrix_kernelCompression (d : ι → ℝ) (X : SymmetricMatrix ι) :
    (kernelCompression d X).toMatrix = X.toMatrix.submatrix Subtype.val Subtype.val := rfl

@[simp] theorem kernelCompression_one (d : ι → ℝ) : kernelCompression d 1 = 1 :=
  ext (Matrix.submatrix_one _ Subtype.val_injective)

end Optimlib.SymmetricMatrix
