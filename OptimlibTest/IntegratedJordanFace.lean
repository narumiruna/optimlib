/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Compression, the Peirce one-space and projection on a singular PSD face
-/

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib.Examples.IntegratedJordanFace

open SymmetricMatrix

local notation "S₂" => SymmetricMatrix (Fin 2)
local notation "S₃" => SymmetricMatrix (Fin 3)
local notation "K₂" => positiveSemidefiniteCone (Fin 2)
local notation "K₃" => positiveSemidefiniteCone (Fin 3)

local notation "J" => jordanProduct_isJordanProduct (Fin 3)

noncomputable def U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
noncomputable def c : S₃ := psdLift U 1
def F : Set S₃ := {X | X ∈ K₃ ∧ X.toMatrix 2 2 = 0}

theorem orthonormal : Uᵀ * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem diagonal : c.toMatrix = Matrix.diagonal ![(1 : ℝ), 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, c, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem idempotent : jordanProduct c c = c := by
  apply SymmetricMatrix.ext
  rw [toMatrix_jordanProduct_self, diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

theorem complement_matrix : (1 - c).toMatrix = Matrix.diagonal ![(0 : ℝ), 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal, Matrix.diagonal_apply, Matrix.one_apply]

theorem pairing (X : S₃) : ⟪1 - c, X⟫ = X.toMatrix 2 2 := by
  rw [inner_eq_trace, complement_matrix]
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]

theorem lift_face : psdLift U '' (K₂ : Set S₂) = F := by
  rw [psdLift_image_eq_supportFace orthonormal]
  ext X
  change X ∈ supportFace K₃ (1 - c) ↔ _
  rw [mem_supportFace, pairing]
  rfl

theorem peirce_face : F = (K₃ : Set S₃) ∩ ((J).peirce c 1 : Set S₃) := by
  have he := (J).peirceFace_eq_supportFace idempotent
  rw [IsJordanProduct.peirceFace, squareCone_eq_positiveSemidefiniteCone] at he
  rw [he, ← lift_face, psdLift_image_eq_supportFace orthonormal]
  rfl

theorem compress_face : psdCompress U '' F = (K₂ : Set S₂) := by
  rw [← lift_face, Set.image_image]
  simp only [psdCompress_psdLift orthonormal, Set.image_id']

theorem strict_feasibility :
    F ∩ interior (K₃ : Set S₃) = ∅ ∧
    (1 : S₂) ∈ psdCompress U '' F ∩ interior (K₂ : Set S₂) := by
  rw [compress_face]
  have hi : (1 : S₂) ∈ interior (K₂ : Set S₂) :=
    mem_interior_positiveSemidefiniteCone_iff.mpr Matrix.PosDef.one
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun X h => ?_, interior_subset hi, hi⟩
  exact (mem_interior_positiveSemidefiniteCone_iff.mp h.2).diag_pos.ne' h.1.2

theorem lift_inner (X Y : S₂) : ⟪psdLift U X, psdLift U Y⟫ = ⟪X, Y⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_psdLift,
    psdCompress_psdLift orthonormal]

/-- Complementarity is preserved, even though the image misses the interior. -/
theorem lift_projection (X : S₂) :
    coneProjection K₃ (psdLift U X) = psdLift U (coneProjection K₂ X) := by
  let Y := coneProjection K₂ X
  have h : coneProjection K₂ (Y - (Y - X)) = Y := by rw [sub_sub_cancel]
  rw [coneProjection_sub_eq_iff, innerDual_positiveSemidefiniteCone] at h
  have he : coneProjection K₃ (psdLift U Y - psdLift U (Y - X)) = psdLift U Y := by
    rw [coneProjection_sub_eq_iff, innerDual_positiveSemidefiniteCone, lift_inner]
    exact ⟨psdLift_mem _ h.1, psdLift_mem _ h.2.1, h.2.2⟩
  rwa [← map_sub, sub_sub_cancel] at he

noncomputable def Z : S₂ :=
  ofMatrix !![1, 3; 3, 1] (by ext i j; fin_cases i <;> fin_cases j <;> simp)

noncomputable def gram (v : Fin 2 → ℝ) : S₂ :=
  ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star v).isHermitian

noncomputable def P : S₂ := (2 : ℝ) • gram ![1, 1]

theorem positive_part : Z.posPart = P := by
  let R := gram ![1, -1]
  have hP : P ∈ K₂ :=
    (Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hR : R ∈ K₂ := Matrix.posSemidef_vecMulVec_self_star _
  have he : Z = P - R := by
    apply SymmetricMatrix.ext
    rw [show Z.toMatrix = !![1, 3; 3, 1] from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, R, gram, Matrix.vecMulVec_apply]
  rw [← coneProjection_positiveSemidefiniteCone_eq_posPart, he, coneProjection_sub_eq_iff,
    innerDual_positiveSemidefiniteCone]
  refine ⟨hP, hR, ?_⟩
  norm_num [inner_eq_trace, P, R, gram, Matrix.trace_fin_two, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Fin.sum_univ_two]

theorem full_projection :
    coneProjection K₃ (psdLift U Z) = psdLift U (psdCompress U (psdLift U Z)).posPart ∧
      (psdLift U Z).posPart.toMatrix = !![2, 2, 0; 2, 2, 0; 0, 0, 0] := by
  rw [psdCompress_psdLift orthonormal,
    ← coneProjection_positiveSemidefiniteCone_eq_posPart (psdLift U Z),
    lift_projection, coneProjection_positiveSemidefiniteCone_eq_posPart, positive_part]
  refine ⟨rfl, ?_⟩
  ext i j
  simp only [toMatrix_psdLift, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [U, P, gram, Matrix.vecMulVec_apply]

end Optimlib.Examples.IntegratedJordanFace

#print axioms Optimlib.Examples.IntegratedJordanFace.U
#print axioms Optimlib.Examples.IntegratedJordanFace.c
#print axioms Optimlib.Examples.IntegratedJordanFace.F
#print axioms Optimlib.Examples.IntegratedJordanFace.orthonormal
#print axioms Optimlib.Examples.IntegratedJordanFace.diagonal
#print axioms Optimlib.Examples.IntegratedJordanFace.idempotent
#print axioms Optimlib.Examples.IntegratedJordanFace.complement_matrix
#print axioms Optimlib.Examples.IntegratedJordanFace.pairing
#print axioms Optimlib.Examples.IntegratedJordanFace.lift_face
#print axioms Optimlib.Examples.IntegratedJordanFace.peirce_face
#print axioms Optimlib.Examples.IntegratedJordanFace.compress_face
#print axioms Optimlib.Examples.IntegratedJordanFace.strict_feasibility
#print axioms Optimlib.Examples.IntegratedJordanFace.lift_inner
#print axioms Optimlib.Examples.IntegratedJordanFace.lift_projection
#print axioms Optimlib.Examples.IntegratedJordanFace.Z
#print axioms Optimlib.Examples.IntegratedJordanFace.gram
#print axioms Optimlib.Examples.IntegratedJordanFace.P
#print axioms Optimlib.Examples.IntegratedJordanFace.positive_part
#print axioms Optimlib.Examples.IntegratedJordanFace.full_projection
