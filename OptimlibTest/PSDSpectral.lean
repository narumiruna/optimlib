/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

namespace Optimlib.Examples

section PSDSpectral

local notation "S" => SymmetricMatrix (Fin 2)

/-- Both eigenvalues of the square root are two. -/
theorem psd_sqrt_repeated : ((4 : ℝ) • (1 : S)).sqrt = (2 : ℝ) • (1 : S) := by
  have h : (4 : ℝ) • (1 : S) ∈ positiveSemidefiniteCone (Fin 2) :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 4)
  apply (SymmetricMatrix.sqrt_eq_iff h _).mpr
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2), ?_⟩
  norm_num [Matrix.smul_mul, smul_smul]

open scoped MatrixOrder in
/-- Truncating the eigenvalues of an indefinite matrix also changes its diagonal. -/
theorem psd_projection_off_diagonal :
    let x : S := SymmetricMatrix.ofMatrix !![0, 2; 2, 0] (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (coneProjection (positiveSemidefiniteCone (Fin 2)) x).toMatrix = !![1, 1; 1, 1] := by
  intro x
  have hx : x.toMatrix = !![0, 2; 2, 0] := rfl
  have hsq : star x.toMatrix * x.toMatrix = ((4 : ℝ) • (1 : S)).toMatrix := by
    rw [Matrix.star_eq_conjTranspose, x.isHermitian.eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hx, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have h : (4 : ℝ) • (1 : S) ∈ positiveSemidefiniteCone (Fin 2) :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 4)
  rw [coneProjection_positiveSemidefiniteCone_eq_posPart, SymmetricMatrix.toMatrix_posPart,
    ← CFC.halfAbsAddSelf_eq_posPart x.toMatrix x.isHermitian, CFC.halfAbsAddSelf, CFC.abs, hsq,
    ← SymmetricMatrix.toMatrix_sqrt_of_mem h, psd_sqrt_repeated]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hx, Matrix.one_apply]

end PSDSpectral

end Optimlib.Examples

#print axioms Optimlib.SymmetricMatrix.posPart
#print axioms Optimlib.SymmetricMatrix.toMatrix_posPart
#print axioms Optimlib.SymmetricMatrix.posPart_mem
#print axioms Optimlib.coneProjection_positiveSemidefiniteCone_eq_posPart
#print axioms Optimlib.toMatrix_coneProjection_positiveSemidefiniteCone
#print axioms Optimlib.SymmetricMatrix.sqrt
#print axioms Optimlib.SymmetricMatrix.toMatrix_sqrt
#print axioms Optimlib.SymmetricMatrix.sqrt_mem
#print axioms Optimlib.SymmetricMatrix.toMatrix_sqrt_of_mem
#print axioms Optimlib.SymmetricMatrix.sqrt_eq_iff
#print axioms Optimlib.SymmetricMatrix.existsUnique_sqrt
#print axioms Optimlib.Examples.psd_sqrt_repeated
#print axioms Optimlib.Examples.psd_projection_off_diagonal
