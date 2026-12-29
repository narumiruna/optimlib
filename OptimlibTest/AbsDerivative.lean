/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Matrix absolute value: repeated, mixed, and zero eigenvalues
-/

set_option autoImplicit false

noncomputable section

open Optimlib.SymmetricMatrix Matrix

namespace Optimlib.Examples.AbsDerivative

/-- A rotating eigenframe, not a signed permutation. -/
def rotation : Matrix.unitaryGroup (Fin 2) ℝ :=
  ⟨!![3/5, -4/5; 4/5, 3/5], by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

/-- Eigenvalues `2,-1` in the rotated frame. -/
def rotated : SymmetricMatrix (Fin 2) :=
  ofMatrix !![2/25, 36/25; 36/25, 23/25] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

theorem rotated_frame : (inFrame rotation rotated).toMatrix = diagonal ![2, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toMatrix_inFrame, rotation, rotated, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]

/-- The square root and the reflected projection both have eigenvalues `2,1`
in this same frame, although `rotated` has a negative eigenvalue. -/
theorem rotated_square_root :
    let Y := (ofMatrix _ rotated.posSemidef_square.isHermitian).sqrt
    Y = (2 : ℝ) • rotated.posPart - rotated ∧ (inFrame rotation Y).toMatrix = diagonal ![2, 1] := by
  dsimp only
  rw [← spectralAbs_eq_sqrt, inFrame_spectralAbs rotated_frame]
  refine ⟨spectralAbs_eq_two_smul_posPart_sub _, ?_⟩
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- The opposite-sign coefficient `1/3` acts on the rotated perturbation,
not on the off-diagonal of the input, which is zero. -/
theorem rotated_frechet :
    let H := ofMatrix _ (isHermitian_diagonal (![1, -1] : Fin 2 → ℝ))
    (inFrame rotation (fderiv ℝ spectralAbs rotated H)).toMatrix 0 1 = -8/25 := by
  intro H
  have hd := (differentiableAt_spectralAbs_iff_of_frame rotated_frame).mpr
    (by intro i; fin_cases i <;> norm_num)
  rw [inFrame_fderiv_spectralAbs rotated_frame hd]
  norm_num [absDD, toMatrix_inFrame, rotation, H, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]

/-- A repeated negative root does not prevent differentiability. -/
theorem repeated_negative (H : SymmetricMatrix (Fin 3)) :
    let X := ofMatrix _ (isHermitian_diagonal (![-2, -2, 1] : Fin 3 → ℝ))
    DifferentiableAt ℝ spectralAbs X ∧ (fderiv ℝ spectralAbs X H).toMatrix 0 1 = -H.toMatrix 0 1 := by
  intro X
  have hX : (inFrame 1 X).toMatrix = diagonal ![-2, -2, 1] := by rw [inFrame_one]; rfl
  have hd := (differentiableAt_spectralAbs_iff_of_frame hX).mpr
    (by intro i; fin_cases i <;> norm_num)
  refine ⟨hd, ?_⟩
  simpa [Real.sign] using inFrame_fderiv_spectralAbs hX hd H 0 1

/-- The zero-dimensional matrix has no zero eigenvalue. -/
theorem empty_differentiable : DifferentiableAt ℝ spectralAbs (0 : SymmetricMatrix (Fin 0)) :=
  (differentiableAt_spectralAbs_iff _).mpr fun i => Fin.elim0 i

/-- A repeated positive eigenvalue, a two-dimensional kernel, and a negative root. -/
def d : Fin 5 → ℝ := ![2, 2, 0, 0, -1]

def base : SymmetricMatrix (Fin 5) := ofMatrix _ (isHermitian_diagonal d)

def perturbation : SymmetricMatrix (Fin 5) :=
  ofMatrix !![0, 3, 0, 0, 6; 3, 0, 0, 0, 0; 0, 0, 0, 2, 0; 0, 0, 2, 0, 0; 6, 0, 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem perturbation_matrix : perturbation.toMatrix =
    !![0, 3, 0, 0, 6; 3, 0, 0, 0, 0; 0, 0, 0, 2, 0; 0, 0, 2, 0, 0; 6, 0, 0, 0, 1] := rfl

theorem base_frame : (inFrame 1 base).toMatrix = diagonal d := by rw [inFrame_one]; rfl

/-- The repeated positive, mixed, and negative blocks have coefficients `1, 1/3, -1`. -/
theorem three_coefficients :
    let D := spectralAbsDirectionalDeriv base perturbation
    D.toMatrix 0 1 = 3 ∧ D.toMatrix 0 4 = 2 ∧ D.toMatrix 4 4 = -1 := by
  have h := inFrame_spectralAbsDirectionalDeriv base_frame perturbation
  simp only [inFrame_one] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [h 0 1 (by norm_num [d])]
    norm_num [d, perturbation_matrix, Real.sign]
  · rw [h 0 4 (by norm_num [d])]
    norm_num [d, perturbation_matrix, absDD]
  · rw [h 4 4 (by norm_num [d])]
    norm_num [d, perturbation_matrix, Real.sign]

abbrev K := {i // d i = 0}

def k₂ : K := ⟨2, by norm_num [d]⟩
def k₃ : K := ⟨3, by norm_num [d]⟩

theorem kernel_cases (i : K) : i = k₂ ∨ i = k₃ := by
  rcases i with ⟨i, hi⟩
  fin_cases i <;> first | exact .inl rfl | exact .inr rfl | norm_num [d] at hi

/-- Squaring the compressed perturbation `!![0,2;2,0]` gives `4 I`. -/
theorem compressed_abs :
    (kernelCompression d perturbation).spectralAbs = (2 : ℝ) • (1 : SymmetricMatrix K) := by
  have hu : (Finset.univ : Finset K) = {k₂, k₃} := by
    ext i
    simp [kernel_cases i]
  have hne : k₂ ≠ k₃ := by decide
  apply (spectralAbs_eq_iff _ _).mpr
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2), ?_⟩
  ext i j
  simp only [toMatrix_smul, toMatrix_one, Matrix.mul_apply, hu, Finset.sum_pair hne,
    toMatrix_kernelCompression, Matrix.submatrix_apply]
  rcases kernel_cases i with rfl | rfl <;> rcases kernel_cases j with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.one_apply, hne, Ne.symm hne, ↓reduceIte] <;>
    norm_num [k₂, k₃, perturbation_matrix]

/-- The two kernel derivatives coincide for opposite perturbations. -/
theorem kernel_even :
    kernelCompression d (spectralAbsDirectionalDeriv base perturbation) = (2 : ℝ) • 1 ∧
      kernelCompression d (spectralAbsDirectionalDeriv base (-perturbation)) = (2 : ℝ) • 1 := by
  constructor
  · simpa only [inFrame_one, compressed_abs] using
      kernelCompression_spectralAbsDirectionalDeriv base_frame perturbation
  · simpa only [inFrame_one, map_neg, spectralAbs_neg, compressed_abs] using
      kernelCompression_spectralAbsDirectionalDeriv base_frame (-perturbation)

/-- The compressed absolute value has a one-sided derivative `2 I` along the line. -/
theorem compressed_right_derivative :
    HasDerivWithinAt (fun t : ℝ => kernelCompression d (base + t • perturbation).spectralAbs)
      ((2 : ℝ) • 1) (Set.Ici 0) 0 := by
  rw [← kernel_even.1]
  exact (kernelCompression d).hasFDerivAt.comp_hasDerivWithinAt 0
    (hasDerivWithinAt_spectralAbs base perturbation)

/-- The kernel diagonal increases even though that entry of the direction is zero. -/
theorem not_entrywise :
    (spectralAbsDirectionalDeriv base perturbation).toMatrix 2 2 ≠ |perturbation.toMatrix 2 2| := by
  have he := congrArg (fun A : SymmetricMatrix K => A.toMatrix k₂ k₂) kernel_even.1
  norm_num [toMatrix_kernelCompression, k₂] at he
  norm_num [he, perturbation_matrix]

/-- A right derivative in every direction does not suffice for Fréchet differentiability. -/
theorem singular_not_differentiable : ¬ DifferentiableAt ℝ spectralAbs base := by
  intro h
  exact (differentiableAt_spectralAbs_iff_of_frame base_frame).mp h 2 (by norm_num [d])

end Optimlib.Examples.AbsDerivative

#print axioms Optimlib.SymmetricMatrix.spectralAbs
#print axioms Optimlib.SymmetricMatrix.toMatrix_spectralAbs
#print axioms Optimlib.SymmetricMatrix.posSemidef_square
#print axioms Optimlib.SymmetricMatrix.spectralAbs_eq_sqrt
#print axioms Optimlib.SymmetricMatrix.spectralAbs_eq_iff
#print axioms Optimlib.SymmetricMatrix.spectralAbs_mul_self
#print axioms Optimlib.SymmetricMatrix.spectralAbs_neg
#print axioms Optimlib.SymmetricMatrix.spectralAbs_one
#print axioms Optimlib.SymmetricMatrix.spectralAbs_zero
#print axioms Optimlib.SymmetricMatrix.spectralAbs_eq_two_smul_posPart_sub
#print axioms Optimlib.SymmetricMatrix.lipschitzWith_spectralAbs
#print axioms Optimlib.SymmetricMatrix.inFrame
#print axioms Optimlib.SymmetricMatrix.toMatrix_inFrame
#print axioms Optimlib.SymmetricMatrix.inFrame_one
#print axioms Optimlib.SymmetricMatrix.inFrame_apply_one
#print axioms Optimlib.SymmetricMatrix.inFrame_eigenvectorUnitary
#print axioms Optimlib.SymmetricMatrix.spectralAbs_inFrame
#print axioms Optimlib.SymmetricMatrix.inFrame_spectralAbs
#print axioms Optimlib.SymmetricMatrix.kernelCompression
#print axioms Optimlib.SymmetricMatrix.toMatrix_kernelCompression
#print axioms Optimlib.SymmetricMatrix.kernelCompression_one

#print axioms Optimlib.SymmetricMatrix.spectralAbsDirectionalDeriv
#print axioms Optimlib.SymmetricMatrix.absDD
#print axioms Optimlib.SymmetricMatrix.absDD_self
#print axioms Optimlib.SymmetricMatrix.absDD_of_ne
#print axioms Optimlib.SymmetricMatrix.absDD_eq
#print axioms Optimlib.SymmetricMatrix.tendsto_spectralAbsDirectionalDeriv_hadamard
#print axioms Optimlib.SymmetricMatrix.tendsto_spectralAbsDirectionalDeriv
#print axioms Optimlib.SymmetricMatrix.hasDerivWithinAt_spectralAbs
#print axioms Optimlib.SymmetricMatrix.inFrame_spectralAbsDirectionalDeriv
#print axioms Optimlib.SymmetricMatrix.kernelCompression_spectralAbsDirectionalDeriv
#print axioms Optimlib.SymmetricMatrix.hasFDerivAt_spectralAbs_iff
#print axioms Optimlib.SymmetricMatrix.fderiv_spectralAbs_apply
#print axioms Optimlib.SymmetricMatrix.differentiableAt_spectralAbs_iff_of_frame
#print axioms Optimlib.SymmetricMatrix.differentiableAt_spectralAbs_iff
#print axioms Optimlib.SymmetricMatrix.differentiableAt_spectralAbs_iff_det_ne_zero
#print axioms Optimlib.SymmetricMatrix.inFrame_fderiv_spectralAbs

#print axioms Optimlib.Examples.AbsDerivative.rotation
#print axioms Optimlib.Examples.AbsDerivative.rotated
#print axioms Optimlib.Examples.AbsDerivative.rotated_frame
#print axioms Optimlib.Examples.AbsDerivative.rotated_square_root
#print axioms Optimlib.Examples.AbsDerivative.rotated_frechet
#print axioms Optimlib.Examples.AbsDerivative.repeated_negative
#print axioms Optimlib.Examples.AbsDerivative.empty_differentiable
#print axioms Optimlib.Examples.AbsDerivative.d
#print axioms Optimlib.Examples.AbsDerivative.base
#print axioms Optimlib.Examples.AbsDerivative.perturbation
#print axioms Optimlib.Examples.AbsDerivative.perturbation_matrix
#print axioms Optimlib.Examples.AbsDerivative.base_frame
#print axioms Optimlib.Examples.AbsDerivative.three_coefficients
#print axioms Optimlib.Examples.AbsDerivative.K
#print axioms Optimlib.Examples.AbsDerivative.k₂
#print axioms Optimlib.Examples.AbsDerivative.k₃
#print axioms Optimlib.Examples.AbsDerivative.kernel_cases
#print axioms Optimlib.Examples.AbsDerivative.compressed_abs
#print axioms Optimlib.Examples.AbsDerivative.kernel_even
#print axioms Optimlib.Examples.AbsDerivative.compressed_right_derivative
#print axioms Optimlib.Examples.AbsDerivative.not_entrywise
#print axioms Optimlib.Examples.AbsDerivative.singular_not_differentiable
