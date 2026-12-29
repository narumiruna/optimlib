/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.LogDet

/-!
# The matrix fractional function

For a positive definite matrix `X`, the epigraph of `xᵀ X⁻¹ x` is a block
positive semidefinite constraint. Its linear dependence on all three arguments
proves joint convexity in the vector and matrix.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace Optimlib

variable {ι : Type*}

/-- The block matrix with diagonal blocks `X` and `[t]` and last column `(x,t)`.
The index `Unit` contributes exactly one additional row and column. -/
def matrixFractionalBlock (x : EuclideanSpace ℝ ι) (X : SymmetricMatrix ι) (t : ℝ) :
    SymmetricMatrix (ι ⊕ Unit) :=
  SymmetricMatrix.ofMatrix
    (fromBlocks X.toMatrix (replicateCol Unit x.ofLp) (replicateCol Unit x.ofLp)ᴴ
      (diagonal fun _ => t))
    (X.isHermitian.fromBlocks rfl (isHermitian_diagonal _))

/-- The block construction preserves linear combinations, including heights. -/
theorem matrixFractionalBlock_linear (x y : EuclideanSpace ℝ ι) (X Y : SymmetricMatrix ι)
    (s t a b : ℝ) :
    matrixFractionalBlock (a • x + b • y) (a • X + b • Y) (a * s + b * t) =
      a • matrixFractionalBlock x X s + b • matrixFractionalBlock y Y t := by
  apply SymmetricMatrix.ext
  simp only [matrixFractionalBlock, SymmetricMatrix.toMatrix_ofMatrix,
    SymmetricMatrix.toMatrix_add, SymmetricMatrix.toMatrix_smul, fromBlocks_smul,
    fromBlocks_add, conjTranspose_replicateCol, star_trivial, diagonal_unique]
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The matrix fractional function on `X ≻ 0`. The real expression alone does not
encode the domain because matrix inversion is total in Lean. -/
def matrixFractional (x : EuclideanSpace ℝ ι) (X : SymmetricMatrix ι) : ℝ :=
  x.ofLp ⬝ᵥ X.toMatrix⁻¹ *ᵥ x.ofLp

/-- Schur complementation at the positive definite leading block gives a scalar test. -/
theorem matrixFractional_le_iff (x : EuclideanSpace ℝ ι) {X : SymmetricMatrix ι}
    (hX : X.toMatrix.PosDef) (t : ℝ) :
    matrixFractional x X ≤ t ↔ matrixFractionalBlock x X t ∈ positiveSemidefiniteCone _ := by
  let := hX.isUnit.invertible
  rw [mem_positiveSemidefiniteCone, matrixFractionalBlock, SymmetricMatrix.toMatrix_ofMatrix,
    hX.fromBlocks₁₁, Matrix.mul_assoc]
  have h : diagonal (fun _ : Unit => t) -
      (replicateCol Unit x.ofLp)ᴴ * (X.toMatrix⁻¹ * replicateCol Unit x.ofLp) =
      diagonal (fun _ : Unit => t - matrixFractional x X) := by
    rw [diagonal_unique, diagonal_unique, conjTranspose_replicateCol, star_trivial]
    rfl
  rw [h, posSemidef_diagonal_iff]
  simp [sub_nonneg]

/-- Joint convexity on the full vector space times the positive definite cone. -/
theorem convexOn_matrixFractional (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ConvexOn ℝ {p : EuclideanSpace ℝ ι × SymmetricMatrix ι | p.2.toMatrix.PosDef}
      (fun p => matrixFractional p.1 p.2) := by
  refine ⟨fun _ hx _ hy _ _ ha hb hab => convex_posDef ι hx hy ha hb hab, ?_⟩
  rintro ⟨x, X⟩ hx ⟨y, Y⟩ hy a b ha hb hab
  have h := convex_posDef ι (x := X) (y := Y) hx hy ha hb hab
  apply (matrixFractional_le_iff (a • x + b • y) h
    (a * matrixFractional x X + b * matrixFractional y Y)).mpr
  rw [matrixFractionalBlock_linear]
  exact (positiveSemidefiniteCone _).convex
    ((matrixFractional_le_iff x hx _).mp le_rfl) ((matrixFractional_le_iff y hy _).mp le_rfl)
    ha hb hab

end Optimlib
