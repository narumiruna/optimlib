/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan
public import Optimlib.Cone.PositiveSemidefinite.Basic
import Mathlib.Analysis.Matrix.Order

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι]

open scoped MatrixOrder Matrix in
/-- For positive semidefinite matrices, a zero trace pairing forces the entire product
to vanish. For `A = PᴴP` and `B = QᴴQ`, the pairing is the squared Frobenius norm of `PQᴴ`. -/
theorem trace_mul_eq_zero_iff_of_posSemidef {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace = 0 ↔ A * B = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.trace_zero]⟩
  obtain ⟨P, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Q, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hpq : P * Qᴴ = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    rw [Matrix.trace_mul_cycle'] at h
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ P, hpq, Matrix.mul_zero, Matrix.zero_mul]

namespace SymmetricMatrix

/-- The Jordan product of real symmetric matrices is the symmetrized product `(AB + BA)/2`. -/
noncomputable def jordanProduct (x y : SymmetricMatrix ι) : SymmetricMatrix ι :=
  ofMatrix ((2 : ℝ)⁻¹ • (x.toMatrix * y.toMatrix + y.toMatrix * x.toMatrix)) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, x.isHermitian.eq, y.isHermitian.eq,
      add_comm])

@[simp] theorem toMatrix_jordanProduct (x y : SymmetricMatrix ι) :
    (jordanProduct x y).toMatrix =
      (2 : ℝ)⁻¹ • (x.toMatrix * y.toMatrix + y.toMatrix * x.toMatrix) := rfl

theorem toMatrix_jordanProduct_self (x : SymmetricMatrix ι) :
    (jordanProduct x x).toMatrix = x.toMatrix * x.toMatrix := by
  rw [toMatrix_jordanProduct, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

/-- A Jordan square is positive semidefinite. -/
theorem jordanProduct_self_mem (x : SymmetricMatrix ι) :
    jordanProduct x x ∈ positiveSemidefiniteCone ι := by
  rw [mem_positiveSemidefiniteCone, toMatrix_jordanProduct_self]
  simpa only [x.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self x.toMatrix

theorem jordanProduct_comm (x y : SymmetricMatrix ι) : jordanProduct x y = jordanProduct y x := by
  apply ext
  rw [toMatrix_jordanProduct, toMatrix_jordanProduct, add_comm]

theorem jordanProduct_add_left (x y z : SymmetricMatrix ι) :
    jordanProduct (x + y) z = jordanProduct x z + jordanProduct y z := by
  apply ext
  simp only [toMatrix_add, toMatrix_jordanProduct, Matrix.add_mul, Matrix.mul_add,
    add_add_add_comm, smul_add]

theorem jordanProduct_smul_left (a : ℝ) (x y : SymmetricMatrix ι) :
    jordanProduct (a • x) y = a • jordanProduct x y := by
  apply ext
  rw [toMatrix_jordanProduct, toMatrix_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    smul_comm, toMatrix_smul, toMatrix_jordanProduct]

@[simp] theorem jordanProduct_one [DecidableEq ι] (x : SymmetricMatrix ι) :
    jordanProduct x 1 = x := by
  apply ext
  rw [toMatrix_jordanProduct, toMatrix_one, Matrix.mul_one, Matrix.one_mul, ← two_smul ℝ,
    inv_smul_smul₀ two_ne_zero]

@[simp] theorem one_jordanProduct [DecidableEq ι] (x : SymmetricMatrix ι) :
    jordanProduct 1 x = x := by
  rw [jordanProduct_comm, jordanProduct_one]

theorem jordanProduct_jordan_identity (x y : SymmetricMatrix ι) :
    jordanProduct (jordanProduct x y) (jordanProduct x x) =
      jordanProduct x (jordanProduct y (jordanProduct x x)) := by
  apply ext
  simp only [toMatrix_jordanProduct_self, toMatrix_jordanProduct, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← smul_add]
  rw [add_add_add_comm]

/-- Cyclic invariance of the trace gives compatibility with the Frobenius inner product. -/
theorem jordanProduct_inner (x y z : SymmetricMatrix ι) :
    ⟪jordanProduct x y, z⟫ = ⟪x, jordanProduct y z⟫ := by
  simp only [inner_eq_trace, toMatrix_jordanProduct, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle' x.toMatrix z.toMatrix y.toMatrix]

/-- The symmetrized matrix product and the identity matrix satisfy the Jordan laws. -/
theorem jordanProduct_isJordanProduct (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsJordanProduct (jordanProduct (ι := ι)) 1 where
  add_left := jordanProduct_add_left
  smul_left := jordanProduct_smul_left
  comm := jordanProduct_comm
  unit_right := jordanProduct_one
  jordan_identity := jordanProduct_jordan_identity
  inner := jordanProduct_inner

theorem jordanProduct_self_inner_one [DecidableEq ι] (x : SymmetricMatrix ι) :
    ⟪jordanProduct x x, 1⟫ = ‖x‖ ^ 2 :=
  (jordanProduct_isJordanProduct ι).inner_square_unit x

/-- Orthogonality in the positive semidefinite cone is equivalent to a zero matrix product. -/
theorem inner_eq_zero_iff_mul_eq_zero {x y : SymmetricMatrix ι}
    (hx : x ∈ positiveSemidefiniteCone ι) (hy : y ∈ positiveSemidefiniteCone ι) :
    ⟪x, y⟫ = 0 ↔ x.toMatrix * y.toMatrix = 0 :=
  trace_mul_eq_zero_iff_of_posSemidef hx hy

/-- In the positive semidefinite cone the Jordan and ordinary products vanish together. -/
theorem jordanProduct_eq_zero_iff_mul_eq_zero {x y : SymmetricMatrix ι}
    (hx : x ∈ positiveSemidefiniteCone ι) (hy : y ∈ positiveSemidefiniteCone ι) :
    jordanProduct x y = 0 ↔ x.toMatrix * y.toMatrix = 0 := by
  classical
  constructor
  · intro h
    rw [← inner_eq_zero_iff_mul_eq_zero hx hy, ← (jordanProduct_isJordanProduct ι).inner_unit,
      h, inner_zero_left]
  · intro h
    have hyx := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, x.isHermitian.eq, y.isHermitian.eq, Matrix.conjTranspose_zero]
      at hyx
    apply ext
    rw [toMatrix_jordanProduct, h, hyx, add_zero, smul_zero, toMatrix_zero]

end SymmetricMatrix

end Optimlib
