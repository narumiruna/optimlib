/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

/-- Real symmetric matrices. A separate type fixes the Frobenius norm without choosing
one of the competing matrix norms for all matrices. -/
def SymmetricMatrix (ι : Type*) := ↥(selfAdjoint.submodule ℝ (Matrix ι ι ℝ))
  deriving AddCommGroup, Module ℝ

namespace SymmetricMatrix

variable {ι : Type*}

/-- The underlying real matrix. -/
def toMatrix (x : SymmetricMatrix ι) : Matrix ι ι ℝ := x.val

/-- Bundle a real symmetric matrix using Mathlib's Hermitian predicate. -/
def ofMatrix (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : SymmetricMatrix ι := ⟨A, hA⟩

theorem isHermitian (x : SymmetricMatrix ι) : x.toMatrix.IsHermitian := x.property

theorem isSymm (x : SymmetricMatrix ι) : x.toMatrix.IsSymm := x.isHermitian.isSymm

@[ext] theorem ext {x y : SymmetricMatrix ι} (h : x.toMatrix = y.toMatrix) : x = y :=
  Subtype.ext h

@[simp] theorem toMatrix_ofMatrix (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (ofMatrix A hA).toMatrix = A := rfl

@[simp] theorem ofMatrix_toMatrix (x : SymmetricMatrix ι) :
    ofMatrix x.toMatrix x.isHermitian = x := rfl

@[simp] theorem toMatrix_zero : (0 : SymmetricMatrix ι).toMatrix = 0 := rfl

@[simp] theorem toMatrix_add (x y : SymmetricMatrix ι) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl

@[simp] theorem toMatrix_neg (x : SymmetricMatrix ι) : (-x).toMatrix = -x.toMatrix := rfl

@[simp] theorem toMatrix_sub (x y : SymmetricMatrix ι) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl

@[simp] theorem toMatrix_smul (c : ℝ) (x : SymmetricMatrix ι) :
    (c • x).toMatrix = c • x.toMatrix := rfl

instance [DecidableEq ι] : One (SymmetricMatrix ι) := ⟨ofMatrix 1 Matrix.isHermitian_one⟩

@[simp] theorem toMatrix_one [DecidableEq ι] : (1 : SymmetricMatrix ι).toMatrix = 1 := rfl

variable [Fintype ι]

instance : FiniteDimensional ℝ (SymmetricMatrix ι) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(selfAdjoint.submodule ℝ (Matrix ι ι ℝ)))

open scoped Matrix.Norms.Frobenius in
noncomputable instance : NormedAddCommGroup (SymmetricMatrix ι) :=
  inferInstanceAs (NormedAddCommGroup ↥(selfAdjoint.submodule ℝ (Matrix ι ι ℝ)))

open scoped Matrix.Norms.Frobenius in
noncomputable instance : InnerProductSpace ℝ (SymmetricMatrix ι) where
  toNormedSpace := inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ (Matrix ι ι ℝ)))
  inner x y := (x.toMatrix * y.toMatrix).trace
  norm_sq_eq_re_inner x := by
    have h := Matrix.frobenius_norm_sq_eq_trace x.toMatrix
    rw [x.isHermitian.eq] at h
    exact h
  conj_inner_symm x y := Matrix.trace_mul_comm _ _
  add_left x y z := by rw [toMatrix_add, Matrix.add_mul, Matrix.trace_add]
  smul_left x y r := by
    rw [toMatrix_smul, Matrix.smul_mul, Matrix.trace_smul]
    rfl

instance : CompleteSpace (SymmetricMatrix ι) := FiniteDimensional.completeSpace ℝ _

/-- The Frobenius inner product reduces to the trace of the product by symmetry. -/
theorem inner_eq_trace (x y : SymmetricMatrix ι) :
    ⟪x, y⟫ = (x.toMatrix * y.toMatrix).trace := rfl

open scoped Matrix.Norms.Frobenius in
theorem norm_eq_frobenius (x : SymmetricMatrix ι) : ‖x‖ = ‖x.toMatrix‖ := rfl

@[fun_prop] theorem continuous_toMatrix : Continuous (toMatrix (ι := ι)) :=
  continuous_subtypeVal (p := fun A => A ∈ selfAdjoint.submodule ℝ (Matrix ι ι ℝ))

end SymmetricMatrix

variable (ι : Type*) [Fintype ι]

/-- The positive semidefinite matrices form a closed set in the Frobenius norm. -/
theorem isClosed_positiveSemidefiniteCone :
    IsClosed {x : SymmetricMatrix ι | x.toMatrix.PosSemidef} :=
  isClosed_setOfPred_posSemidef.preimage SymmetricMatrix.continuous_toMatrix

/-- The positive semidefinite cone in the space of real symmetric matrices. -/
def positiveSemidefiniteCone : ProperCone ℝ (SymmetricMatrix ι) where
  carrier := {x | x.toMatrix.PosSemidef}
  zero_mem' := Matrix.PosSemidef.zero
  add_mem' := fun hx hy => Matrix.PosSemidef.add hx hy
  smul_mem' c _ hx := Matrix.PosSemidef.smul hx c.val_nonneg
  isClosed' := isClosed_positiveSemidefiniteCone ι

theorem convex_positiveSemidefiniteCone :
    Convex ℝ {x : SymmetricMatrix ι | x.toMatrix.PosSemidef} :=
  (positiveSemidefiniteCone ι).convex

variable {ι}

@[simp] theorem mem_positiveSemidefiniteCone (x : SymmetricMatrix ι) :
    x ∈ positiveSemidefiniteCone ι ↔ x.toMatrix.PosSemidef := Iff.rfl

/-- A real symmetric matrix belongs to the cone exactly when all eigenvalues are nonnegative. -/
theorem mem_positiveSemidefiniteCone_iff_eigenvalues_nonneg [DecidableEq ι]
    (x : SymmetricMatrix ι) :
    x ∈ positiveSemidefiniteCone ι ↔ ∀ i, 0 ≤ x.isHermitian.eigenvalues i :=
  x.isHermitian.posSemidef_iff_eigenvalues_nonneg

/-- In an eigenbasis of `B`, the trace pairs its eigenvalues with the diagonal entries
of a positive semidefinite matrix. The product itself need not be symmetric. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  rw [hB.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle',
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  exact mul_nonneg (hA.conjTranspose_mul_mul_same hB.isHermitian.eigenvectorUnitary.val).diag_nonneg
    (hB.eigenvalues_nonneg i)

variable (ι)

/-- Outer products `v vᵀ` test all quadratic forms in the reverse implication. -/
theorem mem_positiveSemidefiniteCone_iff_inner_nonneg (x : SymmetricMatrix ι) :
    x ∈ positiveSemidefiniteCone ι ↔ ∀ y ∈ positiveSemidefiniteCone ι, 0 ≤ ⟪x, y⟫ := by
  simp only [mem_positiveSemidefiniteCone, SymmetricMatrix.inner_eq_trace]
  constructor
  · exact fun hx _ hy => trace_mul_nonneg_of_posSemidef hx hy
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg x.isHermitian fun v => ?_
    have hv := Matrix.posSemidef_vecMulVec_self_star v
    specialize h (SymmetricMatrix.ofMatrix _ hv.isHermitian) hv
    rwa [SymmetricMatrix.toMatrix_ofMatrix, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      dotProduct_comm] at h

/-- The positive semidefinite cone is self-dual for the Frobenius inner product. -/
theorem innerDual_positiveSemidefiniteCone :
    ProperCone.innerDual (positiveSemidefiniteCone ι : Set (SymmetricMatrix ι)) =
      positiveSemidefiniteCone ι := by
  apply ProperCone.ext
  intro x
  rw [ProperCone.mem_innerDual, mem_positiveSemidefiniteCone_iff_inner_nonneg ι x]
  simp only [SetLike.mem_coe, real_inner_comm _ x]

end Optimlib
