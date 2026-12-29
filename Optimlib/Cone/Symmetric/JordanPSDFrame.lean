/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Quadratic
public import Optimlib.Cone.PositiveSemidefinite.Jordan
public import Optimlib.Cone.PositiveSemidefinite.Spectral
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-!
# Jordan frames of real symmetric matrices

An orthonormal basis yields a frame of rank-one projectors. Applying this to
an eigenbasis identifies Jordan spectral maps with matrix functional calculus,
including repeated eigenvalues and the empty matrix.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped MatrixOrder RealInnerProductSpace

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic representation acts by matrix congruence, without commutativity. -/
theorem toMatrix_quadraticRepresentation (a x : SymmetricMatrix ι) :
    ((jordanProduct_isJordanProduct ι).quadraticRepresentation a x).toMatrix =
      a.toMatrix * x.toMatrix * a.toMatrix := by
  simp only [IsJordanProduct.quadraticRepresentation_eq, LinearMap.sub_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, IsJordanProduct.leftMul_apply,
    toMatrix_sub, toMatrix_smul, toMatrix_jordanProduct_self, toMatrix_jordanProduct,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  module

omit [DecidableEq ι] in
/-- The matrix trace of an idempotent counts the dimensions of its range. -/
theorem trace_eq_rank_of_idempotent {x : SymmetricMatrix ι} (hx : jordanProduct x x = x) :
    x.toMatrix.trace = x.toMatrix.rank := by
  have he : IsIdempotentElem x.toMatrix.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul,
      ← toMatrix_jordanProduct_self, hx]
  rw [← Matrix.trace_mulVecLin_eq, (LinearMap.IsIdempotentElem.isProj_range _ he).trace,
    Matrix.finrank_range_mulVecLin]

omit [DecidableEq ι] in
private theorem eq_zero_of_rank_zero {x : SymmetricMatrix ι} (hx : jordanProduct x x = x)
    (hr : x.toMatrix.rank = 0) : x = 0 := by
  have he : ‖x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_trace, ← toMatrix_jordanProduct_self,
      hx, trace_eq_rank_of_idempotent hx, hr, Nat.cast_zero]
  simpa using he

/-- A rank-one projector cannot split into two nonzero idempotents. -/
theorem primitive_of_rank_one {x : SymmetricMatrix ι} (hx : jordanProduct x x = x)
    (hr : x.toMatrix.rank = 1) : (jordanProduct_isJordanProduct ι).Primitive x := by
  refine ⟨fun he => ?_, hx, fun u v hu hv _ he => ?_⟩
  · simp [he] at hr
  · have hs := trace_eq_rank_of_idempotent hx
    rw [hr, he, toMatrix_add, Matrix.trace_add, trace_eq_rank_of_idempotent hu,
      trace_eq_rank_of_idempotent hv] at hs
    have ht : u.toMatrix.rank + v.toMatrix.rank = 1 := by exact_mod_cast hs
    exact (show u.toMatrix.rank = 0 ∨ v.toMatrix.rank = 0 by omega).imp
      (eq_zero_of_rank_zero hu) (eq_zero_of_rank_zero hv)

/-- Orthogonal projector onto column `i` of an orthogonal matrix `U`. -/
def columnProjector (U : Matrix.unitaryGroup ι ℝ) (i : ι) : SymmetricMatrix ι :=
  ofMatrix (Unitary.conjStarAlgAut ℝ _ U (Matrix.single i i 1))
    (Matrix.isHermitian_mul_mul_conjTranspose U.val (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]))

/-- In the column coordinates the projector is the diagonal matrix unit. -/
theorem toMatrix_columnProjector (U : Matrix.unitaryGroup ι ℝ) (i : ι) :
    (columnProjector U i).toMatrix = Unitary.conjStarAlgAut ℝ _ U (Matrix.single i i 1) := rfl

/-- The entries are the pairwise products of the column entries. -/
theorem columnProjector_apply (U : Matrix.unitaryGroup ι ℝ) (i j k : ι) :
    (columnProjector U i).toMatrix j k = U.val j i * U.val k i := by
  rw [toMatrix_columnProjector, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
    Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
  · simp

private theorem columnProjector_idempotent (U : Matrix.unitaryGroup ι ℝ) (i : ι) :
    jordanProduct (columnProjector U i) (columnProjector U i) = columnProjector U i := by
  apply ext
  rw [toMatrix_jordanProduct_self, toMatrix_columnProjector, ← map_mul,
    Matrix.single_mul_single_same, one_mul]

/-- Every column projector has matrix rank one. -/
theorem rank_columnProjector (U : Matrix.unitaryGroup ι ℝ) (i : ι) :
    (columnProjector U i).toMatrix.rank = 1 := by
  have he := trace_eq_rank_of_idempotent (columnProjector_idempotent U i)
  rw [toMatrix_columnProjector, Matrix.trace_map', Matrix.trace_single_eq_same] at he
  rw [toMatrix_columnProjector]
  exact_mod_cast he.symm

/-- Spectral sums in a given basis are orthogonal conjugates of diagonal matrices. -/
theorem toMatrix_sum_columnProjector (U : Matrix.unitaryGroup ι ℝ) (a : ι → ℝ) :
    (∑ i, a i • columnProjector U i).toMatrix =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal a) := by
  have hsum (f : ι → SymmetricMatrix ι) : (∑ i, f i).toMatrix = ∑ i, (f i).toMatrix :=
    Submodule.coe_sum (selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) f Finset.univ
  rw [hsum, ← Matrix.sum_single_eq_diagonal, map_sum]
  simp only [toMatrix_smul, toMatrix_columnProjector, ← map_smul, Matrix.smul_single,
    smul_eq_mul, mul_one]

/-- Any orthonormal column basis gives a Jordan frame. -/
theorem columnProjector_jordanFrame (U : Matrix.unitaryGroup ι ℝ) :
    (jordanProduct_isJordanProduct ι).JordanFrame (columnProjector U) := by
  have hp (i : ι) := primitive_of_rank_one (columnProjector_idempotent U i)
    (rank_columnProjector U i)
  refine ⟨⟨fun i => (hp i).ne_zero, columnProjector_idempotent U, ?_, ?_⟩, hp⟩
  · intro i j hij
    apply ext
    rw [toMatrix_jordanProduct, toMatrix_columnProjector, toMatrix_columnProjector,
      ← map_mul, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, map_zero, add_zero, smul_zero,
      toMatrix_zero]
  · apply ext
    simpa using toMatrix_sum_columnProjector U (fun _ => 1)

/-- The matrix spectral theorem, expressed in the Jordan frame of eigenprojectors. -/
theorem eq_sum_columnProjector (x : SymmetricMatrix ι) :
    x = ∑ i, x.isHermitian.eigenvalues i • columnProjector x.isHermitian.eigenvectorUnitary i := by
  apply ext
  rw [toMatrix_sum_columnProjector]
  exact x.isHermitian.spectral_theorem

/-- Among idempotents, primitivity is equivalent to matrix rank one. -/
theorem primitive_iff_rank_one {x : SymmetricMatrix ι} (hx : jordanProduct x x = x) :
    (jordanProduct_isJordanProduct ι).Primitive x ↔ x.toMatrix.rank = 1 := by
  refine ⟨fun hp => ?_, primitive_of_rank_one hx⟩
  let U := x.isHermitian.eigenvectorUnitary
  let a := x.isHermitian.eigenvalues
  have ha : a ≠ 0 := fun h => hp.ne_zero (ext (x.isHermitian.eigenvalues_eq_zero_iff.mp h))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hc := (columnProjector_jordanFrame U).toSpectralIdempotents
  have he : jordanProduct (columnProjector U i) x = a i • columnProjector U i := by
    conv_lhs => rw [eq_sum_columnProjector x]
    exact hc.prod_sum a i
  have he' := congrArg (jordanProduct (columnProjector U i)) hx
  rw [he] at he'
  conv_lhs at he' => rw [eq_sum_columnProjector x, hc.prod_sum_sum, hc.prod_sum]
  have hai : a i = 1 := (mul_eq_left₀ (show a i ≠ 0 from hi)).mp
    (smul_left_injective ℝ (hc.ne_zero i) he')
  rw [hai, one_smul, jordanProduct_comm] at he
  have heq := hp.eq_of_peirce_one (hc.idem i) (hc.ne_zero i)
    ((jordanProduct_isJordanProduct ι).mem_peirce_one.mpr he)
  rw [← heq, rank_columnProjector]

/-- Arbitrary Jordan spectral functions coincide with matrix functional calculus. -/
theorem toMatrix_spectralMap (f : ℝ → ℝ) (x : SymmetricMatrix ι) :
    ((jordanProduct_isJordanProduct ι).spectralMap f x).toMatrix = cfc f x.toMatrix := by
  rw [(jordanProduct_isJordanProduct ι).spectralMap_eq_sum f
    (columnProjector_jordanFrame _).toSpectralIdempotents (eq_sum_columnProjector x),
    toMatrix_sum_columnProjector, x.isHermitian.cfc_eq]
  rfl

end Optimlib.SymmetricMatrix
