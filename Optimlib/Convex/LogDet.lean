/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Optimlib.Cone.PositiveSemidefinite.Spectral

/-!
# Convexity of the negative log determinant

Congruence by the positive inverse square root sends the base point to the identity.
The scalar inequality `log r ≤ r - 1` then gives a supporting affine function at
any positive definite matrix, without assuming simultaneous diagonalization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib

/-- The cone of positive definite real symmetric matrices is convex. -/
theorem convex_posDef (ι : Type*) : Convex ℝ {x : SymmetricMatrix ι | x.toMatrix.PosDef} := by
  intro x hx y hy a b ha hb hab
  change x.toMatrix.PosDef at hx
  change y.toMatrix.PosDef at hy
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hy
  · exact (hx.smul h).add_posSemidef (hy.posSemidef.smul hb)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SymmetricMatrix

variable {x y : SymmetricMatrix ι}

/-- The real-valued objective. Its domain constraint is `x.toMatrix.PosDef`. -/
def negLogDet (x : SymmetricMatrix ι) : ℝ := -Real.log x.toMatrix.det

/-- The positive square root of the inverse on the positive definite cone. -/
def invSqrt (x : SymmetricMatrix ι) : SymmetricMatrix ι := (ofMatrix _ x.isHermitian.inv).sqrt

theorem invSqrt_mul_invSqrt (hx : x.toMatrix.PosDef) :
    x.invSqrt.toMatrix * x.invSqrt.toMatrix = x.toMatrix⁻¹ := by
  have h : ofMatrix _ x.isHermitian.inv ∈ positiveSemidefiniteCone ι := hx.inv.posSemidef
  exact ((sqrt_eq_iff h _).mp rfl).2

theorem posDef_invSqrt (hx : x.toMatrix.PosDef) : x.invSqrt.toMatrix.PosDef := by
  have h : x.invSqrt.toMatrix.PosSemidef := (ofMatrix _ x.isHermitian.inv).sqrt_mem
  apply h.posDef_iff_det_ne_zero.mpr
  intro he
  have hd := hx.inv.det_pos
  rw [← invSqrt_mul_invSqrt hx, Matrix.det_mul, he, zero_mul] at hd
  exact lt_irrefl _ hd

/-- Congruence `Y ↦ X⁻¹ᐟ² Y X⁻¹ᐟ²`, linear in the matrix being normalized. -/
def normalize (x : SymmetricMatrix ι) : SymmetricMatrix ι →L[ℝ] SymmetricMatrix ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ofMatrix (x.invSqrt.toMatrix * y.toMatrix * x.invSqrt.toMatrix) (by
      simpa only [x.invSqrt.isHermitian.eq] using
        Matrix.isHermitian_conjTranspose_mul_mul x.invSqrt.toMatrix y.isHermitian)
    map_add' := by
      intro y z
      apply ext
      simp only [toMatrix_ofMatrix, toMatrix_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' := by
      intro a y
      apply ext
      simp only [toMatrix_ofMatrix, toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
        RingHom.id_apply] }

theorem toMatrix_normalize (x y : SymmetricMatrix ι) :
    (x.normalize y).toMatrix = x.invSqrt.toMatrix * y.toMatrix * x.invSqrt.toMatrix := rfl

theorem normalize_self (hx : x.toMatrix.PosDef) : x.normalize x = 1 := by
  apply ext
  apply (posDef_invSqrt hx).isUnit.mul_left_cancel
  rw [toMatrix_normalize, toMatrix_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    invSqrt_mul_invSqrt hx, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne'),
    Matrix.one_mul, Matrix.mul_one]

theorem posDef_normalize_iff (hx : x.toMatrix.PosDef) (y : SymmetricMatrix ι) :
    (x.normalize y).toMatrix.PosDef ↔ y.toMatrix.PosDef := by
  simpa only [Matrix.star_eq_conjTranspose, x.invSqrt.isHermitian.eq, toMatrix_normalize] using
    Matrix.IsUnit.posDef_star_left_conjugate_iff (x := y.toMatrix) (posDef_invSqrt hx).isUnit

theorem posSemidef_normalize_iff (hx : x.toMatrix.PosDef) (y : SymmetricMatrix ι) :
    (x.normalize y).toMatrix.PosSemidef ↔ y.toMatrix.PosSemidef := by
  simpa only [Matrix.star_eq_conjTranspose, x.invSqrt.isHermitian.eq, toMatrix_normalize] using
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := y.toMatrix) (posDef_invSqrt hx).isUnit

theorem trace_normalize (hx : x.toMatrix.PosDef) (y : SymmetricMatrix ι) :
    (x.normalize y).toMatrix.trace = (x.toMatrix⁻¹ * y.toMatrix).trace := by
  rw [toMatrix_normalize, Matrix.trace_mul_cycle, invSqrt_mul_invSqrt hx]

theorem det_normalize (hx : x.toMatrix.PosDef) (y : SymmetricMatrix ι) :
    (x.normalize y).toMatrix.det = y.toMatrix.det / x.toMatrix.det := by
  rw [toMatrix_normalize, Matrix.det_mul, Matrix.det_mul, mul_comm _ y.toMatrix.det,
    mul_assoc, ← Matrix.det_mul, invSqrt_mul_invSqrt hx, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, div_eq_mul_inv]

/-- The supporting inequality at the identity, summed over the positive eigenvalues. -/
theorem log_det_le_trace_sub_card (hx : x.toMatrix.PosDef) :
    Real.log x.toMatrix.det ≤ x.toMatrix.trace - Fintype.card ι := by
  rw [x.isHermitian.det_eq_prod_eigenvalues, x.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hx.eigenvalues_pos i).ne')]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Real.log_le_sub_one_of_pos (hx.eigenvalues_pos i))

/-- The slope at `X` is the linear functional `D ↦ -tr(X⁻¹ D)`. -/
theorem negLogDet_support (hx : x.toMatrix.PosDef) (hy : y.toMatrix.PosDef) :
    x.negLogDet - (x.toMatrix⁻¹ * (y - x).toMatrix).trace ≤ y.negLogDet := by
  have h := log_det_le_trace_sub_card ((posDef_normalize_iff hx y).mpr hy)
  rw [det_normalize hx, Real.log_div hy.det_pos.ne' hx.det_pos.ne', trace_normalize hx] at h
  rw [negLogDet, negLogDet, toMatrix_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne'), Matrix.trace_one]
  linarith

end SymmetricMatrix

/-- The negative log determinant is convex on the positive definite cone. -/
theorem convexOn_negLogDet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ConvexOn ℝ {x : SymmetricMatrix ι | x.toMatrix.PosDef} SymmetricMatrix.negLogDet := by
  refine ⟨convex_posDef ι, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z.toMatrix.PosDef := convex_posDef ι hx hy ha hb hab
  have h := add_le_add (mul_le_mul_of_nonneg_left (SymmetricMatrix.negLogDet_support hz hx) ha)
    (mul_le_mul_of_nonneg_left (SymmetricMatrix.negLogDet_support hz hy) hb)
  have he : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have ht := congrArg (fun w : SymmetricMatrix ι => (z.toMatrix⁻¹ * w.toMatrix).trace) he
  simp only [SymmetricMatrix.toMatrix_add, SymmetricMatrix.toMatrix_smul,
    SymmetricMatrix.toMatrix_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_zero,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at ht
  change z.negLogDet ≤ a * x.negLogDet + b * y.negLogDet
  linarith only [h, ht, congrArg (· * z.negLogDet) hab]

end Optimlib
