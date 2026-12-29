/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.ConicBarrier
public import Optimlib.Algorithm.InteriorPoint.LogDetDerivative

/-!
# The negative log determinant as a conic barrier

The local norm is the Frobenius norm after normalization. For a positive
semidefinite matrix this is bounded by its trace. The same inequality controls
both the mixed derivative (using the square of a symmetric matrix) and Dikin
containment (using rank-one tests).
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib

namespace SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : SymmetricMatrix ι}

/-- The nonnegative eigenvalues have Euclidean norm at most their sum. -/
theorem norm_le_trace_of_posSemidef (hx : x.toMatrix.PosSemidef) :
    ‖x‖ ≤ x.toMatrix.trace := by
  apply le_of_sq_le_sq _ hx.trace_nonneg
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace, x.isHermitian.trace_eq_sum_eigenvalues]
  conv_lhs => rw [x.isHermitian.spectral_theorem]
  rw [← map_mul, Matrix.diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]
  simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, sq] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hx.eigenvalues_nonneg i)

theorem localNorm_logDetHessian (hx : x.toMatrix.PosDef) (d : SymmetricMatrix ι) :
    localNorm x.logDetHessian d = ‖x.normalize d‖ := by
  rw [localNorm, inner_logDetHessian hx, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem mixed_bound (d u : SymmetricMatrix ι) :
    |(d.toMatrix * u.toMatrix * u.toMatrix).trace| ≤ ‖d‖ * ‖u‖ ^ 2 := by
  have hp : (u.toMatrix * u.toMatrix).PosSemidef := by
    simpa only [u.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self u.toMatrix
  let z := ofMatrix _ hp.isHermitian
  rw [Matrix.mul_assoc]
  refine (abs_real_inner_le_norm d z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg d))
  exact (norm_le_trace_of_posSemidef (x := z) hp).trans_eq (real_inner_self_eq_norm_sq u)

private theorem posDef_one_add_of_norm_lt_one (d : SymmetricMatrix ι) (hd : ‖d‖ < 1) :
    (1 + d).toMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (1 + d).isHermitian fun v hv => ?_
  have hp := Matrix.posSemidef_vecMulVec_self_star v
  let z := ofMatrix _ hp.isHermitian
  have hz : 0 < z.toMatrix.trace := by
    rw [show z.toMatrix = Matrix.vecMulVec v (star v) from rfl, Matrix.trace_vecMulVec,
      dotProduct_comm]
    simpa only [Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hv
  have h : |⟪d, z⟫| < z.toMatrix.trace :=
    (abs_real_inner_le_norm d z).trans_lt ((mul_le_mul_of_nonneg_left
      (norm_le_trace_of_posSemidef (x := z) hp) (norm_nonneg d)).trans_lt
        (mul_lt_of_lt_one_left hz hd))
  have hpos : 0 < ⟪1 + d, z⟫ := by
    rw [inner_add_left, inner_eq_trace, toMatrix_one, Matrix.one_mul]
    linarith only [(abs_lt.mp h).1]
  rwa [inner_eq_trace, show z.toMatrix = Matrix.vecMulVec v (star v) from rfl,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hpos

end SymmetricMatrix

open SymmetricMatrix

/-- The negative log determinant is a barrier of degree equal to the matrix size. -/
theorem conicBarrier_negLogDet (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ConicBarrier (positiveSemidefiniteCone ι) negLogDet logDetHessian (Fintype.card ι) := by
  refine ⟨by exact_mod_cast Fintype.card_pos (α := ι),
    ⟨isOpen_interior, (positiveSemidefiniteCone ι).convex.interior, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (contDiffAt_negLogDet (mem_interior_positiveSemidefiniteCone_iff.mp hx)).contDiffWithinAt
  · intro x hx
    exact hasFDerivAt_gradient_negLogDet (mem_interior_positiveSemidefiniteCone_iff.mp hx)
  · intro x hx u v
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    rw [real_inner_comm (x.logDetHessian v), inner_logDetHessian hp, inner_logDetHessian hp,
      real_inner_comm]
  · intro x hx u
    rw [inner_logDetHessian (mem_interior_positiveSemidefiniteCone_iff.mp hx)]
    exact real_inner_self_nonneg
  · intro x hx u hu
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    rw [inner_logDetHessian hp, real_inner_self_pos]
    intro h
    have hunit := (posDef_invSqrt hp).isUnit
    apply hu
    apply SymmetricMatrix.ext
    apply hunit.mul_left_cancel
    apply hunit.mul_right_cancel
    rw [← toMatrix_normalize, h, toMatrix_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro x hx d u
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    refine ⟨_, hasDerivAt_inner_logDetHessian hp d u, ?_⟩
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc (2 : ℝ),
      localNorm_logDetHessian hp, localNorm_logDetHessian hp]
    exact mul_le_mul_of_nonneg_left (mixed_bound (x.normalize d) (x.normalize u))
      (by norm_num : (0 : ℝ) ≤ 2)
  · intro x hx d hd
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    rw [mem_interior_positiveSemidefiniteCone_iff, ← posDef_normalize_iff hp, map_add,
      normalize_self hp]
    rw [localNorm_logDetHessian hp] at hd
    exact posDef_one_add_of_norm_lt_one _ hd
  · intro x hx
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    apply SymmetricMatrix.ext
    rw [gradient_negLogDet hp, neg_neg, toMatrix_logDetHessian,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), Matrix.one_mul]
    rfl
  · intro x hx
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    rw [gradient_negLogDet hp, inner_neg_left, neg_neg, inner_eq_trace, toMatrix_ofMatrix,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), Matrix.trace_one]
  · intro x hx z hz
    have hp := mem_interior_positiveSemidefiniteCone_iff.mp hx
    rw [gradient_negLogDet hp, inner_neg_left, neg_neg, inner_eq_trace, toMatrix_ofMatrix,
      ← trace_normalize hp, localNorm_logDetHessian hp]
    exact norm_le_trace_of_posSemidef ((posSemidef_normalize_iff hp z).mpr hz)

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : SymmetricMatrix ι →L[ℝ] Y} {b : Y} {x c : SymmetricMatrix ι} {t : ℝ}

/-- At zero decrement the current path certificate satisfies the SDP central
equations with `μ = t⁻¹`. In particular the trace gap is exactly `n / t`. -/
theorem sdp_exact_center_of_pathDecrement_eq_zero (hA : Function.Surjective A)
    (hx : x.toMatrix.PosDef) (hb : A x = b) (ht : 0 < t)
    (hl : pathDecrement A c negLogDet logDetHessian t x = 0) :
    let y := pathDual A c negLogDet logDetHessian t x
    sdpLogBarrier x = ↑x.negLogDet ∧
    (c - A.adjoint y).toMatrix = t⁻¹ • x.toMatrix⁻¹ ∧
    (∀ d : SymmetricMatrix ι, ⟪c - A.adjoint y, d⟫ +
      t⁻¹ * deriv (fun r : ℝ => (sdpLogBarrier (x + r • d)).toReal) 0 = 0) ∧
    (c - A.adjoint y).toMatrix.PosDef ∧
    y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c ∧
    (c.toMatrix * x.toMatrix).trace - ⟪b, y⟫ = Fintype.card ι / t := by
  have h := conicBarrier_negLogDet ι
  have hi := mem_interior_positiveSemidefiniteCone_iff.mpr hx
  have hd := (h.exact_center hA hi hb ht hl).1
  have hs := h.slack hA hi ht c
  rw [hd, map_zero, add_zero, gradient_negLogDet hx, neg_neg] at hs
  have he := congrArg (fun d : SymmetricMatrix ι => (t⁻¹ • d).toMatrix) hs
  simp only [inv_smul_smul₀ ht.ne', toMatrix_smul, toMatrix_ofMatrix] at he
  refine ⟨sdpLogBarrier_of_posDef hx, he, (sdp_central_iff_stationary hx).mp he, ?_⟩
  simpa only [div_eq_mul_inv] using sdp_central_gap hx hb (inv_pos.mpr ht) he

end Optimlib
