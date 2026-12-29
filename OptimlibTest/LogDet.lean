/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

local notation "S" => SymmetricMatrix (Fin 2)

/-- The normalization and finite SDP barrier also work at a repeated eigenvalue. -/
theorem negLogDet_repeated :
    let x := (4 : ℝ) • (1 : S)
    x.toMatrix.PosDef ∧ (∀ i, x.isHermitian.eigenvalues i = 4) ∧
      x.normalize x = 1 ∧ x.negLogDet = -Real.log 16 ∧ sdpLogBarrier x = ↑x.negLogDet := by
  intro x
  have hx : x.toMatrix.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  refine ⟨hx, ?_, SymmetricMatrix.normalize_self hx, ?_, sdpLogBarrier_of_posDef hx⟩
  · intro i
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i i)
      x.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [x] using h.symm
  · norm_num [x, SymmetricMatrix.negLogDet, Matrix.det_smul]

/-- `diag(2,1)` and `I + (1,1)(1,1)ᵀ` do not commute. The normalized trace is 3,
the normalized determinant is `3/2`, and the midpoint has determinant `11/4`. -/
theorem negLogDet_noncommuting :
    let x := SymmetricMatrix.ofMatrix _ (Matrix.isHermitian_diagonal (![2, 1] : Fin 2 → ℝ))
    let y : S := SymmetricMatrix.ofMatrix !![2, 1; 1, 2] (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    x.toMatrix.PosDef ∧ y.toMatrix.PosDef ∧ x.toMatrix * y.toMatrix ≠ y.toMatrix * x.toMatrix ∧
      (x.normalize y).toMatrix.PosDef ∧ (x.normalize y).toMatrix.trace = 3 ∧
      (x.normalize y).toMatrix.det = 3 / 2 ∧
      -Real.log (11 / 4) ≤ (1 / 2) * x.negLogDet + (1 / 2) * y.negLogDet := by
  intro x y
  have hy' : y.toMatrix = !![2, 1; 1, 2] := rfl
  have hx : x.toMatrix.PosDef := by norm_num [x, Matrix.posDef_diagonal_iff]
  have hy : y.toMatrix.PosDef := by
    let v : Fin 2 → ℝ := ![1, 1]
    have he : y.toMatrix = 1 + Matrix.vecMulVec v (star v) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [hy', v, Matrix.one_apply]
    rw [he]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star v)
  refine ⟨hx, hy, ?_, (SymmetricMatrix.posDef_normalize_iff hx y).mpr hy, ?_, ?_, ?_⟩
  · intro he
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) he
    norm_num [x, hy', Matrix.mul_apply, Fin.sum_univ_two] at h
  · rw [SymmetricMatrix.trace_normalize hx, Matrix.inv_def, Matrix.adjugate_fin_two]
    norm_num [x, hy', Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two, Ring.inverse_eq_inv]
  · rw [SymmetricMatrix.det_normalize hx]
    norm_num [x, hy', Matrix.det_fin_two]
  · have h := (convexOn_negLogDet (Fin 2)).2 (x := x) (y := y) hx hy
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [x, hy', SymmetricMatrix.negLogDet, Matrix.det_fin_two] at h ⊢
    exact h

/-- Positive determinant is not the domain test. At `-I₂` the real expression
is zero but the extended barrier is infinite. -/
theorem negLogDet_negative_identity :
    let x := -(1 : S)
    x.toMatrix.det = 1 ∧ ¬x.toMatrix.PosDef ∧ x.negLogDet = 0 ∧ sdpLogBarrier x = ⊤ := by
  intro x
  have hd : x.toMatrix.det = 1 := by norm_num [x, Matrix.det_neg]
  have hx : ¬x.toMatrix.PosDef := by
    intro h
    have hp := h.diag_pos (i := 0)
    norm_num [x] at hp
  exact ⟨hd, hx, by simp [SymmetricMatrix.negLogDet, hd],
    by_contradiction fun h => hx (sdpLogBarrier_ne_top_iff.mp h)⟩

end Optimlib.Examples

#print axioms Optimlib.convex_posDef
#print axioms Optimlib.SymmetricMatrix.negLogDet
#print axioms Optimlib.SymmetricMatrix.invSqrt
#print axioms Optimlib.SymmetricMatrix.invSqrt_mul_invSqrt
#print axioms Optimlib.SymmetricMatrix.posDef_invSqrt
#print axioms Optimlib.SymmetricMatrix.normalize
#print axioms Optimlib.SymmetricMatrix.toMatrix_normalize
#print axioms Optimlib.SymmetricMatrix.normalize_self
#print axioms Optimlib.SymmetricMatrix.posDef_normalize_iff
#print axioms Optimlib.SymmetricMatrix.posSemidef_normalize_iff
#print axioms Optimlib.SymmetricMatrix.trace_normalize
#print axioms Optimlib.SymmetricMatrix.det_normalize
#print axioms Optimlib.SymmetricMatrix.log_det_le_trace_sub_card
#print axioms Optimlib.SymmetricMatrix.negLogDet_support
#print axioms Optimlib.convexOn_negLogDet
#print axioms Optimlib.Examples.negLogDet_repeated
#print axioms Optimlib.Examples.negLogDet_noncommuting
#print axioms Optimlib.Examples.negLogDet_negative_identity
