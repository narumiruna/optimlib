/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- On a positive definite matrix the barrier uses the determinant.
Its derivative in the identity direction is `-1/2 - 1/3`. -/
theorem sdpLogBarrier_diagonal :
    let d : Fin 2 → ℝ := ![2, 3]
    let x := SymmetricMatrix.ofMatrix _ (Matrix.isHermitian_diagonal d)
    x ∈ interior (positiveSemidefiniteCone (Fin 2) : Set (SymmetricMatrix (Fin 2))) ∧
    sdpLogBarrier x = ↑(-Real.log 6) ∧
    HasDerivAt (fun t : ℝ => (sdpLogBarrier (x + t • 1)).toReal) (-5 / 6) 0 := by
  intro d x
  have hx : x.toMatrix.PosDef := by
    rw [show x.toMatrix = Matrix.diagonal d from rfl, Matrix.posDef_diagonal_iff]
    norm_num [d]
  refine ⟨mem_interior_positiveSemidefiniteCone_iff.mpr hx, ?_, ?_⟩
  · rw [sdpLogBarrier_of_posDef hx]
    norm_num [x, d, Matrix.det_diagonal, Fin.prod_univ_two]
  · have h := hasDerivAt_sdpLogBarrier hx 1
    rw [SymmetricMatrix.toMatrix_one, Matrix.mul_one, Matrix.inv_def, Matrix.trace_smul,
      Matrix.adjugate_fin_two] at h
    norm_num [x, d, Matrix.det_fin_two, Matrix.trace_fin_two, Ring.inverse_eq_inv] at h ⊢
    exact h

/-- For `tr X = 2` the identity matrix and multiplier `1` give slack `2 I` and gap `4`. -/
theorem sdp_central_trace :
    let x : SymmetricMatrix (Fin 2) := 1
    let c := (3 : ℝ) • x
    let A := SymmetricMatrix.traceCLM (Fin 2)
    (1 : ℝ) ∈ conicDualFeasible (positiveSemidefiniteCone (Fin 2)) A c ∧
    (c.toMatrix * x.toMatrix).trace - ⟪(2 : ℝ), (1 : ℝ)⟫ = 4 := by
  intro x c A
  have hx : x.toMatrix.PosDef := Matrix.PosDef.one
  have hAx : A x = 2 := by norm_num [A, x]
  have hs : (c - A.adjoint 1).toMatrix = (2 : ℝ) • x.toMatrix⁻¹ := by
    rw [show c = (3 : ℝ) • x from rfl, show A.adjoint 1 = (1 : ℝ) • x by simp [A, x],
      ← sub_smul, SymmetricMatrix.toMatrix_smul]
    norm_num [x]
  have h := (sdp_central_gap hx hAx (by norm_num : (0 : ℝ) < 2) hs).2
  norm_num at h ⊢
  exact h

/-- A rank-one matrix is feasible in the cone, but the barrier excludes it. -/
theorem sdpLogBarrier_boundary :
    let d : Fin 2 → ℝ := ![1, 0]
    let x := SymmetricMatrix.ofMatrix _ (Matrix.isHermitian_diagonal d)
    x ∈ positiveSemidefiniteCone (Fin 2) ∧ sdpLogBarrier x = ⊤ := by
  intro d x
  have hx : x.toMatrix.PosSemidef := by
    rw [show x.toMatrix = Matrix.diagonal d from rfl, Matrix.posSemidef_diagonal_iff]
    norm_num [d]
  refine ⟨hx, by_contradiction fun h => ?_⟩
  have hp := (sdpLogBarrier_ne_top_iff.mp h).det_pos
  norm_num [x, d, Matrix.det_diagonal, Fin.prod_univ_two] at hp

/-- A positive determinant alone does not put a negative definite matrix in the domain. -/
theorem sdpLogBarrier_negative_identity :
    let x := -(1 : SymmetricMatrix (Fin 2))
    x.toMatrix.det = 1 ∧ sdpLogBarrier x = ⊤ := by
  intro x
  constructor
  · norm_num [x, Matrix.det_neg]
  · by_contra h
    have hp := (sdpLogBarrier_ne_top_iff.mp h).diag_pos (i := 0)
    norm_num [x] at hp

end Optimlib.Examples

#print axioms Optimlib.isOpen_posDef
#print axioms Optimlib.mem_interior_positiveSemidefiniteCone_iff
#print axioms Optimlib.sdpLogBarrier
#print axioms Optimlib.sdpLogBarrier_of_posDef
#print axioms Optimlib.sdpLogBarrier_ne_top_iff
#print axioms Optimlib.hasDerivAt_neg_log_det
#print axioms Optimlib.hasDerivAt_sdpLogBarrier
#print axioms Optimlib.sdp_central_iff_stationary
#print axioms Optimlib.sdp_central_gap
#print axioms Optimlib.Examples.sdpLogBarrier_diagonal
#print axioms Optimlib.Examples.sdp_central_trace
#print axioms Optimlib.Examples.sdpLogBarrier_boundary
#print axioms Optimlib.Examples.sdpLogBarrier_negative_identity
