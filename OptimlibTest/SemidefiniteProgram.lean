/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section SemidefiniteProgram

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "A" => traceCLM (Fin 2)

/-- For `C = diag(1, 2)` and `tr X = 1`, the first coordinate projection and the
multiplier `1` attain the common value `1`. -/
theorem sdp_diagonal_optimal :
    let c : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 2])
    let x : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 0])
    let f := fun z : S => (c.toMatrix * z.toMatrix).trace
    x ∈ minimizers f (conicFeasible K A 1) ∧
      (1 : ℝ) ∈ minimizers (fun y => -y) (conicDualFeasible K A c) ∧
      optimalValue f (conicFeasible K A 1) = 1 := by
  intro c x f
  have hx : x ∈ conicFeasible K A 1 := by
    norm_num [mem_sdpFeasible_iff, x, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  have hy : (1 : ℝ) ∈ conicDualFeasible K A c := by
    simp only [mem_sdpDualFeasible_iff, c, adjoint_traceCLM_apply, one_smul, toMatrix_sub,
      toMatrix_ofMatrix, toMatrix_one]
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    norm_num [Fin.forall_fin_two]
  have hval : (c.toMatrix * x.toMatrix).trace = 1 := by
    norm_num [x, c, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hmul := (sdp_eq_iff_mul_eq_zero hx hy).mp (by simpa [Real.inner_apply] using hval)
  obtain ⟨hp, hd⟩ := sdp_optimal_of_mul_eq_zero hx hy hmul
  refine ⟨hp, by simpa [Real.inner_apply] using hd, ?_⟩
  rw [(mem_minimizers_iff_optimalValue.mp hp).2, hval, EReal.coe_one]

/-- Neither the primal matrix nor the slack is diagonal: they are outer products
of the orthogonal vectors `(1, 1)` and `(1, -1)`. -/
theorem sdp_nondiagonal_optimal :
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, -1]
    let x : S := ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star u).isHermitian
    let s : S := ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    let c := s + 1
    x ∈ minimizers (fun z : S => (c.toMatrix * z.toMatrix).trace) (conicFeasible K A 2) ∧
      (1 : ℝ) ∈ minimizers (fun y => -(2 * y)) (conicDualFeasible K A c) := by
  intro u v x s c
  have hx : x ∈ conicFeasible K A 2 := by
    refine mem_sdpFeasible_iff.mpr ⟨?_, Matrix.posSemidef_vecMulVec_self_star u⟩
    norm_num [x, u, Matrix.trace, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hs : c - (A).adjoint 1 = s := by simp [c]
  have hy : (1 : ℝ) ∈ conicDualFeasible K A c := by
    rw [mem_sdpDualFeasible_iff, hs]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hmul : x.toMatrix * (c - (A).adjoint 1).toMatrix = 0 := by
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [x, s, u, v, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  simpa [Real.inner_apply, mul_comm] using sdp_optimal_of_mul_eq_zero hx hy hmul

/-- The second coordinate projection annihilates the slack for `y = 2`, but the
slack has a negative first diagonal entry. This pair cannot certify optimality. -/
theorem sdp_invalid_slack :
    let c : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 2])
    let x : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1])
    x ∈ conicFeasible K A 1 ∧ x.toMatrix * (c - (A).adjoint 2).toMatrix = 0 ∧
      (2 : ℝ) ∉ conicDualFeasible K A c ∧
      x ∉ minimizers (fun z : S => (c.toMatrix * z.toMatrix).trace) (conicFeasible K A 1) := by
  intro c x
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [mem_sdpFeasible_iff, x, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [c, x, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply]
  · intro hy
    have h := (mem_sdpDualFeasible_iff.mp hy).diag_nonneg (i := 0)
    norm_num [c] at h
  · intro hx
    have h := eq_of_mem_minimizers hx sdp_diagonal_optimal.1
    norm_num [x, c, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two] at h

end SemidefiniteProgram

end Optimlib.Examples

#print axioms Optimlib.mem_sdpFeasible_iff
#print axioms Optimlib.mem_sdpDualFeasible_iff
#print axioms Optimlib.sdp_gap_eq_trace
#print axioms Optimlib.sdp_weak_duality
#print axioms Optimlib.sdp_eq_iff_mul_eq_zero
#print axioms Optimlib.sdp_optimal_of_mul_eq_zero
#print axioms Optimlib.SymmetricMatrix.traceCLM
#print axioms Optimlib.SymmetricMatrix.traceCLM_apply
#print axioms Optimlib.SymmetricMatrix.adjoint_traceCLM_apply
#print axioms Optimlib.Examples.sdp_diagonal_optimal
#print axioms Optimlib.Examples.sdp_nondiagonal_optimal
#print axioms Optimlib.Examples.sdp_invalid_slack
