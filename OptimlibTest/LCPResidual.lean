/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# A global P-matrix bound and a cell without a solution
-/

set_option autoImplicit false

namespace Optimlib.Examples.LCPResidual

local notation "L" => EuclideanSpace ℝ (Fin 1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℝ

theorem infeasible_input :
    let A : M := 1
    let q : L := !₂[1]
    let x : L := !₂[-1]
    x ∉ nonnegOrthant (Fin 1) ∧ lcpResidual A q 1 x = x ∧
    ‖x - 0‖ ≤ (1 + (‖A.toEuclideanLin.toContinuousLinearMap‖ + 1 / 1) / pMatrixAlpha A) *
      ‖lcpResidual A q 1 x‖ := by
  intro A q x
  have hA : IsPMatrix A := by
    intro s hs
    obtain ⟨i, hi⟩ := hs
    rw [Matrix.det_eq_elem_of_subsingleton _ ⟨i, hi⟩]
    change 0 < A i i
    simp [A]
  have hp : IsLCPSolution A q 0 := by norm_num [isLCPSolution_iff, q, Fin.forall_fin_one]
  refine ⟨by norm_num [x, Fin.forall_fin_one], ?_, hp.le_residual_bound hA one_pos x⟩
  ext i
  fin_cases i
  norm_num [lcpResidual_apply, A, q, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]

theorem solution_set : {x : L | IsLCPSolution 0 (!₂[1] : L) x} = {0} := by
  ext x
  simp [isLCPSolution_iff, PiLp.ext_iff, Fin.forall_fin_one, Matrix.toEuclideanLin]
  exact fun h => h.ge

/-- The primal branch contains zero, including when both rows tie at the test point. -/
theorem compatible :
    ∃ H : ℝ, 0 < H ∧ ∀ r : ℝ, r ≤ 1 →
      Metric.infDist (!₂[r] : L) {p | IsLCPSolution 0 (!₂[1] : L) p} ≤
        H * ‖lcpResidual 0 (!₂[1] : L) 1 (!₂[r] : L)‖ := by
  obtain ⟨H, hH, hb⟩ := LCP.exists_residual_bound (0 : M) one_pos
  refine ⟨H, hH, fun r hr => hb _ Finset.univ _ ?_ ⟨0, ?_, ?_⟩⟩
  · simp [LCP.mem_cell_iff, Fin.forall_fin_one, hr]
  · simp [LCP.mem_cell_iff, Fin.forall_fin_one]
  · change (0 : L) ∈ {x : L | IsLCPSolution 0 (!₂[1] : L) x}
    rw [solution_set]
    exact Set.mem_singleton_self _

theorem incompatible (r : ℝ) (hr : 1 ≤ r) :
    (!₂[r] : L) ∈ LCP.cell 0 (!₂[1] : L) 1 ∅ ∧
    LCP.cell 0 (!₂[1] : L) 1 ∅ ∩ {x | IsLCPSolution 0 (!₂[1] : L) x} = ∅ ∧
    lcpResidual 0 (!₂[1] : L) 1 (!₂[r] : L) = !₂[1] ∧
    Metric.infDist (!₂[r] : L) {p | IsLCPSolution 0 (!₂[1] : L) p} = r := by
  rw [solution_set, Metric.infDist_singleton, dist_zero_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [LCP.mem_cell_iff, hr]
  · ext x
    simp [LCP.mem_cell_iff]
  · ext i
    fin_cases i
    simp [lcpResidual_apply, min_eq_right hr]
  · simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]

theorem no_global_bound (H : ℝ) :
    ∃ x : L, H * ‖lcpResidual 0 (!₂[1] : L) 1 x‖ <
      Metric.infDist x {p | IsLCPSolution 0 (!₂[1] : L) p} := by
  obtain ⟨_, _, he, hd⟩ := incompatible (|H| + 1) (by simp)
  refine ⟨!₂[|H| + 1], ?_⟩
  rw [he, hd]
  simpa [EuclideanSpace.norm_eq] using (le_abs_self H).trans_lt (lt_add_one _)

end Optimlib.Examples.LCPResidual

#print axioms Optimlib.lcpResidual
#print axioms Optimlib.lcpResidual_apply
#print axioms Optimlib.lcpResidual_eq_zero_iff
#print axioms Optimlib.isLCPSolution_sub_residual
#print axioms Optimlib.IsLCPSolution.le_residual_bound
#print axioms Optimlib.LCP.rows
#print axioms Optimlib.LCP.rhs
#print axioms Optimlib.LCP.cell
#print axioms Optimlib.LCP.rows_sub_rhs
#print axioms Optimlib.LCP.mem_cell_iff
#print axioms Optimlib.LCP.exists_cell
#print axioms Optimlib.LCP.residual_on_cell
#print axioms Optimlib.LCP.cell_solutions
#print axioms Optimlib.LCP.violation_on_cell
#print axioms Optimlib.LCP.exists_residual_bound
#print axioms Optimlib.Examples.LCPResidual.infeasible_input
#print axioms Optimlib.Examples.LCPResidual.solution_set
#print axioms Optimlib.Examples.LCPResidual.compatible
#print axioms Optimlib.Examples.LCPResidual.incompatible
#print axioms Optimlib.Examples.LCPResidual.no_global_bound
