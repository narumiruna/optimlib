import Optimlib

set_option autoImplicit false

open Optimlib.SymmetricMatrix
open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib.Examples.SDPFeasibility

local notation "S" => SymmetricMatrix (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "K" => positiveSemidefiniteCone (Fin 2)

def traceRow : S →L[ℝ] E := rowMap (fun _ => 1)

private theorem scalar_min (r : ℝ) : (r • (1 : S)).minEigenvalue = r := by
  refine le_antisymm ?_ ?_
  · have h := ((r • (1 : S)).le_minEigenvalue_iff _).mp le_rfl
    simpa [sub_nonneg] using h.diag_nonneg (i := 0)
  · rw [le_minEigenvalue_iff, sub_self, toMatrix_zero]
    exact Matrix.PosSemidef.zero

private theorem norm_single (x : E) : ‖x.ofLp‖ = |x 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_) ?_
  · simp [Fin.forall_fin_one]
  · simpa using norm_le_pi_norm x.ofLp 0

theorem trace_margins :
    sdpPrimalMargin traceRow (!₂[1]) = -1 ∧ sdpPrimalMargin traceRow (!₂[-1]) = 1 := by
  constructor
  · obtain ⟨x, hx, he⟩ := (isGreatest_sdpPrimalMargin traceRow (!₂[1])).1
    rw [← he]
    change ‖x.ofLp‖ = 1 at hx
    rw [norm_single] at hx
    simp [traceRow, adjoint_rowMap_apply, scalar_min, PiLp.inner_apply]
    rw [← hx, abs_eq_max_neg, ← min_neg_neg, neg_neg, min_comm]
  · have hmax := isGreatest_sdpPrimalMargin traceRow (!₂[-1])
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, he⟩ := hmax.1
      rw [← he]
      apply min_le_of_left_le
      simpa [traceRow, adjoint_rowMap_apply, scalar_min] using
        (le_abs_self (x 0)).trans ((norm_single x).symm.le.trans (le_of_eq hx))
    · have he := hmax.2 (Set.mem_image_of_mem _ (x := (!₂[1] : E)) (by simp [norm_single]))
      refine le_trans (le_min ?_ ?_) he
      · rw [traceRow, adjoint_rowMap_apply, Fin.sum_univ_one, scalar_min]
        exact le_rfl
      · norm_num [PiLp.inner_apply]

theorem trace_decisions :
    (conicFeasible K traceRow (!₂[1])).Nonempty ∧ conicFeasible K traceRow (!₂[-1]) = ∅ := by
  have hp : |3 / 4 - sdpPrimalMargin traceRow (!₂[-1])| ≤ (1 / 2) / 2 := by
    norm_num [trace_margins.2]
  have hn : |-(3 / 4) - sdpPrimalMargin traceRow (!₂[1])| ≤ (1 / 2) / 2 := by
    norm_num [trace_margins.1]
  exact ⟨(sdpPrimalMargin_test hn).2.1 (by norm_num), (sdpPrimalMargin_test hp).1 (by norm_num)⟩

theorem redundant_trace :
    let A := rowMap (fun _ : Fin 2 => (1 : S))
    let b : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
    (1 : S) ∈ conicFeasible K A b ∧ sdpPrimalMargin A b = 0 := by
  intro A b
  have hf : (1 : S) ∈ conicFeasible K A b := by
    refine ⟨?_, Matrix.PosSemidef.one⟩
    ext i
    simp only [A, rowMap_apply, inner_eq_trace]
    fin_cases i <;> norm_num [b, Matrix.trace_fin_two]
  refine ⟨hf, le_antisymm (sdpPrimalMargin_nonpos_of_mem_closure
    (subset_closure ⟨1, hf.2, hf.1⟩)) ?_⟩
  apply (sdpPrimalMargin_nonneg_iff A b).mpr
  refine ⟨!₂[1, -1], by simp, ?_, ?_⟩
  · simp [A, adjoint_rowMap_apply, Fin.sum_univ_two, Matrix.PosSemidef.zero]
  · norm_num [b, PiLp.inner_apply, Fin.sum_univ_two]

theorem dual_positive_at_zero_scale :
    0 < sdpDualMargin traceRow (-1) ∧ (conicDualFeasible K traceRow (-1)).Nonempty := by
  have hp : 0 < sdpDualMargin traceRow (-1) := by
    have hm := isGreatest_sdpDualMargin traceRow (-1)
    apply lt_of_lt_of_le _ (hm.2 (Set.mem_image_of_mem _ (x := ((0 : ℝ), (!₂[1] : E)))
      (by simp [Prod.norm_def, norm_single])))
    rw [minEigenvalue_pos_iff]
    simpa [traceRow, adjoint_rowMap_apply] using (Matrix.PosDef.one (n := Fin 2) (R := ℝ))
  exact ⟨hp, conicDualFeasible_nonempty_of_sdpDualMargin_pos hp⟩

def difference : S →L[ℝ] E :=
  rowMap (fun _ => ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), -1]))

theorem dual_negative : sdpDualMargin difference (-1) < 0 := by
  rw [← not_le, sdpDualMargin_nonneg_iff]
  rintro (⟨y, hy⟩ | ⟨x, hx, hp⟩)
  · have hp := mem_sdpDualFeasible_iff.mp hy
    have h := hp.diag_nonneg (i := 0)
    have h' := hp.diag_nonneg (i := 1)
    simp [difference, adjoint_rowMap_apply] at h h'
    linarith
  · have h := hp.diag_nonneg (i := 0)
    have h' := hp.diag_nonneg (i := 1)
    simp [difference, adjoint_rowMap_apply] at h h'
    exact hx (PiLp.ext (Fin.forall_fin_one.mpr (le_antisymm h' h)))

def lastRow : S →L[ℝ] E :=
  rowMap (fun _ => ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1]))

def pencilBase (z : ℝ) : S := ofMatrix !![0, z; z, -1] (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp)

private theorem pencilBase_matrix (z : ℝ) : (pencilBase z).toMatrix = !![0, z; z, -1] := rfl

theorem initial_check_fails (z : ℝ) : ¬ (pencilBase z).toMatrix.PosSemidef := by
  intro h
  have hd := h.diag_nonneg (i := 1)
  norm_num [pencilBase_matrix] at hd

theorem dual_zero (z : ℝ) : sdpDualMargin lastRow (pencilBase z) = 0 := by
  refine le_antisymm (le_of_not_gt ?_) ?_
  · rw [sdpDualMargin_pos_iff]
    rintro ⟨y, hy⟩
    have h := hy.diag_pos (i := 0)
    simp [lastRow, adjoint_rowMap_apply, pencilBase_matrix] at h
  · apply (sdpDualMargin_nonneg_iff _ _).mpr
    right
    refine ⟨!₂[1], by simp, ?_⟩
    simp [lastRow, adjoint_rowMap_apply, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]

theorem dual_zero_opposite_answers :
    (conicDualFeasible K lastRow (pencilBase 0)).Nonempty ∧
    conicDualFeasible K lastRow (pencilBase 1) = ∅ := by
  constructor
  · refine ⟨!₂[-1], mem_sdpDualFeasible_iff.mpr ?_⟩
    have h : pencilBase 0 - lastRow.adjoint (!₂[-1]) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [lastRow, adjoint_rowMap_apply, pencilBase_matrix, Matrix.diagonal_apply]
    rw [h, toMatrix_zero]
    exact Matrix.PosSemidef.zero
  · apply Set.eq_empty_of_forall_notMem
    intro y hy
    have h := (posSemidef_iff_charpoly_neg_coeff_nonneg _).mp (mem_sdpDualFeasible_iff.mp hy)
      0 (by simp)
    norm_num [lastRow, adjoint_rowMap_apply, pencilBase_matrix, Matrix.charpoly_fin_two,
      Polynomial.coeff_mul_X, Matrix.det_fin_two] at h

theorem threshold_tie (z : ℝ) : |sdpDualMargin lastRow (pencilBase z)| ≤ 1 := by
  have he : |1 / 2 - sdpDualMargin lastRow (pencilBase z)| ≤ 1 / 2 := by norm_num [dual_zero]
  exact (sdpDualMargin_test he).2.2 (by norm_num)

end Optimlib.Examples.SDPFeasibility

#print axioms Optimlib.SymmetricMatrix.minEigenvalue
#print axioms Optimlib.SymmetricMatrix.norm_le_inner_one_of_posSemidef
#print axioms Optimlib.SymmetricMatrix.exists_trace_minimizer
#print axioms Optimlib.SymmetricMatrix.abs_minEigenvalue_le_norm
#print axioms Optimlib.SymmetricMatrix.minEigenvalue_mul_trace_le_inner
#print axioms Optimlib.SymmetricMatrix.minEigenvalue_nonneg_iff
#print axioms Optimlib.SymmetricMatrix.minEigenvalue_pos_iff
#print axioms Optimlib.SymmetricMatrix.le_minEigenvalue_iff
#print axioms Optimlib.SymmetricMatrix.concaveOn_minEigenvalue
#print axioms Optimlib.SymmetricMatrix.continuous_minEigenvalue
#print axioms Optimlib.SymmetricMatrix.posSemidef_iff_charpoly_neg_coeff_nonneg
#print axioms Optimlib.sdpPrimalMargin
#print axioms Optimlib.isGreatest_sdpPrimalMargin
#print axioms Optimlib.continuous_sdpPrimalMargin
#print axioms Optimlib.sdpPrimalMargin_nonneg_iff
#print axioms Optimlib.sdpPrimalMargin_pos_iff
#print axioms Optimlib.sdpPrimalMargin_nonpos_of_mem_closure
#print axioms Optimlib.conicFeasible_eq_empty_of_sdpPrimalMargin_pos
#print axioms Optimlib.sdpPrimalMargin_neg_iff
#print axioms Optimlib.conicFeasible_nonempty_of_sdpPrimalMargin_neg
#print axioms Optimlib.sdpDualMargin
#print axioms Optimlib.isGreatest_sdpDualMargin
#print axioms Optimlib.continuous_sdpDualMargin
#print axioms Optimlib.sdpDualMargin_nonneg_iff
#print axioms Optimlib.sdpDualMargin_pos_iff
#print axioms Optimlib.conicDualFeasible_eq_empty_of_sdpDualMargin_neg
#print axioms Optimlib.conicDualFeasible_nonempty_of_sdpDualMargin_pos
#print axioms Optimlib.sdpPrimalMargin_test
#print axioms Optimlib.sdpDualMargin_test
#print axioms Optimlib.Examples.SDPFeasibility.traceRow
#print axioms Optimlib.Examples.SDPFeasibility.trace_margins
#print axioms Optimlib.Examples.SDPFeasibility.trace_decisions
#print axioms Optimlib.Examples.SDPFeasibility.redundant_trace
#print axioms Optimlib.Examples.SDPFeasibility.dual_positive_at_zero_scale
#print axioms Optimlib.Examples.SDPFeasibility.difference
#print axioms Optimlib.Examples.SDPFeasibility.dual_negative
#print axioms Optimlib.Examples.SDPFeasibility.lastRow
#print axioms Optimlib.Examples.SDPFeasibility.pencilBase
#print axioms Optimlib.Examples.SDPFeasibility.initial_check_fails
#print axioms Optimlib.Examples.SDPFeasibility.dual_zero
#print axioms Optimlib.Examples.SDPFeasibility.dual_zero_opposite_answers
#print axioms Optimlib.Examples.SDPFeasibility.threshold_tie
