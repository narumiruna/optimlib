import Optimlib

set_option autoImplicit false

open Finset Matrix

namespace Optimlib.Examples.SchurPivot

open Optimlib.SchurPivot

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

theorem threshold_tie :
    Selected ((1 / 8 : ℝ) • (1 : M)) 2 (1 / 8) univ 0 := by
  refine ⟨by simp, .start, fun _ => .start, fun i j => ?_⟩
  simp only [Optimlib.SchurPivot.residual, graph, Matrix.zero_mul, sub_zero, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  split <;> norm_num

theorem cap_zero (Z : M) (hz : Z.PosDef) :
    ∃ K : M, Selected Z 0 (1 / 8) ∅ K ∧ graph Z K = 0 ∧ residual Z K = 0 := by
  obtain ⟨J, K, h⟩ := exists_selected hz 0 (show (0 : ℝ) < 1 / 8 by norm_num)
  have hJ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h.card_le)
  subst J
  have he : graph Z K = 0 := by
    ext i j
    exact (h.greedy.partialInverse hz).graph_outside j (notMem_empty _) i
  exact ⟨K, h, he, by rw [Optimlib.SchurPivot.residual, he, Matrix.mul_zero]⟩

theorem schur_scalar (Z : M) (hz : Z.IsSymm) :
    residual Z (update Z 0 0) 1 1 = Z 1 1 - Z 1 0 * (Z 0 1 / Z 0 0) := by
  rw [residual_update hz isSymm_zero]
  simp [Optimlib.SchurPivot.residual, graph]

end Optimlib.Examples.SchurPivot

#print axioms Optimlib.opNorm_mul_frobenius_le
#print axioms Optimlib.gram_projection_error_le
#print axioms Optimlib.matrixNuclearNorm
#print axioms Optimlib.matrixNuclearNorm_nonneg
#print axioms Optimlib.abs_trace_mul_le_opNorm_mul_nuclearNorm
#print axioms Optimlib.matrixNuclearNorm_gram_sub_le
#print axioms Optimlib.exists_large_trailing_diag
#print axioms Optimlib.SchurPivot.IsPartialInverse
#print axioms Optimlib.SchurPivot.graph
#print axioms Optimlib.SchurPivot.residual
#print axioms Optimlib.SchurPivot.initial
#print axioms Optimlib.SchurPivot.IsPartialInverse.graph_outside
#print axioms Optimlib.SchurPivot.IsPartialInverse.graph_row
#print axioms Optimlib.SchurPivot.IsPartialInverse.graph_mul_eq_zero
#print axioms Optimlib.SchurPivot.IsPartialInverse.mul_self
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_eq
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_psd
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_pos
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_outside
#print axioms Optimlib.SchurPivot.update
#print axioms Optimlib.SchurPivot.graph_update
#print axioms Optimlib.SchurPivot.residual_update
#print axioms Optimlib.SchurPivot.IsPartialInverse.step
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_diag_step
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_diag_le
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_sq_le
#print axioms Optimlib.SchurPivot.IsPartialInverse.residual_abs_le
#print axioms Optimlib.SchurPivot.IsPartialInverse.multiplier_le
#print axioms Optimlib.SchurPivot.Greedy
#print axioms Optimlib.SchurPivot.Greedy.partialInverse
#print axioms Optimlib.SchurPivot.Greedy.mono
#print axioms Optimlib.SchurPivot.Greedy.graph_le
#print axioms Optimlib.SchurPivot.Greedy.inverse_le
#print axioms Optimlib.SchurPivot.Selected
#print axioms Optimlib.SchurPivot.exists_selected
#print axioms Optimlib.SchurPivot.leading
#print axioms Optimlib.SchurPivot.cross
#print axioms Optimlib.SchurPivot.leading_posDef
#print axioms Optimlib.SchurPivot.IsPartialInverse.leading_eq
#print axioms Optimlib.SchurPivot.IsPartialInverse.cross_eq
#print axioms Optimlib.SchurPivot.IsPartialInverse.schur_eq
#print axioms Optimlib.SchurPivot.IsPartialInverse.unique
#print axioms Optimlib.SchurPivot.IsPartialInverse.unique_and_graph_eq_of_eq_outside
#print axioms Optimlib.SchurPivot.Greedy.norm_graph_le
#print axioms Optimlib.SchurPivot.Greedy.norm_inverse_le
#print axioms Optimlib.SchurPivot.inverse_budget
#print axioms Optimlib.SchurPivot.Selected.graph_bound
#print axioms Optimlib.SchurPivot.Selected.inverse_bound
#print axioms Optimlib.SchurPivot.Selected.block_bounds
#print axioms Optimlib.SchurPivot.Selected.factor_error
#print axioms Optimlib.SchurPivot.Selected.gram_bounds
#print axioms Optimlib.SchurPivot.Selected.contact
#print axioms Optimlib.SchurPivot.Selected.exists_rows
#print axioms Optimlib.SchurPivot.exists_graph_polynomial
#print axioms Optimlib.Examples.SchurPivot.threshold_tie
#print axioms Optimlib.Examples.SchurPivot.cap_zero
#print axioms Optimlib.Examples.SchurPivot.schur_scalar
