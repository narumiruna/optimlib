import Optimlib

set_option autoImplicit false

open Finset Module
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace Optimlib.Examples.MatrixSubspace

open SymmetricGrid SymmetricMatrix RationalSubspace

local notation "S" => SymmetricMatrix (Fin 2)
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "U" => SymmetricGrid 2 2 2

theorem unit_height_count (p s : ℕ) :
    (bounded (Fin p) s 1).ncard = p.choose s := by
  rw [Set.ncard_def, bounded, encard_height_eq_choose s le_rfl, ENat.toNat_natCast, Fintype.card_fin]
  norm_num [Real.lt_sqrt]

def firstEntry : Submodule ℝ (Sym2 (Fin 2) → ℝ) := coordinate {s(0, 0)}

theorem empty_slice : ¬∃ x ∈ firstEntry, x s(1, 1) = 1 := by
  rintro ⟨x, hx, h⟩
  exact zero_ne_one ((hx s(1, 1) (by decide)).symm.trans h)

theorem firstEntry_rank : finrank ℝ firstEntry = 1 := by
  exact (RationalSubspace.finrank_coordinate _).trans (card_singleton _)

def Y : S := ofMatrix (Matrix.diagonal (Pi.single 0 1)) (Matrix.isHermitian_diagonal _)

theorem firstEntry_witness :
    Y.toMatrix.PosSemidef ∧ ⟪(1 : S), Y⟫ = 1 ∧ (coef Y).ofLp ∈ firstEntry := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Y, toMatrix_ofMatrix, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Pi.single_apply]
  · simp [Y, inner_eq_trace, Matrix.trace_diagonal]
  · intro q hq
    induction q using Sym2.ind with
    | mk i j =>
      fin_cases i <;> fin_cases j <;>
        simp [Y] at hq ⊢

theorem zero_rows : rowMap (perturb (0 : Fin 2 → S) (0 : U)) = 0 := by
  have hp (i) : perturb (0 : Fin 2 → S) (0 : U) i = 0 := by
    ext j k
    simp [perturb_apply]
  ext Z i
  simp [hp]

theorem zero_primal_margin (b : V) (hb : b ≠ 0) :
    sdpPrimalMargin (0 : S →L[ℝ] V) b = 0 := by
  apply le_antisymm
  · rw [← not_lt, sdpPrimalMargin_pos_iff]
    rintro ⟨x, h, _⟩
    simpa using h.diag_pos (i := 0)
  · rw [sdpPrimalMargin_nonneg_iff]
    exact ⟨-b, neg_ne_zero.mpr hb, by simpa using
      (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef),
      by simp⟩

theorem zero_dual_margin :
    sdpDualMargin (0 : S →L[ℝ] V) (-1) = 0 := by
  apply le_antisymm
  · rw [← not_lt, sdpDualMargin_pos_iff]
    rintro ⟨x, h⟩
    have hd := h.diag_pos (i := 0)
    norm_num at hd
  · rw [sdpDualMargin_nonneg_iff]
    exact .inr ⟨EuclideanSpace.single 0 1, by simp, by simpa using
      (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)⟩

theorem both_events (b : V) (hb : b ≠ 0) :
    PrimalMatrixEvent 0 b 16 firstEntry (0 : U) ∧ DualMatrixEvent 0 (-1) 16 firstEntry (0 : U) := by
  obtain ⟨hp, ht, he⟩ := firstEntry_witness
  have hd : PenalizedMinimizer.distance (coef Y) firstEntry ≤ ((16 : ℝ) ^ 60)⁻¹ :=
    HeightRange.approximates_iff_distance_le.mp
      ⟨_, he, by rw [WithLp.toLp_ofLp, sub_self, norm_zero]; positivity⟩
  unfold PrimalMatrixEvent DualMatrixEvent
  simp only [zero_rows, zero_primal_margin b hb, zero_dual_margin, abs_zero, max_self]
  exact ⟨⟨by positivity, Y, 0, hp, le_rfl, by rw [ht, add_zero], by simp, by simpa [ht] using hd⟩,
    ⟨by positivity, Y, hp, ht, by simp [ht], hd⟩⟩

section Transfer

variable {n m : ℕ} [NeZero n] [NeZero m] {B : ℝ}
  {a : Fin m → SymmetricMatrix (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
  {F : Submodule ℝ (Fin m → ℝ)}

private theorem precision (hB : 16 ≤ B) : (B ^ 160)⁻¹ ≤ (B ^ 56)⁻¹ := by
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))

theorem primal_transfer {b : EuclideanSpace ℝ (Fin m)} (hB : 16 ≤ B) (hm : (m : ℝ) ≤ B)
    (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B) (hb : ‖b.ofLp‖ ≤ B)
    (hf : |sdpPrimalMargin (rowMap a) b| ≤ (B ^ 160)⁻¹)
    (hx : ‖x.ofLp‖ = 1)
    (hopt : min ((rowMap a).adjoint x).minEigenvalue (-⟪b, x⟫) = sdpPrimalMargin (rowMap a) b)
    (hd : PenalizedMinimizer.distance (‖x.ofLp‖⁻¹ • x) F ≤ (B ^ 60)⁻¹) :
    -(B ^ 56)⁻¹ ≤ sdpPrimalMarginOn (rowMap a) b
      (F.map (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv.toLinearMap) ∧
      sdpPrimalMargin (rowMap a) b ≤ (B ^ 56)⁻¹ :=
  ⟨sdpPrimalMarginOn_lower_of_approx (A := rowMap a) (x := x) (E := F) hB
    (by simpa only [Fintype.card_fin] using hm)
    (fun _ h => sum_abs_le_mul_trace_of_opNorm_sum_le ha h) hx hb
    ((abs_le.mp hf).1.trans_eq hopt.symm) (HeightRange.approximates_iff_distance_le.mpr hd),
    (le_of_abs_le hf).trans (precision hB)⟩

theorem dual_transfer {c : SymmetricMatrix (Fin n)} {t : ℝ} (hB : 16 ≤ B) (hm : (m : ℝ) ≤ B)
    (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B)
    (hf : |sdpDualMargin (rowMap a) c| ≤ (B ^ 160)⁻¹)
    (ht : 0 ≤ t) (hx : ‖(t, x.ofLp)‖ = 1)
    (hopt : (t • c + (rowMap a).adjoint x).minEigenvalue = sdpDualMargin (rowMap a) c)
    (hd : PenalizedMinimizer.distance (‖x.ofLp‖⁻¹ • x) F ≤ (B ^ 60)⁻¹) :
    -(B ^ 56)⁻¹ ≤ sdpDualMarginOn (rowMap a) c
      (F.map (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv.toLinearMap) ∧
      sdpDualMargin (rowMap a) c ≤ (B ^ 56)⁻¹ :=
  ⟨sdpDualMarginOn_lower_of_approx (A := rowMap a) (x := x) (E := F) hB
    (by simpa only [Fintype.card_fin] using hm)
    (fun _ h => sum_abs_le_mul_trace_of_opNorm_sum_le ha h) ht hx
    ((abs_le.mp hf).1.trans_eq hopt.symm) (HeightRange.approximates_iff_distance_le.mpr hd),
    (le_of_abs_le hf).trans (precision hB)⟩

end Transfer

end Optimlib.Examples.MatrixSubspace

#print axioms Optimlib.expect_le_of_finite_cover
#print axioms Optimlib.minEigenvalue_add_adjoint_lower
#print axioms Optimlib.sdpPrimalMarginOn_lower_of_approx_general
#print axioms Optimlib.sdpDualMarginOn_lower_of_approx_general
#print axioms Optimlib.sdpPrimalMarginOn_lower_of_approx
#print axioms Optimlib.sdpDualMarginOn_lower_of_approx
#print axioms Optimlib.PolynomialCount.finrank_slice_ker
#print axioms Optimlib.PolynomialCount.exists_slice_coordinates_of_nonempty
#print axioms Optimlib.PolynomialCount.exists_slice_coordinates
#print axioms Optimlib.PolynomialCount.exists_slice_with_scalar
#print axioms Optimlib.PolynomialCount.expect_le_of_prediction_cover
#print axioms Optimlib.RationalSubspace.IsRational.exists_coordinate_of_height_lt_sqrt_two
#print axioms Optimlib.RationalSubspace.IsRational.height_eq_one_iff
#print axioms Optimlib.RationalSubspace.encard_height_eq_choose
#print axioms Optimlib.RationalSubspace.finite_height_le
#print axioms Optimlib.RationalSubspace.bounded
#print axioms Optimlib.RationalSubspace.finite_bounded
#print axioms Optimlib.RationalSubspace.expect_bounded_le
#print axioms Optimlib.RationalSubspace.expect_bounded_le_of_count
#print axioms Optimlib.RationalSubspace.expect_small_height_le
#print axioms Optimlib.HeightRange.approximates_iff_distance_le
#print axioms Optimlib.SymmetricMatrix.exists_diagonal_fit
#print axioms Optimlib.SymmetricMatrix.exists_diagonal_fit_le
#print axioms Optimlib.SymmetricGrid.diagonalEntries
#print axioms Optimlib.SymmetricGrid.card_diagonalEntries
#print axioms Optimlib.SymmetricGrid.upper_perturb
#print axioms Optimlib.SymmetricGrid.DiagonalFit
#print axioms Optimlib.SymmetricGrid.diagonal_predictions
#print axioms Optimlib.SymmetricGrid.expect_le_of_diagonal_fits
#print axioms Optimlib.SymmetricGrid.NearMatrix
#print axioms Optimlib.SymmetricGrid.expect_le_of_near_matrix
#print axioms Optimlib.SymmetricGrid.PrimalMatrixEvent
#print axioms Optimlib.SymmetricGrid.DualMatrixEvent
#print axioms Optimlib.SymmetricGrid.PrimalMatrixEvent.witness
#print axioms Optimlib.SymmetricGrid.DualMatrixEvent.witness
#print axioms Optimlib.SymmetricGrid.primal_matrix_event_le
#print axioms Optimlib.SymmetricGrid.dual_matrix_event_le
#print axioms Optimlib.Examples.MatrixSubspace.unit_height_count
#print axioms Optimlib.Examples.MatrixSubspace.firstEntry
#print axioms Optimlib.Examples.MatrixSubspace.empty_slice
#print axioms Optimlib.Examples.MatrixSubspace.firstEntry_rank
#print axioms Optimlib.Examples.MatrixSubspace.Y
#print axioms Optimlib.Examples.MatrixSubspace.firstEntry_witness
#print axioms Optimlib.Examples.MatrixSubspace.zero_rows
#print axioms Optimlib.Examples.MatrixSubspace.zero_primal_margin
#print axioms Optimlib.Examples.MatrixSubspace.zero_dual_margin
#print axioms Optimlib.Examples.MatrixSubspace.both_events
#print axioms Optimlib.Examples.MatrixSubspace.primal_transfer
#print axioms Optimlib.Examples.MatrixSubspace.dual_transfer
