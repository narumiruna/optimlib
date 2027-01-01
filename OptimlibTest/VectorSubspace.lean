import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace Optimlib.Examples.VectorSubspace

open SymmetricGrid

local notation "S" => SymmetricMatrix (Fin 2)
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem sparse_endpoint {W : ℕ} [NeZero W] {B : ℝ} (base : Fin 2 → S) (b : V) (c : S)
    (hB : 16 ≤ B) (ha : ∀ u : SymmetricGrid 2 2 W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hc : c.minEigenvalue ≤ -B⁻¹)
    (hw : (2 : ℝ) ^ (1156 : ℝ) ≤ W) :
    (𝔼 u : SymmetricGrid 2 2 W, if PrimalSparseEvent base b B 1 u then (1 : ℝ) else 0) ≤
      (W : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (𝔼 u : SymmetricGrid 2 2 W, if DualSparseEvent base c B 1 u then (1 : ℝ) else 0) ≤
      (W : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hnB : (2 : ℝ) ^ (2 : ℕ) ≤ B := by linarith
  have hmB : ((2 : ℕ) : ℝ) ≤ B := by push_cast; linarith
  have hgap : ((1 : ℕ) : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) := by norm_num
  have hw' : ((2 : ℕ) : ℝ) ^ (578 / (1 / 2 : ℝ)) ≤ W := by
    rw [show 578 / (1 / 2 : ℝ) = 1156 by norm_num, Nat.cast_ofNat]
    exact hw
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  rw [show (1 / 2 : ℝ) = (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) / 2 by norm_num]
  exact ⟨primal_sparse_le le_rfl le_rfl (by decide) (by decide) base b hB hnB hmB ha hb hη hgap hw',
    dual_sparse_le le_rfl le_rfl (by decide) (by decide) base c hB hnB hmB ha hc hη hgap hw'⟩

end Optimlib.Examples.VectorSubspace

#print axioms Optimlib.PivotRecords.exists_chart
#print axioms Optimlib.PivotRecords.Active.sign
#print axioms Optimlib.PivotRecords.Active.sign_cases
#print axioms Optimlib.PivotRecords.pencil
#print axioms Optimlib.PivotRecords.Fits
#print axioms Optimlib.PivotRecords.draw
#print axioms Optimlib.PivotRecords.known
#print axioms Optimlib.PivotRecords.prediction
#print axioms Optimlib.PivotRecords.exists_fit
#print axioms Optimlib.PivotRecords.known_pencil_eq
#print axioms Optimlib.PivotRecords.predictionBound
#print axioms Optimlib.PivotRecords.predictionBound_lt
#print axioms Optimlib.PivotRecords.prediction_error
#print axioms Optimlib.PivotRecords.has_predictions
#print axioms Optimlib.PivotRecords.expect_le_of_fits
#print axioms Optimlib.expect_le_of_sparse_cover
#print axioms Optimlib.sparse_probability_le
#print axioms Optimlib.SymmetricGrid.primal_subspace_le
#print axioms Optimlib.SymmetricGrid.dual_subspace_le
#print axioms Optimlib.SymmetricGrid.PrimalSparseEvent
#print axioms Optimlib.SymmetricGrid.DualSparseEvent
#print axioms Optimlib.SymmetricGrid.primal_sparse_le
#print axioms Optimlib.SymmetricGrid.dual_sparse_le
#print axioms Optimlib.Examples.VectorSubspace.sparse_endpoint
