import Optimlib

set_option autoImplicit false

open Optimlib Optimlib.RecordPrecision Optimlib.SymmetricMatrix

namespace Optimlib.Examples.DenseRecord

theorem entry_weight_boundary :
    DenseSDP.entryWeight 3 (-8) = 0 ∧ DenseSDP.entryWeight 3 64 = 2 := by
  norm_num [DenseSDP.entryWeight]
  rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem all_large_dimensions {B C ξ : ℝ} (hB : 1000000000000000 ≤ B)
    (hC : 1 ≤ C) (hξ : 0 < ξ) (hξ' : ξ ≤ 0.001) :
    ∃ m₀, ∀ {n m ℓ : ℕ} [NeZero m] (P : DenseSDP n m), m₀ ≤ m → 2 ≤ n →
      m < n * (n + 1) / 2 → (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ →
      ∀ (x : EuclideanSpace ℝ (Fin m)) (Y : SymmetricMatrix (Fin n)),
        ‖x.ofLp‖ = 1 → Y.toMatrix.trace = 1 → P.RecordCases ℓ B C ξ x Y := by
  obtain ⟨m₀, h⟩ := exists_parameters hB hC hξ hξ'
  exact ⟨m₀, fun {_ m _} _ P hm hn hd hw _ _ hx hY =>
    P.record_cases hn hd hw (h m hm) hx hY⟩

theorem both_directions {n m ℓ : ℕ} [NeZero m] [NeZero n] (P : DenseSDP n m)
    {B C ξ : ℝ} (hp : Parameters m B C ξ) (hb : P.b ≠ 0)
    {u v : DenseSDP.Draw .full n m ℓ}
    (hf : ∀ w ∈ ({u, v} : Finset _), |sdpPrimalMargin (rowMap (P.sample .full w)) P.rhs| ≤
      ((2 : ℝ) ^ precision m (P.inputBits .full ℓ) B C ξ)⁻¹)
    {x y : EuclideanSpace ℝ (Fin m)} {Y Z : SymmetricMatrix (Fin n)}
    (h : PrimalMarginPair (rowMap (P.sample .full u)) P.rhs x Y)
    (h' : PrimalMarginPair (rowMap (P.sample .full v)) P.rhs y Z) :
    let D := (2 : ℝ) ^ (10 * P.inputBits .full ℓ)
    let t := (((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C) ^ horizon m B ξ)⁻¹
    let A := rowMap (P.sample .full u)
    let A' := rowMap (P.sample .full v)
    inner ℝ y ((A - A') Y) / (t * t) ≤ (D ^ 34)⁻¹ ∧
      inner ℝ x ((A' - A) Z) / (t * t) ≤ (D ^ 34)⁻¹ := by
  have hq : (1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ m := by
    rw [one_pow]
    exact one_le_pow₀ (one_le_pow₀ one_le_two)
  have hu := hf u (by simp)
  have hv := hf v (by simp)
  simpa only [one_pow, mul_one] using And.intro
    (P.primal_record_cross hp hb hu hv h h' le_rfl le_rfl hq)
    (P.primal_record_cross hp hb hv hu h' h le_rfl le_rfl hq)

end Optimlib.Examples.DenseRecord

#print axioms Optimlib.Examples.DenseRecord.entry_weight_boundary
#print axioms Optimlib.Examples.DenseRecord.all_large_dimensions
#print axioms Optimlib.Examples.DenseRecord.both_directions

#print axioms Optimlib.PrimalMarginPair
#print axioms Optimlib.DualMarginPair
#print axioms Optimlib.PrimalMarginPair.norm_eq_one
#print axioms Optimlib.PrimalMarginPair.posSemidef
#print axioms Optimlib.PrimalMarginPair.trace_eq_one
#print axioms Optimlib.DualMarginPair.norm_eq_one
#print axioms Optimlib.DualMarginPair.posSemidef
#print axioms Optimlib.DualMarginPair.trace_eq_one
#print axioms Optimlib.exists_primalMarginPair
#print axioms Optimlib.exists_dualMarginPair
#print axioms Optimlib.PrimalMarginPair.residual_le
#print axioms Optimlib.DualMarginPair.residual_le
#print axioms Optimlib.PrimalMarginPair.cross_le
#print axioms Optimlib.DualMarginPair.cross_le
#print axioms Optimlib.DenseSDP.entryWeight
#print axioms Optimlib.DenseSDP.entryWeight_eq_zero_or_one_lt
#print axioms Optimlib.DenseSDP.entryWeight_nonneg
#print axioms Optimlib.DenseSDP.entryWeight_le_numBits_div
#print axioms Optimlib.DenseSDP.abs_le_of_entryWeight_le
#print axioms Optimlib.DenseSDP.sum_entryWeight_le_sum_numBits_div
#print axioms Optimlib.DenseSDP.sum_entryWeight_le
#print axioms Optimlib.DenseSDP.sum_upper_entryWeight_le
#print axioms Optimlib.DenseSDP.matrixWeight
#print axioms Optimlib.DenseSDP.largeMatrixCount
#print axioms Optimlib.DenseSDP.entryWeight_le_matrixWeight
#print axioms Optimlib.DenseSDP.matrixWeight_eq_of_max
#print axioms Optimlib.DenseSDP.exists_upper_matrixWeight
#print axioms Optimlib.DenseSDP.matrixWeight_nonneg
#print axioms Optimlib.DenseSDP.matrixWeight_eq_zero_or_one_lt
#print axioms Optimlib.DenseSDP.abs_le_of_matrixWeight_le
#print axioms Optimlib.DenseSDP.sum_matrixWeight_le_sum_upper
#print axioms Optimlib.DenseSDP.sum_matrixWeight_le
#print axioms Optimlib.DenseSDP.sum_matrixWeight_le_of_scale
#print axioms Optimlib.DenseSDP.sum_matrixWeight_le_of_ceil
#print axioms Optimlib.DenseSDP.largeMatrixCount_mul_max_le_sum_matrixWeight
#print axioms Optimlib.DenseSDP.largeMatrixCount_zero_le_sum_matrixWeight
#print axioms Optimlib.DenseSDP.largeMatrixCount_zero_le
#print axioms Optimlib.DenseSDP.largeMatrixCount_le
#print axioms Optimlib.DenseSDP.largeMatrixCount_mul_le_of_scale
#print axioms Optimlib.DenseSDP.RecordCases
#print axioms Optimlib.DenseSDP.record_bounds
#print axioms Optimlib.DenseSDP.record_cases
#print axioms Optimlib.DenseSDP.primal_record
#print axioms Optimlib.DenseSDP.dual_record
#print axioms Optimlib.DenseSDP.primal_record_cross
#print axioms Optimlib.DenseSDP.dual_record_cross
#print axioms Optimlib.DenseSDP.record_matrixWeight_le
#print axioms Optimlib.DenseSDP.record_small_charge
#print axioms Optimlib.DenseSDP.record_large_charge
#print axioms Optimlib.DenseSDP.LowPair
#print axioms Optimlib.DenseSDP.exists_record_low_le
