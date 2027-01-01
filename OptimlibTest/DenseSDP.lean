import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators

noncomputable section

namespace Optimlib.Examples.DenseSDP

def singular : Optimlib.DenseSDP 2 1 where
  A₀ := Matrix.diagonal ![-1 / 3, 0]
  b := ![1 / 5]
  A := 0
  symm₀ := Matrix.isSymm_diagonal _
  symm := fun _ => Matrix.isSymm_zero

theorem not_psd : ¬ singular.cost.toMatrix.PosSemidef := by
  intro h
  have h₀ := h.diag_nonneg (i := 0)
  norm_num [Optimlib.DenseSDP.cost_apply, singular] at h₀

theorem singular_gap :
    1 / (2 : ℝ) ^ (10 * singular.denseBits) ≤ -singular.cost.minEigenvalue :=
  singular.cost_gap not_psd

theorem bit_counts (ℓ : ℕ) :
    singular.inputBits .full ℓ = singular.encode.length + 3 * ℓ ∧
    singular.inputBits .identity ℓ = singular.encode.length + ℓ := by
  rw [Optimlib.DenseSDP.encode_length, Optimlib.DenseSDP.inputBits_full,
    Optimlib.DenseSDP.inputBits_identity]
  norm_num

theorem zero_bits (g : GridNoise) :
    singular.inputBits g 0 = singular.denseBits ∧
    Fintype.card (Optimlib.DenseSDP.Draw g 2 1 0) = 1 := by
  rw [Optimlib.DenseSDP.inputBits, SymmetricGrid.card_bitIndex, SymmetricGrid.card]
  simp

theorem full_primal (ℓ : ℕ) :
    (𝔼 u : Optimlib.DenseSDP.Draw .full 2 1 ℓ,
      if |sdpPrimalMargin (rowMap (SymmetricGrid.perturb singular.rows u)) singular.rhs| ≤
        1 / 2 ^ (16 * (singular.denseBits + 3 * ℓ)) then (1 : ℝ) else 0) ≤ 4 / 2 ^ ℓ := by
  have hb : singular.b ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [singular] at this
  have h := singular.primal_margin_small .full hb ℓ
  rw [Optimlib.DenseSDP.inputBits_full] at h
  norm_num [GridNoise.order, Optimlib.DenseSDP.sample] at h ⊢
  exact h

theorem identity_dual (ℓ : ℕ) :
    (𝔼 u : Optimlib.DenseSDP.Draw .identity 2 1 ℓ,
      if |sdpDualMargin (rowMap (SymmetricGrid.perturbIdentity singular.rows u)) singular.cost| ≤
        1 / 2 ^ (16 * (singular.denseBits + ℓ)) then (1 : ℝ) else 0) ≤ 2 / 2 ^ ℓ := by
  have h := singular.dual_margin_small .identity not_psd ℓ
  rw [Optimlib.DenseSDP.inputBits_identity] at h
  norm_num [GridNoise.order, Optimlib.DenseSDP.sample] at h ⊢
  exact h

end Optimlib.Examples.DenseSDP

#print axioms Optimlib.natCode
#print axioms Optimlib.natCode_zero
#print axioms Optimlib.natCode_bit
#print axioms Optimlib.natCode_length
#print axioms Optimlib.natCode_prefix
#print axioms Optimlib.rationalBits
#print axioms Optimlib.rationalCode
#print axioms Optimlib.rationalCode_length
#print axioms Optimlib.rationalCode_prefix
#print axioms Optimlib.rationalBits_pos
#print axioms Optimlib.rationalBits_add_nat_le
#print axioms Optimlib.GridNoise
#print axioms Optimlib.GridNoise.order
#print axioms Optimlib.DenseSDP
#print axioms Optimlib.DenseSDP.matrixBits
#print axioms Optimlib.DenseSDP.denseBits
#print axioms Optimlib.DenseSDP.inputBits
#print axioms Optimlib.DenseSDP.inputBits_full
#print axioms Optimlib.DenseSDP.inputBits_identity
#print axioms Optimlib.DenseSDP.inputBits_pos
#print axioms Optimlib.DenseSDP.denseBits_le
#print axioms Optimlib.DenseSDP.dimensions_le
#print axioms Optimlib.DenseSDP.noiseBits_le
#print axioms Optimlib.DenseSDP.castMatrix
#print axioms Optimlib.DenseSDP.cost
#print axioms Optimlib.DenseSDP.rhs
#print axioms Optimlib.DenseSDP.rows
#print axioms Optimlib.DenseSDP.cost_apply
#print axioms Optimlib.DenseSDP.rhs_apply
#print axioms Optimlib.DenseSDP.rows_apply
#print axioms Optimlib.DenseSDP.rhs_ne_zero
#print axioms Optimlib.DenseSDP.Draw
#print axioms Optimlib.DenseSDP.sample
#print axioms Optimlib.DenseSDP.respectsShifts
#print axioms Optimlib.DenseSDP.increment
#print axioms Optimlib.DenseSDP.sample_apply
#print axioms Optimlib.DenseSDP.realized
#print axioms Optimlib.DenseSDP.realized_rows
#print axioms Optimlib.DenseSDP.matrixCode
#print axioms Optimlib.DenseSDP.matrixCode_length
#print axioms Optimlib.DenseSDP.matrixCode_prefix
#print axioms Optimlib.DenseSDP.encode
#print axioms Optimlib.DenseSDP.encode_length
#print axioms Optimlib.DenseSDP.encode_prefix
#print axioms Optimlib.DenseSDP.encode_prefix_heq
#print axioms Optimlib.DenseSDP.realized_denseBits_full_le
#print axioms Optimlib.DenseSDP.realized_denseBits_identity_le
#print axioms Optimlib.DenseSDP.realized_denseBits_le_sq
#print axioms Optimlib.SymmetricMatrix.minEigenvalue_gap_of_rational
#print axioms Optimlib.DenseSDP.rhs_sup_lower_bound
#print axioms Optimlib.DenseSDP.rhs_lower_bound
#print axioms Optimlib.DenseSDP.rhs_upper_bound
#print axioms Optimlib.DenseSDP.cost_gap
#print axioms Optimlib.DenseSDP.sample_norm_le
#print axioms Optimlib.DenseSDP.tolerance_lt
#print axioms Optimlib.DenseSDP.primal_condition
#print axioms Optimlib.DenseSDP.dual_condition
#print axioms Optimlib.DenseSDP.primal_margin_small
#print axioms Optimlib.DenseSDP.dual_margin_small
#print axioms Optimlib.DenseSDP.full_grid_data_bounds
#print axioms Optimlib.GridWidth.identityBits
#print axioms Optimlib.GridWidth.identity_cost_le
#print axioms Optimlib.GridWidth.identity_tail_le
#print axioms Optimlib.GridWidth.identity_bits_le
#print axioms Optimlib.GridWidth.full_bits_le
#print axioms Optimlib.GridWidth.pow_le_of_logb_le
#print axioms Optimlib.Examples.DenseSDP.singular
#print axioms Optimlib.Examples.DenseSDP.not_psd
#print axioms Optimlib.Examples.DenseSDP.singular_gap
#print axioms Optimlib.Examples.DenseSDP.bit_counts
#print axioms Optimlib.Examples.DenseSDP.zero_bits
#print axioms Optimlib.Examples.DenseSDP.full_primal
#print axioms Optimlib.Examples.DenseSDP.identity_dual
