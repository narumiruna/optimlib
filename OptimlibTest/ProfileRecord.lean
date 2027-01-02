import Optimlib

set_option autoImplicit false

open Optimlib Optimlib.PenalizedMinimizer Optimlib.PairedSavings

namespace Optimlib.Examples.ProfileRecord

theorem chain {ι : Type*} [Fintype ι] {W R : ℝ} (hW : 1 < W) (hR : 1 ≤ R)
    (v : EuclideanSpace ℝ ι) :
    ∃ U : ℕ → Submodule ℝ (ι → ℝ), Monotone U ∧
      ∀ s E, IsChoice W R v s E ↔ E = U s := by
  choose U hU using ApproximationProfile.G_attained hW R v
  refine ⟨U, fun s t hst => (hU s).1.le (hU t).1 hW hR hst (isSubmodular hW R v s),
    fun s E => ⟨fun h => h.unique (hU s).1 hW hR (isSubmodular hW R v s), ?_⟩⟩
  rintro rfl
  exact (hU s).1

theorem rounded_small {A e : ℕ} {B H β δ b m : ℝ} {F D : ℕ → ℝ}
    (h : RecordGrid.Bounds A e B H β δ F) (hb : 0 ≤ b) (hb' : b ≤ β)
    (hD : ∀ i, 0 < i → i < RecordGrid.stages δ → D i ≤ D (i + 1)) :
    let L := RecordGrid.stages δ
    let q := alphabet L β b (RecordGrid.fraction δ)
    netCharge L D (roundedAlphabet L q) (roundDown ∘ RecordGrid.reverseExponent δ β) m ≤
      m * b - 0.026 * max (D L - m) 0 := by
  have ha := h.payments b hb hb'
  exact rounded_netCharge_le h.stages_pos hD ha.q0 ha.mono ha.qL
    (by simp [RecordGrid.reverseExponent]) ha.gap

theorem rounded_large {A L : ℕ} {p β b m : ℝ} {u F D : ℕ → ℝ}
    (h : PowerGrid.Bounds A L p β u F) (hb : 0 ≤ b) (hb' : b ≤ β)
    (hD : ∀ i, 0 < i → i < L → D i ≤ D (i + 1)) :
    let q := alphabet L β b (PowerGrid.fraction p u)
    netCharge L D (roundedAlphabet L q) (roundDown ∘ PowerGrid.reverseExponent L p β u) m ≤
      m * b - 0.026 * max (D L - m) 0 := by
  have ha := h.payments b hb hb'
  exact rounded_netCharge_le (lt_of_lt_of_le (by decide) h.grid.length) hD ha.q0 ha.mono ha.qL
    (by simp [PowerGrid.reverseExponent]) ha.gap

theorem alphabet_cutoff :
    alphabet 2 1 0.502 (fun _ => 0.5) 1 = 0.001 ∧
    alphabet 2 1 0.5019 (fun _ => 0.5) 1 = 0 ∧
    alphabet 2 1 0.0001 (fun _ => 1) 2 = 0.0001 := by
  norm_num [alphabet]

end Optimlib.Examples.ProfileRecord

#print axioms Optimlib.Examples.ProfileRecord.chain
#print axioms Optimlib.Examples.ProfileRecord.rounded_small
#print axioms Optimlib.Examples.ProfileRecord.rounded_large
#print axioms Optimlib.Examples.ProfileRecord.alphabet_cutoff

#print axioms Optimlib.RationalSubspace.exists_basis_extension
#print axioms Optimlib.gram_det_append
#print axioms Optimlib.gram_det_extension_le
#print axioms Optimlib.RationalSubspace.columnGram
#print axioms Optimlib.RationalSubspace.height_sq_le_det_columnGram
#print axioms Optimlib.PenalizedMinimizer.isSubmodular
#print axioms Optimlib.PairedSavings.forward
#print axioms Optimlib.PairedSavings.alphabet
#print axioms Optimlib.PairedSavings.HasPayments
#print axioms Optimlib.PairedSavings.hasPayments
#print axioms Optimlib.RecordGrid.width
#print axioms Optimlib.RecordGrid.stages
#print axioms Optimlib.RecordGrid.step
#print axioms Optimlib.RecordGrid.precision
#print axioms Optimlib.RecordGrid.scale
#print axioms Optimlib.RecordGrid.forwardIndex
#print axioms Optimlib.RecordGrid.reverseIndex
#print axioms Optimlib.RecordGrid.StageBounds
#print axioms Optimlib.RecordGrid.Bounds
#print axioms Optimlib.RecordGrid.of_selected
#print axioms Optimlib.RecordGrid.Bounds.error_le
#print axioms Optimlib.RecordPrecision.sigma
#print axioms Optimlib.RecordPrecision.exponent
#print axioms Optimlib.RecordPrecision.bits
#print axioms Optimlib.RecordPrecision.horizon
#print axioms Optimlib.RecordPrecision.Bounds
#print axioms Optimlib.RecordPrecision.exists_threshold
#print axioms Optimlib.RecordPrecision.bounds
#print axioms Optimlib.RecordPrecision.scale_bits_le
#print axioms Optimlib.RecordPrecision.scale_bounds
#print axioms Optimlib.RecordPrecision.precision
#print axioms Optimlib.RecordPrecision.Parameters
#print axioms Optimlib.RecordPrecision.exists_parameters
#print axioms Optimlib.RecordPrecision.Budget
#print axioms Optimlib.RecordPrecision.Bounds.budget
#print axioms Optimlib.RecordPrecision.Budget.tolerance
#print axioms Optimlib.RecordPrecision.Budget.residual
#print axioms Optimlib.RecordPrecision.Budget.cross
#print axioms Optimlib.ProfileRecord.jointF
#print axioms Optimlib.ProfileRecord.jointG
#print axioms Optimlib.ProfileRecord.IsRecord
#print axioms Optimlib.ProfileRecord.jointF_monotone
#print axioms Optimlib.ProfileRecord.jointG_monotone
#print axioms Optimlib.ProfileRecord.jointG_le_jointF_add
#print axioms Optimlib.ProfileRecord.bounds
#print axioms Optimlib.ProfileRecord.exists_record
#print axioms Optimlib.PowerGrid.IsGrid
#print axioms Optimlib.PowerGrid.IsGrid.nonneg
#print axioms Optimlib.PowerGrid.IsGrid.le_one
#print axioms Optimlib.PowerGrid.exists_grid
#print axioms Optimlib.PowerGrid.reserve
#print axioms Optimlib.PowerGrid.reverse
#print axioms Optimlib.PowerGrid.reserve_pos
#print axioms Optimlib.PowerGrid.reserve_le
#print axioms Optimlib.PowerGrid.reserve_lower
#print axioms Optimlib.PowerGrid.reverse_lower
#print axioms Optimlib.PowerGrid.reverse_gap
#print axioms Optimlib.PowerGrid.reverse_strictAntiOn
#print axioms Optimlib.PowerGrid.reverse_nonneg
#print axioms Optimlib.PowerGrid.reverse_le_one
#print axioms Optimlib.PowerGrid.chord_left
#print axioms Optimlib.PowerGrid.chord_right
#print axioms Optimlib.PowerGrid.pair
#print axioms Optimlib.PowerGrid.cost_lower
#print axioms Optimlib.PowerGrid.first_scale
#print axioms Optimlib.PowerGrid.costIndex
#print axioms Optimlib.PowerGrid.costIndex_bounds
#print axioms Optimlib.PowerGrid.scale
#print axioms Optimlib.PowerGrid.padding
#print axioms Optimlib.PowerGrid.reverseScale
#print axioms Optimlib.PowerGrid.fraction
#print axioms Optimlib.PowerGrid.reverseExponent
#print axioms Optimlib.PowerGrid.StageBounds
#print axioms Optimlib.PowerGrid.Bounds
#print axioms Optimlib.PowerGrid.IsGrid.payments
#print axioms Optimlib.PowerGrid.IsGrid.bounds
#print axioms Optimlib.RecordPrecision.length_bounds
#print axioms Optimlib.RecordPrecision.length_sq
#print axioms Optimlib.RecordGrid.fraction
#print axioms Optimlib.RecordGrid.reverseExponent
#print axioms Optimlib.RecordGrid.Bounds.payments
#print axioms Optimlib.ProfileRecord.Scheduled
#print axioms Optimlib.ProfileRecord.IsRecord.scheduled
#print axioms Optimlib.ProfileRecord.HighCost
#print axioms Optimlib.ProfileRecord.highCost_iff
#print axioms Optimlib.ProfileRecord.Alternatives
#print axioms Optimlib.ProfileRecord.alternatives
#print axioms Optimlib.TranslationError.div_le
#print axioms Optimlib.TranslationError.sq_le
#print axioms Optimlib.TranslationError.mul_sq_le
#print axioms Optimlib.TranslationError.negligible
#print axioms Optimlib.TranslationError.separation_lt
#print axioms Optimlib.TranslationError.radius_mul_width
#print axioms Optimlib.TranslationError.abs_sub_lt
#print axioms Optimlib.TranslationError.shift
#print axioms Optimlib.TranslationError.shift_index_eq
#print axioms Optimlib.TranslationError.recover_indices
