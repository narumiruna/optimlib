import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.RecordLabels

open Finset Module ProfileRecord RationalSubspace PenalizedMinimizer PairedSavings
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
  {W R B H p : ℝ} {A L : ℕ} {F u : ℕ → ℝ} {b : Basis κ ℤ (integerLattice E)}
  {θ : κ → ℝ} {P : κ → ι}

theorem fresh_power (h : LabelSchedule W R B H p A F b θ)
    (hg : PowerGrid.Bounds A L p (cost W E) u F) (hW : 1 < W)
    (Q : Finset (κ → ℤ)) (hQ : Q.Nonempty) (hq : ∀ q ∈ Q, IsLabel b P q)
    (i : ℕ) (hi : i ∈ Ioc 0 L) (c : ℝ) :
    (𝔼 q ∈ Q, if |(∑ j, θ j * (q j : ℝ)) - c| ≤ 10 * R ^ (40 - PowerGrid.scale A L u i)
      then (1 : ℝ) else 0) ≤
        W ^ (-alphabet L (cost W E) (Real.logb W Q.card) (PowerGrid.fraction p u) i) := by
  exact (h.power hg i hi P).expect_le hW (by simp [PowerGrid.fraction, hg.grid.last]) Q hQ hq c

theorem final_small {η : ℝ} (h : LabelSchedule W R B H p A F b θ)
    (hg : RecordGrid.Bounds A (finrank ℝ E) B H (cost W E) η F)
    (s : Finset (κ → ℤ)) (hs : ∀ q ∈ s, IsLabel b P q) (c : ℝ)
    (hc : ∀ q ∈ s, |(∑ j, θ j * (q j : ℝ)) - c| ≤ 10 * (R ^ RecordGrid.step A η) ^
      (40 - (RecordGrid.scale A η (RecordGrid.stages η) : ℝ))) : s.card ≤ 1 := by
  have hL := hg.stages_pos
  apply (h.small hg _ (mem_Ioc.mpr ⟨hL, le_rfl⟩) P s c hs hc).2
  exact div_self (by positivity)

theorem final_power (h : LabelSchedule W R B H p A F b θ)
    (hg : PowerGrid.Bounds A L p (cost W E) u F)
    (s : Finset (κ → ℤ)) (hs : ∀ q ∈ s, IsLabel b P q) (c : ℝ)
    (hc : ∀ q ∈ s, |(∑ j, θ j * (q j : ℝ)) - c| ≤ 10 * R ^ (40 - PowerGrid.scale A L u L)) :
    s.card ≤ 1 := by
  have hL := hg.grid.length
  exact (h.power hg L (mem_Ioc.mpr ⟨by omega, le_rfl⟩) P s c hs hc).2
    (by simp [PowerGrid.fraction, hg.grid.last])

open RecordPrecision Real SymmetricMatrix in
theorem matrix_schedule {n m ℓ : ℕ} [NeZero m] {C ξ : ℝ} (D : DenseSDP n m)
    {x : EuclideanSpace ℝ (Fin m)} {Y : SymmetricMatrix (Fin n)}
    {U : Submodule ℝ (Sym2 (Fin n) → ℝ)}
    (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ)
    (hp : Parameters m B C ξ)
    (h : let W := (2 : ℝ) ^ ℓ
         let R := (2 : ℝ) ^ bits m (D.inputBits .full ℓ) C
         Scheduled W R B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A
           (jointF W R x (coef Y)) (jointG W R x (coef Y)) (coef Y) U) :
    let W := (2 : ℝ) ^ ℓ
    let R := (2 : ℝ) ^ bits m (D.inputBits .full ℓ) C
    let b := finBasis ℤ (integerLattice U)
    ∃ θ, ‖coef Y - WithLp.toLp 2 (∑ i, θ i • integerPoint (b i).val)‖ ≤ (R ^ (A - 1))⁻¹ ∧
      LabelSchedule W R B (log (log m)) (exponent m) A (jointF W R x (coef Y)) b θ := by
  intro W R b
  obtain ⟨θ, hθ⟩ := h.exists_coordinates b
  obtain ⟨_, _, _, _, _, _, _, hlabel⟩ := D.record_labels hn hd hw hp h (fun _ => min_le_right _ _) b
  exact ⟨θ, hθ, hlabel θ hθ⟩

end Optimlib.Examples.RecordLabels

#print axioms Optimlib.Examples.RecordLabels.fresh_power
#print axioms Optimlib.Examples.RecordLabels.final_small
#print axioms Optimlib.Examples.RecordLabels.final_power
#print axioms Optimlib.Examples.RecordLabels.matrix_schedule

#print axioms Optimlib.RationalSubspace.abs_minor_le_height
#print axioms Optimlib.RationalSubspace.exists_transverse
#print axioms Optimlib.exists_representatives_of_integer_fibers
#print axioms Optimlib.RationalSubspace.IntegerSlab
#print axioms Optimlib.RationalSubspace.IntegerSlab.exists_subspace
#print axioms Optimlib.RationalSubspace.finite_labels
#print axioms Optimlib.RationalSubspace.ncard_labels_le
#print axioms Optimlib.RationalSubspace.three_le_ncard_labels
#print axioms Optimlib.RationalSubspace.IsLabel
#print axioms Optimlib.RationalSubspace.labelForm
#print axioms Optimlib.RationalSubspace.IsLabel.basis_apply
#print axioms Optimlib.RationalSubspace.IsLabel.apply_sum
#print axioms Optimlib.RationalSubspace.IsLabel.integral
#print axioms Optimlib.RationalSubspace.IsLabel.bound
#print axioms Optimlib.RationalSubspace.IsLabel.eq_of_eqOn
#print axioms Optimlib.RationalSubspace.IntegerSlab.card_le_of_one_lt
#print axioms Optimlib.RationalSubspace.LabelBound
#print axioms Optimlib.RationalSubspace.labelBound_of_cost
#print axioms Optimlib.RationalSubspace.exists_label_minor
#print axioms Optimlib.RationalSubspace.exists_alphabet
#print axioms Optimlib.RationalSubspace.LabelBound.expect_le
#print axioms Optimlib.ProfileRecord.LabelSchedule
#print axioms Optimlib.ProfileRecord.Scheduled.exists_coordinates
#print axioms Optimlib.ProfileRecord.Scheduled.labelSchedule
#print axioms Optimlib.ProfileRecord.power_tolerance
#print axioms Optimlib.ProfileRecord.small_tolerance
#print axioms Optimlib.RationalSubspace.IsRational.inf_ker
#print axioms Optimlib.DenseSDP.record_labels
