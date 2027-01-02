import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.PowerCharges

open PowerGrid PairedSavings RecordPrecision Module Real Finset

variable {L : ℕ} {p β b A w : ℝ} {u : ℕ → ℝ}

theorem floor_pair (h : IsGrid p β L u) (hp : 1 < p) (hβ : 0.03 ≤ β)
    (hA : β ^ p ≤ A) (hw : 1 ≤ w) :
    let s := fun i => if i = L then A - 100 else (⌊A * u i⌋₊ : ℝ)
    let φ := forward β (fraction p u)
    let ψ := reverseExponent L p β u
    (∑ i ∈ range L with A - s (i+1) < w, (φ (i+1) - φ i)) +
    (∑ i ∈ range L with gap A p u (i+1) < w, (ψ (i+1) - ψ (i+2))) ≤ 14 / reserve p * w := by
  intro s φ ψ
  have hb : 0 ≤ β := by linarith
  have hA₀ := (rpow_nonneg hb _).trans hA
  refine (h.charges hp hβ le_rfl hb).pair_le (a := fun i => A - s i)
    (g := gap A p u) h hp hb hA ?_ (fun _ _ => le_rfl) (.inr hw)
  intro i hi
  apply gap_le_sub h hA₀ hi
  unfold s
  split
  · next he => rw [Nat.succ_eq_add_one, he, h.last]; linarith
  · exact Nat.floor_le (mul_nonneg hA₀ (h.nonneg hi))

theorem zero_weight (h : IsGrid p β L u) (hp : 1 < p) (hβ : 0.03 ≤ β)
    (hA : β ^ p ≤ A) (hb : 0 ≤ b) (hb' : b ≤ β) :
    let q := roundedAlphabet L (alphabet L β b (fraction p u))
    q L = b ∧ (∑ i ∈ range L with gap A p u (i+1) < 0, (q (i+1) - q i)) ≤ 0 := by
  intro q
  refine ⟨?_, ?_⟩
  · simpa only [q, roundedAlphabet, ite_true] using (h.payments hp hβ b hb hb').qL
  simpa only [mul_zero] using (h.rounded_charges hp hβ hb hb').alphabet_le (g := gap A p u)
    h hp (hb.trans hb') hA (fun _ _ => le_rfl) (Or.inl rfl)

theorem rounded_record {n m ℓ t : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)
    {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι} {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ}
    (hp : Parameters m B C ξ)
    (hr : ProfileRecord.Scheduled ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
      B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) t F G v E)
    (he : log m / log (log m) ≤ (finrank ℝ E : ℝ)) (hb : 0 ≤ b)
    (hb' : b ≤ PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E) :
    let β := PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E
    let p := exponent m
    let r := bits m (P.inputBits .full ℓ) C
    ∃ L u, PowerGrid.Bounds t L p β u F ∧
      let φ := roundDown ∘ forward β (fraction p u)
      let ψ := roundDown ∘ reverseExponent L p β u
      let q := roundedAlphabet L (alphabet L β b (fraction p u))
      (∑ i ∈ range L, (P.largeMatrixCount r ((t : ℝ) - 1 - scale t L u (i+1)) : ℝ) *
        (φ (i+1) - φ i)) +
      (∑ i ∈ range L, (P.largeMatrixCount r (padding t p u (i+1)) : ℝ) *
        (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤
          112 * (finrank ℝ E : ℝ) * m / (3 * C * log (log m)) := by
  intro β p r
  obtain ⟨L, u, hg, _, _, hloss⟩ := P.record_large_loss hp hr he
  have hrank : 1 ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hr.rank_pos
  have hβ : 0.03 ≤ β := by linarith only [hrank, hr.cost_lower]
  exact ⟨L, u, hg, hloss _ _ _ (hg.grid.rounded_charges (P.record_bounds ℓ hp).exponent_gt_one
    hβ hb hb')⟩

theorem rounded_small {n m ℓ t : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)
    {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι} {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ}
    (hp : Parameters m B C ξ)
    (hr : ProfileRecord.Scheduled ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
      B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) t F G v E)
    (he : (finrank ℝ E : ℝ) < log m / log (log m)) (hb : 0 ≤ b)
    (hb' : b ≤ PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E) :
    let β := PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E
    let δ := RecordGrid.width (finrank ℝ E) (log (log m)) β
    let L := RecordGrid.stages δ
    let r := bits m (P.inputBits .full ℓ) C * RecordGrid.step t δ
    let φ := roundDown ∘ forward β (RecordGrid.fraction δ)
    let ψ := roundDown ∘ RecordGrid.reverseExponent δ β
    let q := roundedAlphabet L (alphabet L β b (RecordGrid.fraction δ))
    (∑ i ∈ range L, (P.largeMatrixCount r
      ((RecordGrid.precision t δ : ℝ) - RecordGrid.scale t δ (i+1)) : ℝ) * (φ (i+1) - φ i)) +
    (∑ i ∈ range L, (P.largeMatrixCount r 0 : ℝ) *
      (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤
        90000000 * (finrank ℝ E : ℝ) * m / (C * B) := by
  intro β δ L r φ ψ q
  have hq : q = fun i => if i = L then b else roundDown (alphabet L β b (RecordGrid.fraction δ) i) := by
    funext i
    unfold q roundedAlphabet
    split
    · subst i
      exact ((hr.small he).payments b hb hb').qL
    · exact rfl
  rw [hq]
  exact P.record_small_loss hp hr he hb hb' roundDown_mono (by norm_num [roundDown]) roundDown_le

end Optimlib.Examples.PowerCharges

#print axioms Optimlib.PowerGrid.gap
#print axioms Optimlib.PowerGrid.Charges.entry_le
#print axioms Optimlib.PowerGrid.Charges.total_le
#print axioms Optimlib.PowerGrid.Charges.pair_le
#print axioms Optimlib.PowerGrid.Charges.alphabet_le
#print axioms Optimlib.PowerGrid.gap_le_sub
#print axioms Optimlib.PowerGrid.gap_le_remaining
#print axioms Optimlib.PowerGrid.Charges
#print axioms Optimlib.PowerGrid.IsGrid.charges
#print axioms Optimlib.PowerGrid.IsGrid.rounded_charges
#print axioms Optimlib.PowerGrid.tail_power
#print axioms Optimlib.PowerGrid.charge_scale
#print axioms Optimlib.PairedSavings.tail_charge_le
#print axioms Optimlib.DenseSDP.coefficient_loss
#print axioms Optimlib.DenseSDP.logarithmic_loss
#print axioms Optimlib.DenseSDP.record_small_loss
#print axioms Optimlib.DenseSDP.record_large_loss
#print axioms Optimlib.PairedSavings.roundDown_mono
#print axioms Optimlib.PairedSavings.roundDown_le
#print axioms Optimlib.PairedSavings.roundDown_lower
#print axioms Optimlib.Examples.PowerCharges.floor_pair
#print axioms Optimlib.Examples.PowerCharges.zero_weight
#print axioms Optimlib.Examples.PowerCharges.rounded_record
#print axioms Optimlib.Examples.PowerCharges.rounded_small
