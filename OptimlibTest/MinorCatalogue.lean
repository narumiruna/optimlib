import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.MinorCatalogue

open RationalSubspace Module RecordPrecision Real ProfileRecord Finset

theorem empty_index (L : Submodule ℤ (Fin 0 → ℤ)) :
    ∃ b : Basis (Fin 0) ℤ L, ∀ i j, |(b i).val j| ≤ 1 := by
  have hl : latticeIndex L = 1 := Nat.card_unique
  simpa only [hl, Nat.cast_one] using exists_index_basis L (by rw [hl]; decide)

theorem singular_projection {ι : Type*} {E : Submodule ℝ (ι → ℝ)}
    (b : Basis (Fin 2) ℤ (integerLattice E)) (i : ι) :
    latticeIndex (labelProjection E (fun _ : Fin 2 => i)).range = 0 := by
  rw [labelProjection_index b, Matrix.det_fin_two]
  simp

theorem scalar_alphabet (q : Fin 1 → ℤ) :
    q ∈ minorLabels 1 ↔ |q 0| ≤ 1 := by
  constructor
  · rintro ⟨t, ht, he⟩
    have h : (q 0 : ℝ) = t 0 := by simpa using he 0
    exact_mod_cast (show |(q 0 : ℝ)| ≤ 1 by rw [h]; exact ht 0)
  · intro h
    refine ⟨integerPoint q, ?_, ?_⟩
    · intro i
      rw [Subsingleton.elim i 0]
      change |(q 0 : ℝ)| ≤ 1
      exact_mod_cast h
    intro i
    rw [Subsingleton.elim i 0]
    simp [integerPoint]

variable {n m ℓ A e : ℕ} {B C ξ : ℝ} {F G : ℕ → ℝ} (P : DenseSDP n m)
local notation "W" => (2 : ℝ) ^ ℓ
local notation "R" => (2 : ℝ) ^ bits m (P.inputBits GridNoise.full ℓ) C

theorem record_table [NeZero m] (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ W) (hp : Parameters m B C ξ) (he : e ∈ Ico 1 m)
    {ι : Type} [Fintype ι] {E : Submodule ℝ (ι → ℝ)} {v : EuclideanSpace ℝ ι}
    (hr : finrank ℝ E = e)
    (hs : Scheduled W R B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hf : ∀ t, F t ≤ ApproximationProfile.F W R v t) :
    ∃ (M : Matrix (Fin e) (Fin e) ℤ) (b : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι)
      (θ : Fin e → ℝ), LabelMinor E M b p ∧
      (∀ q ∈ minorLabels M, ‖WithLp.toLp 2 (integerPoint q)‖ ≤ R / 2) ∧
      (∀ i, (fun j => (b j).val i) ∈ minorLabels M) ∧
      logb W (minorLabels M).ncard ≤ PenalizedMinimizer.cost W E - 0.029 * e ∧
      LabelSchedule W R B (log (log m)) (exponent m) A F b θ := by
  obtain ⟨_, _, hc⟩ := DenseSDP.exists_record_minor_cover
  obtain ⟨S, _, hS⟩ := hc P hn hd hw hp he
  obtain ⟨M, hm, b, p, h, hb⟩ := hS.covers hs.choice.1.1 hr hs.cost_upper
  obtain ⟨θ, ht⟩ := hs.exists_coordinates b
  exact ⟨M, b, p, θ, h, hS.bound M hm, (h.alphabet (mem_Ico.mp he).1).2.2.2, hb,
    P.record_labelSchedule hn hd hw hp hs hf b θ ht⟩

end Optimlib.Examples.MinorCatalogue

#print axioms Optimlib.RationalSubspace.exists_index_basis
#print axioms Optimlib.RationalSubspace.exists_index_catalogue
#print axioms Optimlib.RationalSubspace.labels_of_basis_change
#print axioms Optimlib.RationalSubspace.eq_of_label_table
#print axioms Optimlib.RationalSubspace.labelProjection
#print axioms Optimlib.RationalSubspace.labelProjection_injective
#print axioms Optimlib.RationalSubspace.labelProjection_index
#print axioms Optimlib.RationalSubspace.minorLabels
#print axioms Optimlib.RationalSubspace.LabelMinor
#print axioms Optimlib.RationalSubspace.LabelMinor.mem
#print axioms Optimlib.RationalSubspace.minorLabels_bound
#print axioms Optimlib.RationalSubspace.minorLabels_norm
#print axioms Optimlib.RationalSubspace.LabelMinor.alphabet
#print axioms Optimlib.RationalSubspace.exists_minor_catalogue
#print axioms Optimlib.RationalSubspace.MinorCover
#print axioms Optimlib.RationalSubspace.exists_minor_cover
#print axioms Optimlib.DenseSDP.exists_record_minor_cover
#print axioms Optimlib.DenseSDP.record_labelSchedule
#print axioms Optimlib.RationalSubspace.logb_labels_le
#print axioms Optimlib.RationalSubspace.exists_index_split
#print axioms Optimlib.Examples.MinorCatalogue.empty_index
#print axioms Optimlib.Examples.MinorCatalogue.singular_projection
#print axioms Optimlib.Examples.MinorCatalogue.scalar_alphabet
#print axioms Optimlib.Examples.MinorCatalogue.record_table
