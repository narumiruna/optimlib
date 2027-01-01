import Optimlib

set_option autoImplicit false

open Finset Module
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace Optimlib.Examples.AdaptiveSubspace

open RationalSubspace SymmetricGrid

theorem half_budget {ι : Type*} [Fintype ι] (m W : ℕ) (τ : ℝ) (v : EuclideanSpace ℝ ι) :
    LowHeightEvent m W (1 / 2) (fun E (_ : Unit) => PenalizedMinimizer.distance v E ≤ τ) () ↔
      HeightRange.HasLowHeight W τ m v := by
  rw [LowHeightEvent, HeightRange.HasLowHeight,
    show (1 - 1 / 2) * (m : ℝ) = m / 2 by ring]
  apply exists_congr
  intro E
  rw [HeightRange.approximates_iff_distance_le]
  tauto

theorem select_after_draw {n m W s k : ℕ} {D : ℝ} {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {event : Submodule ℝ (ι → ℝ) → Ω → Prop} (h : HasHeightBound n m W k event)
    (hs : 1 ≤ s) (hsm : s < m) (hD : 1 ≤ D)
    (select : Ω → Submodule ℝ (ι → ℝ)) (hsel : ∀ u, select u ∈ bounded ι s D) :
    (𝔼 u, if event (select u) u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (k * m) * D ^ Fintype.card ι / (W : ℝ) ^ (m - s) := by
  refine (expect_le_expect fun u _ => ?_).trans (h s hs hsm D hD)
  split
  · rename_i hu
    exact le_of_eq (ite_eq_left ⟨select u, hsel u, hu⟩).symm
  · split <;> simp

theorem all_four_counts :
    ∃ k : ℕ, ∀ {n m W s : ℕ} [NeZero n] [NeZero W] {B D : ℝ}
      (base : Fin m → SymmetricMatrix (Fin n)),
      2 ≤ n → 1 ≤ s → s < m → m < n * (n + 1) / 2 → 1 ≤ D →
      16 ≤ B → (2 : ℝ) ^ n ≤ B → (m : ℝ) ≤ B →
      (∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B) →
      (∀ b : EuclideanSpace ℝ (Fin m), B⁻¹ ≤ ‖b.ofLp‖ → ‖b.ofLp‖ ≤ B →
        (𝔼 u : SymmetricGrid n m W, if ∃ F ∈ bounded (Fin m) s D,
            PrimalVectorEvent base b B F u then (1 : ℝ) else 0) ≤
          (n : ℝ) ^ (k * m) * D ^ m / (W : ℝ) ^ (m - s) ∧
        (𝔼 u : SymmetricGrid n m W, if ∃ F ∈ bounded (Sym2 (Fin n)) s D,
            PrimalMatrixEvent base b B F u then (1 : ℝ) else 0) ≤
          (n : ℝ) ^ (k * m) * D ^ (n * (n + 1) / 2) / (W : ℝ) ^ (m - s)) ∧
      (∀ c : SymmetricMatrix (Fin n), c.minEigenvalue ≤ -B⁻¹ →
        (𝔼 u : SymmetricGrid n m W, if ∃ F ∈ bounded (Fin m) s D,
            DualVectorEvent base c B F u then (1 : ℝ) else 0) ≤
          (n : ℝ) ^ (k * m) * D ^ m / (W : ℝ) ^ (m - s) ∧
        (𝔼 u : SymmetricGrid n m W, if ∃ F ∈ bounded (Sym2 (Fin n)) s D,
            DualMatrixEvent base c B F u then (1 : ℝ) else 0) ≤
          (n : ℝ) ^ (k * m) * D ^ (n * (n + 1) / 2) / (W : ℝ) ^ (m - s)) := by
  obtain ⟨k, h⟩ := exists_adaptive_height_bounds
  refine ⟨k, ?_⟩
  intro n m W s _ _ B D base hn hs hsm hmn hD hB hnB hmB ha
  have hd : Fintype.card (Sym2 (Fin n)) = n * (n + 1) / 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1)]
  obtain ⟨hp, hd'⟩ := h base hn hmn hB hnB hmB ha
  constructor
  · intro b hb hb'
    obtain ⟨hx, hy⟩ := hp b hb hb'
    simpa only [Fintype.card_fin, hd] using And.intro (hx s hs hsm D hD) (hy s hs hsm D hD)
  · intro c hc
    obtain ⟨hx, hy⟩ := hd' c hc
    simpa only [Fintype.card_fin, hd] using And.intro (hx s hs hsm D hD) (hy s hs hsm D hD)

end Optimlib.Examples.AdaptiveSubspace

#print axioms Optimlib.RationalSubspace.HasHeightBound
#print axioms Optimlib.RationalSubspace.LowHeightEvent
#print axioms Optimlib.RationalSubspace.exists_height_overhead
#print axioms Optimlib.RationalSubspace.HasHeightBound.expect_low_le
#print axioms Optimlib.RationalSubspace.HasHeightBound.expect_either_le
#print axioms Optimlib.RationalSubspace.HasHeightBound.expect_either_le_of_width
#print axioms Optimlib.SymmetricGrid.PrimalVectorEvent
#print axioms Optimlib.SymmetricGrid.DualVectorEvent
#print axioms Optimlib.SymmetricGrid.primal_vector_event_le
#print axioms Optimlib.SymmetricGrid.dual_vector_event_le
#print axioms Optimlib.SymmetricGrid.exists_adaptive_height_bounds
#print axioms Optimlib.Examples.AdaptiveSubspace.half_budget
#print axioms Optimlib.Examples.AdaptiveSubspace.select_after_draw
#print axioms Optimlib.Examples.AdaptiveSubspace.all_four_counts
