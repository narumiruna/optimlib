module

public import Optimlib.Analysis.PolynomialChart
import Optimlib.Analysis.PolynomialEnclosure
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset MvPolynomial

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14, “A common box”. -/
theorem exists_restriction {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (S : Finset σ) {D c : ℕ} (hD : 1 ≤ D) (hc : 2 ≤ c) (p q : ι → MvPolynomial σ ℝ)
    (hp : ∀ i, weightedTotalDegree (blockWeight S D) (p i) ≤ D * c)
    (hq : ∀ i, weightedTotalDegree (blockWeight S D) (q i) ≤ D)
    {s : Set (σ → ℝ)} (hs : s.Finite) (h : ∀ x ∈ s, ∀ i, eval x (p i) ≤ 0 ∧ eval x (q i) ≠ 0) :
    ∃ (K : Set (σ → ℝ)) (a : Chart σ (Option (ι ⊕ ι)) (↥K) S D c),
      a.coord = Subtype.val ∧ s ⊆ K ∧ ∀ x ∈ K, ∀ i, eval x (p i) ≤ 0 ∧ eval x (q i) ≠ 0 := by
  obtain ⟨b, H, hH, hdeg, hb, hbound⟩ := exists_enclosure S hD hs.isCompact
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∀ i, δ ≤ eval x (q i) ^ 2 := by
    apply Filter.Eventually.exists_gt
    exact hs.eventually_all.mpr fun x hx => Filter.eventually_all.mpr fun i =>
      ge_mem_nhds (sq_pos_of_ne_zero (h x hx i).2)
  let g : Option (ι ⊕ ι) → MvPolynomial σ ℝ := fun j =>
    j.elim b (Sum.elim p fun i => C δ - q i ^ 2)
  let K := {x : σ → ℝ | ∀ j, eval x (g j) ≤ 0}
  have htest (x : σ → ℝ) (i : ι) : eval x (g (some (.inr i))) ≤ 0 ↔ δ ≤ eval x (q i) ^ 2 := by
    change eval x (C δ - q i ^ 2) ≤ 0 ↔ _
    rw [map_sub, eval_C, map_pow, sub_nonpos]
  refine ⟨K, ⟨Subtype.val, g, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · rw [Subtype.range_val]
    refine hH.of_isClosed_subset ?_ fun x hx => hbound x ((hx none).trans zero_le_one)
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_eval _) continuous_const
  · intro x
    rw [← Set.mem_range, Subtype.range_val]
    rfl
  · rintro (_ | (i | i))
    · exact hdeg.trans (Nat.mul_le_mul_left D hc)
    · exact hp i
    · have hC := isWeightedHomogeneous_zero_iff_weightedTotalDegree_eq_zero.mp
        (isWeightedHomogeneous_C (blockWeight S D) δ)
      refine le_trans ?_ (Nat.mul_le_mul_left D hc)
      change weightedTotalDegree _ (C δ - q i ^ 2) ≤ D * 2
      refine AddMonoidAlgebra.supDegree_sub_le.trans (sup_le (hC.le.trans (Nat.zero_le _)) ?_)
      rw [sq, mul_two]
      exact (wt_mul _ _ _).trans (add_le_add (hq i) (hq i))
  · intro x hx
    rintro (_ | (i | i))
    · exact hb x hx
    · exact (h x hx i).1
    · exact (htest x i).mpr (hmin x hx i)
  · intro x hx i
    exact ⟨hx (some (.inl i)), sq_pos_iff.mp (hδ.trans_le ((htest x i).mp (hx _)))⟩

end Optimlib.PolynomialCount
