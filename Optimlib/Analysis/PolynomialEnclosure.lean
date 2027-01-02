module

public import Optimlib.Analysis.PolynomialCritical
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open MvPolynomial

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14, ball enclosure before (122). -/
theorem exists_enclosure {σ : Type} [Fintype σ] [DecidableEq σ] (S : Finset σ)
    {D : ℕ} (hD : 1 ≤ D) {K : Set (σ → ℝ)} (hK : IsCompact K) :
    ∃ (p : MvPolynomial σ ℝ) (H : Set (σ → ℝ)), IsCompact H ∧
      weightedTotalDegree (blockWeight S D) p ≤ D * 2 ∧
      (∀ x ∈ K, eval x p ≤ 0) ∧ (∀ x : σ → ℝ, eval x p ≤ 1 → x ∈ H) := by
  let q : MvPolynomial σ ℝ := ∑ i : σ, X i ^ 2
  obtain ⟨B, hB⟩ := hK.bddAbove_image q.continuous_eval.continuousOn
  let R := Real.sqrt (1 + B)
  refine ⟨q - C B, Set.Icc (fun _ => -R) (fun _ => R), isCompact_Icc, ?_, ?_, ?_⟩
  · have hC := isWeightedHomogeneous_zero_iff_weightedTotalDegree_eq_zero.mp
      (isWeightedHomogeneous_C (blockWeight S D) B)
    refine AddMonoidAlgebra.supDegree_sub_le.trans (sup_le ?_ (hC.le.trans (Nat.zero_le _)))
    refine wt_sum _ _ _ fun i _ => ?_
    have hi : blockWeight S D i ≤ D := by unfold blockWeight; split <;> simp [hD]
    have hx := (wt_X _ _).trans hi
    rw [sq, mul_two]
    exact (wt_mul _ _ _).trans (add_le_add hx hx)
  · intro x hx
    rw [map_sub, eval_C, sub_nonpos]
    exact hB (Set.mem_image_of_mem _ hx)
  · intro x hx
    simp only [q, map_sub, eval_C, map_sum, map_pow, eval_X, sub_le_iff_le_add] at hx
    have h (i : σ) : x i ^ 2 ≤ 1 + B :=
      (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans hx
    exact ⟨fun i => Real.neg_sqrt_le_of_sq_le (h i), fun i => Real.le_sqrt_of_sq_le (h i)⟩

end Optimlib.PolynomialCount
