module

public import Optimlib.Analysis.PolynomialWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows

open Finset MvPolynomial PolynomialCount

theorem wt_denominator {σ : Type} {L D : ℕ} {w : σ → ℕ} (q : ℕ → MvPolynomial σ ℝ)
    (hdq : ∀ i ∈ Icc 1 L, weightedTotalDegree w (q i) ≤ D) :
    weightedTotalDegree w (∏ i ∈ Icc 1 L, q i) ≤ L * D := by
  refine (AddMonoidAlgebra.supDegree_prod_le (map_zero _) (map_add _)).trans ?_
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using! sum_le_card_nsmul _ _ _ hdq

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14, (113) and (122). -/
theorem exists_cleared_domain {σ κ : Type} [Fintype κ] {L D B c : ℕ} {w : σ → ℕ}
    (hp : L * D ≤ B) (p : ℕ → κ → MvPolynomial σ ℝ) (q : ℕ → MvPolynomial σ ℝ)
    (hdp : ∀ i ∈ Icc 1 L, ∀ k, weightedTotalDegree w (p i k) ≤ B * c)
    (hdq : ∀ i ∈ Icc 1 L, weightedTotalDegree w (q i) ≤ D)
    (ρ : ℕ → ℝ) (R : ℝ) :
    ∃ g : MvPolynomial σ ℝ, weightedTotalDegree w g ≤ B * (2 * (c + 1)) ∧
      ∀ x : σ → ℝ, eval x (∏ i ∈ Icc 1 L, q i) ≠ 0 →
        let a (i : ℕ) : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun k => eval x (p i k) / eval x (q i))
        (eval x g ≤ 0 ↔ (∑ i ∈ Icc 1 (L - 1), ‖a (i + 1) - a i‖ ^ 2 / ρ i ^ 2) ≤ (R ^ 12)⁻¹) := by
  let P := ∏ i ∈ Icc 1 L, q i
  let n (i : ℕ) (k : κ) := p i k * ∏ j ∈ (Icc 1 L).erase i, q j
  have step (i : ℕ) (hi : i ∈ Icc 1 (L - 1)) : i ∈ Icc 1 L ∧ i + 1 ∈ Icc 1 L := by
    simp only [mem_Icc] at hi ⊢
    omega
  refine ⟨(∑ i ∈ Icc 1 (L - 1), ∑ k, C ((ρ i ^ 2)⁻¹) * (n (i + 1) k - n i k) ^ 2) -
    C ((R ^ 12)⁻¹) * P ^ 2, ?_, ?_⟩
  · have hn (i : ℕ) (hi : i ∈ Icc 1 L) (k : κ) : weightedTotalDegree w (n i k) ≤ B * (c + 1) := by
      rw [Nat.mul_succ]
      refine (wt_mul w _ _).trans (add_le_add (hdp i hi k) (le_trans ?_ hp))
      refine (AddMonoidAlgebra.supDegree_prod_le (map_zero _) (map_add _)).trans
        ((sum_le_sum_of_subset (erase_subset i _)).trans ?_)
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using! sum_le_card_nsmul _ _ _ hdq
    have hs (r : ℝ) (f : MvPolynomial σ ℝ) (hf : weightedTotalDegree w f ≤ B * (c + 1)) :
        weightedTotalDegree w (C r * f ^ 2) ≤ B * (2 * (c + 1)) := by
      rw [C_mul', sq, two_mul, mul_add]
      exact (sup_mono support_smul).trans ((wt_mul w f f).trans (add_le_add hf hf))
    refine AddMonoidAlgebra.supDegree_sub_le.trans (sup_le ?_ ?_)
    · refine wt_sum w _ _ fun i hi => wt_sum w _ _ fun k _ => hs _ _ ?_
      obtain ⟨hi, hi'⟩ := step i hi
      exact AddMonoidAlgebra.supDegree_sub_le.trans (sup_le (hn _ hi' k) (hn _ hi k))
    · refine hs _ _ ((wt_denominator q hdq).trans (hp.trans ?_))
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · intro x hP a
    change eval x P ≠ 0 at hP
    have hn (i : ℕ) (hi : i ∈ Icc 1 L) (k : κ) : eval x (n i k) = a i k * eval x P := by
      have he : eval x P = eval x (q i) * eval x (∏ j ∈ (Icc 1 L).erase i, q j) := by
        rw [← map_mul, mul_prod_erase _ _ hi]
      rw [he] at hP ⊢
      change eval x (p i k * _) = eval x (p i k) / eval x (q i) * _
      rw [map_mul, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul hP)]
    rw [map_sub, map_mul, eval_C, map_pow, sub_nonpos]
    refine Iff.trans ?_ (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hP))
    apply iff_of_eq
    congr 1
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hi'⟩ := step i hi
    rw [map_sum, EuclideanSpace.real_norm_sq_eq, sum_div, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, eval_C, map_pow, map_sub, hn _ hi' k, hn _ hi k, ← sub_mul, mul_pow,
      ← mul_assoc, inv_mul_eq_div, PiLp.sub_apply]

end Optimlib.AuxiliaryRows
