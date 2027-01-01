module

public import Optimlib.Analysis.DiagonalPolynomial
public import Optimlib.Analysis.PolynomialStationary
public import Optimlib.Analysis.SignMaxima
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

set_option autoImplicit false

open Finset MvPolynomial

namespace Optimlib.PolynomialCount

variable {ι σ J : Type*} [Fintype ι] [Fintype σ] [Fintype J]

theorem card_le_of_strict_signs (f : J → MvPolynomial σ ℝ) {D : ℕ}
    (hf : ∀ j, (f j).totalDegree ≤ D) (x : ι → σ → ℝ)
    (hne : ∀ a j, eval (x a) (f j) ≠ 0)
    (hsep : ∀ a b, (∀ j, 0 < eval (x a) (f j) * eval (x b) (f j)) → a = b) :
    Fintype.card ι ≤ (2 * (Fintype.card J * D) + 3) ^ Fintype.card σ := by
  let k := 2 * (Fintype.card J * D) + 3
  have hk : Even (k + 1) := ⟨Fintype.card J * D + 2, by unfold k; omega⟩
  obtain ⟨R, c, y, hc, hy, hmax⟩ := exists_sign_maxima hk
    (fun j z => eval z (f j)) (fun j => (f j).continuous_eval) x hne
  have hi : Function.Injective y := by
    intro a b hab
    refine hsep a b fun j => ?_
    have ha := hy a j
    have hb := hy b j
    rw [hab] at ha
    rcases mul_pos_iff.mp ha with h | h <;> rcases mul_pos_iff.mp hb with h' | h'
    · exact mul_pos h.1 h'.1
    · exact False.elim (h.2.not_ge h'.2.le)
    · exact False.elim (h'.2.not_ge h.2.le)
    · exact mul_pos_of_neg_of_neg h.1 h'.1
  let P : MvPolynomial σ ℝ := (C R - ∑ i, X i ^ 2) * (∏ j, f j) ^ 2
  have hdeg : P.totalDegree < k := by
    have hprod : (∏ j, f j).totalDegree ≤ Fintype.card J * D := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := univ) fun j _ => hf j)
    have hsum : (∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
      totalDegree_finsetSum_le fun _ _ => (totalDegree_X_pow ..).le
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add ((totalDegree_sub _ _).trans
      (max_le (by simp) hsum)) ((totalDegree_pow _ 2).trans (Nat.mul_le_mul_left _ hprod))) ?_
    unfold k
    omega
  obtain ⟨Q, hQ, hstat⟩ := exists_stationary_system P hdeg hc
  refine card_le_of_diagonal_system (show 0 < k by unfold k; omega) Q hQ y hi fun a =>
    hstat _ ?_
  simpa [P, map_prod, map_sum] using hmax a

end Optimlib.PolynomialCount
