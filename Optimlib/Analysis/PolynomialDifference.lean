module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

set_option autoImplicit false

open MvPolynomial

namespace Optimlib.PolynomialCount

variable {σ : Type} [Fintype σ]

private theorem exists_secant_monomial (w : σ → ℕ) (d : σ →₀ ℕ) (a : ℝ) (x : σ → ℝ) :
    ∃ q : σ → MvPolynomial σ ℝ,
      (∀ i, ∀ e ∈ (q i).support, Finsupp.weight w e ≤ Finsupp.weight w d) ∧
      (∀ i, eval x (q i) = eval x (pderiv i (monomial d a))) ∧
      ∀ y : σ → ℝ, eval y (monomial d a) - eval x (monomial d a) =
        ∑ i, eval y (q i) * (y i - x i) := by
  classical
  induction d using Finsupp.induction₂ with
  | zero => exact ⟨fun _ => 0, by simp [← C_apply]⟩
  | add_single j n d _ hn hd =>
    clear hn
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      rw [Finsupp.single_add, ← add_assoc, monomial_add_single, pow_one]
      obtain ⟨q, hq, heval, hdiff⟩ := ih
      let p := monomial (d + Finsupp.single j n) a
      refine ⟨fun i => q i * X j + C (if j = i then eval x p else 0), ?_, ?_, ?_⟩
      · intro i m hm
        rcases Finset.mem_union.mp (support_add hm) with hm | hm
        · rw [support_mul_X] at hm
          obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hm
          rw [addRightEmbedding_apply, map_add, map_add]
          exact Nat.add_le_add_right (hq i e he) _
        · rw [C_apply] at hm
          rw [Finset.mem_singleton.mp (support_monomial_subset hm), map_zero]
          exact Nat.zero_le _
      · intro i
        rw [pderiv_mul]
        by_cases h : j = i <;> simp [h, p, heval]
      · intro y
        simp only [map_mul, eval_X, map_add, eval_C, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp_rw [mul_right_comm (eval y (q _)) (y j), ← Finset.sum_mul, ← hdiff]
        rw [sub_mul, mul_sub, sub_add_sub_cancel]

/-- Brazelton, McKean and Pauli, Bézoutians and the A¹-degree, Proposition 3.3. -/
theorem exists_secant (w : σ → ℕ) (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    ∃ q : σ → MvPolynomial σ ℝ,
      (∀ i, weightedTotalDegree w (q i) ≤ weightedTotalDegree w p) ∧
      (∀ i, eval x (q i) = eval x (pderiv i p)) ∧
      ∀ y : σ → ℝ, eval y p - eval x p = ∑ i, eval y (q i) * (y i - x i) := by
  classical
  choose q hq heval hdiff using fun d => exists_secant_monomial w d (p.coeff d) x
  refine ⟨fun i => ∑ d ∈ p.support, q d i, ?_, ?_, ?_⟩
  · intro i
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨d, hd, hdm⟩ := Finset.mem_biUnion.mp (support_sum hm)
    exact (hq d i m hdm).trans (le_weightedTotalDegree w hd)
  · intro i
    conv_rhs => rw [p.as_sum, map_sum]
    simp only [map_sum, heval]
  · intro y
    conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    simp_rw [hdiff, map_sum, Finset.sum_mul]
    exact Finset.sum_comm

end Optimlib.PolynomialCount
