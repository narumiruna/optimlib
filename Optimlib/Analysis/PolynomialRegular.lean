module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset MvPolynomial

variable {σ ι : Type} [Fintype σ]

private theorem derive_eval (p : MvPolynomial σ ℝ) (D : Derivation ℚ ℝ ℝ)
    (x : σ → ℝ) (h : ∀ a, D (p.coeff a) = 0) :
    D (eval x p) = ∑ j, eval x (pderiv j p) * D (x j) := by
  classical
  induction p using MvPolynomial.induction_on'' with
  | C a =>
    simpa using h 0
  | monomial_add a b f ha _ hf hg =>
    have ha' : f.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
    have hc (m) : D ((monomial a b : MvPolynomial σ ℝ).coeff m) + D (f.coeff m) = 0 := by
      simpa only [AddMonoidAlgebra.coeff_add, add_apply, map_add] using h m
    have hf' (m) : D (f.coeff m) = 0 := by
      by_cases hm : m = a
      · rw [hm, ha', map_zero]
      · simpa only [coeff_monomial, ite_eq_right hm, map_zero, zero_add] using hc m
    simp only [map_add, add_mul, sum_add_distrib, hf hf', hg (fun m => by simpa [hf'] using hc m)]
  | mul_X p k ih =>
    have hp (m) : D (p.coeff m) = 0 := by
      rw [← coeff_mul_X m k]
      exact h _
    rw [map_mul, eval_X, Derivation.leibniz, ih hp, smul_eq_mul, smul_eq_mul, mul_sum, add_comm]
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · rw [sum_eq_single k] <;> simp
      exact fun i hi => Or.inl (.inr (by rw [Pi.single_eq_of_ne (Ne.symm hi), map_zero]))

/-- Tang and Lim, SmoothedSDP.Roots.system_surjective, Regular.lean. -/
theorem jacobian_surjective (p : ι → MvPolynomial σ ℝ) (x : σ → ℝ)
    (h : ∀ v : ι → ℝ, ∃ D : Derivation ℚ ℝ ℝ, (∀ i a, D ((p i).coeff a) = 0) ∧
      ∀ i, D (eval x (p i)) = v i) :
    Function.Surjective (fun u : σ → ℝ => fun i => ∑ j, eval x (pderiv j (p i)) * u j) := by
  intro v
  obtain ⟨D, hc, he⟩ := h v
  exact ⟨fun j => D (x j), funext fun i => (derive_eval _ D x (hc i)).symm.trans (he i)⟩

end Optimlib.PolynomialCount
