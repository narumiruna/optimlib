module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open MvPolynomial

namespace Optimlib.PolynomialCount

variable {σ : Type*}

private theorem totalDegree_pderiv_le (P : MvPolynomial σ ℝ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans (le_trans ?_ (le_totalDegree hm))
  exact Finsupp.degree_mono (show m - Finsupp.single i 1 ≤ m from tsub_le_self)

private theorem hasDerivAt_eval_update [DecidableEq σ] (P : MvPolynomial σ ℝ) (x : σ → ℝ)
    (i : σ) : HasDerivAt (fun t => eval (Function.update x i t) P) (eval x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (x i) a
  | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
  | mul_X P j hP =>
    have hX : HasDerivAt (fun t => Function.update x i t j) (eval x (pderiv i (X j))) (x i) := by
      by_cases h : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simpa [Function.update_of_ne h, h] using hasDerivAt_const (x i) (x j)
    simpa only [map_mul, pderiv_mul, map_add, eval_X, Function.update_eq_self] using hP.fun_mul hX

theorem exists_stationary_system [Fintype σ] {k : ℕ} (P : MvPolynomial σ ℝ)
    (hdeg : P.totalDegree < k) {c : ℝ} (hc : 0 < c) :
    ∃ Q : σ → MvPolynomial σ ℝ, (∀ i, (Q i).totalDegree < k) ∧
      ∀ x : σ → ℝ, IsLocalMax (fun y : σ → ℝ => eval y P - c * ∑ j, (y j) ^ (k + 1)) x →
      ∀ i, x i ^ k = eval x (Q i) := by
  classical
  refine ⟨fun i => C ((c * (k + 1 : ℝ))⁻¹) * pderiv i P, ?_, ?_⟩
  · intro i
    apply lt_of_le_of_lt (totalDegree_mul ..)
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pderiv_le P i).trans_lt hdeg
  intro x hx i
  have hmax : IsLocalMax ((fun y : σ → ℝ => eval y P - c * ∑ j, y j ^ (k + 1)) ∘
      Function.update x i) (x i) := by
    apply IsLocalMax.comp_continuous
    · rwa [Function.update_eq_self]
    · exact (continuous_const.update i continuous_id).continuousAt
  have hstat : eval x (pderiv i P) - c * ((k + 1 : ℝ) * x i ^ k) = 0 := by
    apply hmax.hasDerivAt_eq_zero
    have hd := hasDerivAt_eval_update (P - C c * ∑ j, X j ^ (k + 1)) x i
    simpa [Function.comp_def, pderiv_C_mul, pderiv_pow, Pi.single_apply, mul_ite] using hd
  rw [map_mul, eval_C, sub_eq_zero.mp hstat, ← mul_assoc c,
    inv_mul_cancel_left₀ (by positivity)]

end Optimlib.PolynomialCount
