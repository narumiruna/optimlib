module

public import Optimlib.Analysis.PolynomialWeight
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

set_option autoImplicit false

open MvPolynomial

namespace Optimlib.PolynomialCount

variable {σ : Type}

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14, tests between (121) and (122). -/
noncomputable def test (p q : MvPolynomial σ ℝ) (r : ℝ) (upper : Bool) : MvPolynomial σ ℝ :=
  if upper then p ^ 2 - C (r ^ 2) * q ^ 2 else C (r ^ 2) * q ^ 2 - p ^ 2

theorem test_weight {w : σ → ℕ} {B : ℕ} {p q : MvPolynomial σ ℝ}
    (hp : weightedTotalDegree w p ≤ B) (hq : weightedTotalDegree w q ≤ B) (r : ℝ) (upper : Bool) :
    weightedTotalDegree w (test p q r upper) ≤ 2 * B := by
  have hp' : weightedTotalDegree w (p ^ 2) ≤ 2 * B := by
    rw [sq, two_mul]
    exact (wt_mul w p p).trans (add_le_add hp hp)
  have hq' : weightedTotalDegree w (C (r ^ 2) * q ^ 2) ≤ 2 * B := by
    rw [C_mul', sq q, two_mul]
    exact (Finset.sup_mono support_smul).trans ((wt_mul w q q).trans (add_le_add hq hq))
  unfold test
  split
  · exact AddMonoidAlgebra.supDegree_sub_le.trans (sup_le hp' hq')
  · exact AddMonoidAlgebra.supDegree_sub_le.trans (sup_le hq' hp')

theorem test_vars {V : Finset σ} {p q : MvPolynomial σ ℝ} (hp : p.vars ⊆ V) (hq : q.vars ⊆ V)
    (r : ℝ) (upper : Bool) : (test p q r upper).vars ⊆ V := by
  classical
  have hp' := (vars_pow p 2).trans hp
  have hq' : (C (r ^ 2) * q ^ 2).vars ⊆ V :=
    (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _)
      ((vars_pow q 2).trans hq))
  unfold test
  split
  · exact (vars_sub_subset _).trans (Finset.union_subset hp' hq')
  · exact (vars_sub_subset _).trans (Finset.union_subset hq' hp')

theorem test_iff {x : σ → ℝ} {p q : MvPolynomial σ ℝ} {r : ℝ}
    (hq : eval x q ≠ 0) (hr : 0 ≤ r) (upper : Bool) :
    eval x (test p q r upper) ≤ 0 ↔ if upper then |eval x p / eval x q| ≤ r
      else r ≤ |eval x p / eval x q| := by
  unfold test
  split <;> rw [map_sub, map_mul, eval_C, map_pow, map_pow, sub_nonpos]
  · rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs, div_pow, div_le_iff₀ (sq_pos_of_ne_zero hq)]
  · rw [← sq_le_sq₀ hr (abs_nonneg _), sq_abs, div_pow, le_div_iff₀ (sq_pos_of_ne_zero hq)]

theorem test_eq {x : σ → ℝ} {p q : MvPolynomial σ ℝ} {r : ℝ}
    (hq : eval x q ≠ 0) (hr : 0 ≤ r) {upper : Bool} (h : eval x (test p q r upper) = 0) :
    |eval x p / eval x q| = r := by
  rw [← sq_eq_sq₀ (abs_nonneg _) hr, sq_abs, div_pow, div_eq_iff (pow_ne_zero _ hq)]
  unfold test at h
  split at h <;> rw [map_sub, map_mul, eval_C, map_pow, map_pow, sub_eq_zero] at h
  · exact h
  · exact h.symm

end Optimlib.PolynomialCount
