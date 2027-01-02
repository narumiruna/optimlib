module

public import Optimlib.Analysis.PolynomialWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryRows

open Finset MvPolynomial
open scoped RealInnerProductSpace

theorem exists_numerator {σ κ : Type} [Fintype κ] {w : σ → ℕ} {B : ℕ} {U : Finset σ}
    (p : κ → MvPolynomial σ ℝ) (hp : ∀ k, weightedTotalDegree w (p k) ≤ B)
    (hu : ∀ k, (p k).vars ⊆ U) (z : EuclideanSpace ℝ κ) :
    ∃ r : MvPolynomial σ ℝ, weightedTotalDegree w r ≤ B ∧ r.vars ⊆ U ∧
      ∀ (x : σ → ℝ) (d : ℝ),
        ⟪(WithLp.toLp 2 (fun k => eval x (p k) / d) : EuclideanSpace ℝ κ), z⟫ =
          eval x r / d := by
  classical
  refine ⟨∑ k, p k * C (z k), ?_, ?_, ?_⟩
  · refine PolynomialCount.wt_sum w _ _ fun k _ => ?_
    rw [mul_comm, C_mul']
    exact (Finset.sup_mono support_smul).trans (hp k)
  · refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun k _ => ?_)
    exact (vars_mul _ _).trans (union_subset (hu k) (by simp))
  · intro x d
    simp only [PiLp.inner_apply, Real.inner_apply, map_sum, map_mul, eval_C, Finset.sum_div,
      div_mul_eq_mul_div]

end Optimlib.AuxiliaryRows
