module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

set_option autoImplicit false

open MvPolynomial

namespace Optimlib.PolynomialCount

variable {σ τ ι : Type}

theorem wt_mul (w : σ → ℕ) (a b : MvPolynomial σ ℝ) :
    weightedTotalDegree w (a * b) ≤ weightedTotalDegree w a + weightedTotalDegree w b :=
  AddMonoidAlgebra.supDegree_mul_le (map_add _)

theorem wt_pderiv (w : σ → ℕ) (a : MvPolynomial σ ℝ) (i : σ) :
    weightedTotalDegree w (pderiv i a) ≤ weightedTotalDegree w a := by
  refine Finset.sup_le fun d hd => ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have h := le_weightedTotalDegree w (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  rw [map_add] at h
  exact (Nat.le_add_right _ _).trans h

theorem wt_rename (w : τ → ℕ) (f : σ → τ) (hf : Function.Injective f) (a : MvPolynomial σ ℝ) :
    weightedTotalDegree w (rename f a) ≤ weightedTotalDegree (w ∘ f) a := by
  classical
  refine Finset.sup_le fun d hd => ?_
  rw [support_rename_of_injective hf] at hd
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
  exact (Finsupp.linearCombination_mapDomain ℕ f m).le.trans
    (le_weightedTotalDegree (w ∘ f) hm)

theorem wt_sum (w : σ → ℕ) (s : Finset ι) (p : ι → MvPolynomial σ ℝ) {D : ℕ}
    (h : ∀ i ∈ s, weightedTotalDegree w (p i) ≤ D) :
    weightedTotalDegree w (∑ i ∈ s, p i) ≤ D := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact (le_weightedTotalDegree w hdi).trans (h i hi)

theorem wt_X (w : σ → ℕ) (i : σ) :
    weightedTotalDegree w (X i : MvPolynomial σ ℝ) ≤ w i := by
  simp [weightedTotalDegree, support_X, Finsupp.weight_single]

theorem wt_det [Fintype ι] [DecidableEq ι] (w : σ → ℕ) (A : Matrix ι ι (MvPolynomial σ ℝ))
    {D : ℕ} (h : ∀ i j, weightedTotalDegree w (A i j) ≤ D) :
    weightedTotalDegree w A.det ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  refine wt_sum w _ _ fun e _ => ?_
  rw [Units.smul_def]
  refine le_trans (Finset.sup_mono support_smul) ?_
  refine (AddMonoidAlgebra.supDegree_prod_le (map_zero _) (map_add _)).trans ?_
  exact Finset.sum_le_card_nsmul Finset.univ _ D (fun i _ => h (e i) i)

end Optimlib.PolynomialCount
