module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LagrangeMultipliers

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PolynomialCount

open Finset Filter
open MvPolynomial (eval pderiv)

variable {σ : Type} [Fintype σ]

private noncomputable def linearForm (u : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  ∑ j, u j • (ContinuousLinearMap.proj j : (σ → ℝ) →L[ℝ] ℝ)

private theorem linearForm_apply (u v : σ → ℝ) :
    linearForm u v = ∑ j, u j * v j := by
  simp [linearForm]

open MvPolynomial in
private theorem hasStrictFDerivAt_eval (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasStrictFDerivAt (fun y => eval y P) (linearForm fun j => eval x (pderiv j P)) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [linearForm, pderiv_C] using hasStrictFDerivAt_const (𝕜 := ℝ) a x
  | add P Q hP hQ =>
    simp only [map_add]
    refine (hP.fun_add hQ).congr_fderiv ?_
    ext v
    simp [linearForm_apply, add_mul, sum_add_distrib]
  | mul_X P j hP =>
    simp only [map_mul, eval_X]
    refine (hP.fun_mul (hasStrictFDerivAt_apply j x)).congr_fderiv ?_
    ext v
    simp [linearForm_apply, Pi.single_apply, apply_ite, mul_add, sum_add_distrib,
      mul_sum, add_comm, mul_comm, mul_left_comm]

/-- Tang and Lim, arXiv:2612.27844, Appendix D, Lemma 14, (122). -/
theorem polynomial_multipliers {σ ι : Type} [Fintype σ] [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) (c : ι → ℝ) (u x : σ → ℝ) (s : Finset ι)
    (hx : ∀ i, eval x (g i) ≤ c i) (hs : ∀ i, i ∈ s ↔ eval x (g i) = c i)
    (hm : ∀ y : σ → ℝ, (∀ i, eval y (g i) ≤ c i) → (∑ j, u j * x j) ≤ ∑ j, u j * y j)
    (hr : Function.Surjective (fun v : σ → ℝ => fun i : ↥s =>
      ∑ j, eval x (pderiv j (g i.val)) * v j)) :
    ∃ z : ↥s → ℝ, ∀ j, (∑ i : ↥s, z i * eval x (pderiv j (g i.val))) = u j := by
  classical
  let f := fun (i : ↥s) (y : σ → ℝ) => eval y (g i.val)
  let S := {y | ∀ i, f i y = f i x}
  have hfeas : ∀ᶠ y in nhdsWithin x S, ∀ i, eval y (g i) ≤ c i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hy ⟨i, hi⟩).trans_le (hx i)
    · have hlt := lt_of_le_of_ne (hx i) (mt (hs i).mpr hi)
      exact ((hasStrictFDerivAt_eval (g i) x).continuousAt.continuousWithinAt.tendsto.eventually
        (gt_mem_nhds hlt)).mono fun _ h => h.le
  have hmin : IsLocalExtrOn (linearForm u) S x := by
    left
    filter_upwards [hfeas] with y hy
    simpa only [linearForm_apply] using hm y hy
  obtain ⟨w, a, hne, he⟩ := hmin.exists_multipliers_of_hasStrictFDerivAt
    (f := f) (fun i => hasStrictFDerivAt_eval (g i.val) x) (linearForm u).hasStrictFDerivAt
  have heq (v : σ → ℝ) :
      (∑ i : ↥s, w i * (∑ j, eval x (pderiv j (g i.val)) * v j)) +
        a * (∑ j, u j * v j) = 0 := by
    simpa [linearForm_apply] using DFunLike.congr_fun he v
  have ha : a ≠ 0 := by
    intro ha
    apply hne
    refine Prod.mk_eq_zero.mpr ⟨funext fun i => ?_, ha⟩
    obtain ⟨v, hv⟩ := hr (Pi.single i 1)
    simpa [ha, congrFun hv, Pi.single_apply, mul_ite] using heq v
  refine ⟨fun i => -a⁻¹ * w i, fun j => ?_⟩
  have hj := heq (Pi.single j 1)
  simp [Pi.single_apply, mul_ite, mul_assoc, ← mul_sum] at hj ⊢
  simp [eq_neg_of_add_eq_zero_left hj, ha]

end Optimlib.PolynomialCount
