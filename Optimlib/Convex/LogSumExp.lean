/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Entropy
public import Optimlib.Convex.PointwiseSup

/-!
# Log-sum-exp and softmax

Relative entropy gives the exact gap in the affine supremum formula. The reverse
conjugate is finite on the whole simplex, but has an optimizer only at positive weights.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

open Real

variable {ι : Type*} [Fintype ι]

/-- Logarithm of the sum of coordinate exponentials. -/
noncomputable def logSumExp (x : EuclideanSpace ℝ ι) : ℝ := log (∑ i, exp (x i))

/-- Normalized coordinate exponentials. -/
noncomputable def softmax (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => exp (x i) / ∑ j, exp (x j)

variable [Nonempty ι] (x : EuclideanSpace ℝ ι) {p : EuclideanSpace ℝ ι}

theorem sum_exp_pos : 0 < ∑ i, exp (x i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem softmax_pos (i : ι) : 0 < softmax x i := div_pos (exp_pos _) (sum_exp_pos x)

theorem sum_softmax : ∑ i, softmax x i = 1 := by
  simp only [softmax, WithLp.ofLp_toLp, ← Finset.sum_div]
  exact div_self (sum_exp_pos x).ne'

theorem softmax_mem_probabilitySimplex : softmax x ∈ probabilitySimplex ι :=
  ⟨fun i => (softmax_pos x i).le, sum_softmax x⟩

theorem logSumExp_add_const (c : ℝ) :
    logSumExp (x + c • WithLp.toLp 2 (fun _ => (1 : ℝ))) = logSumExp x + c := by
  simp only [logSumExp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mul_one, exp_add, ← Finset.sum_mul, log_mul (sum_exp_pos x).ne' (exp_ne_zero c), log_exp]

theorem log_softmax (i : ι) : log (softmax x i) = x i - logSumExp x := by
  simp only [softmax, WithLp.ofLp_toLp, log_div (exp_ne_zero _) (sum_exp_pos x).ne', log_exp,
    logSumExp]

/-- The affine lower bound has a relative entropy gap, also for zero weights. -/
theorem relativeEntropy_softmax (hp : p ∈ probabilitySimplex ι) :
    relativeEntropy p (softmax x) = logSumExp x - (⟪x, p⟫ - negEntropy p) := by
  calc
    relativeEntropy p (softmax x) =
        ∑ i, (p i * logSumExp x - (x i * p i - p i * log (p i))) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i = 0
      · simp [hi]
      · rw [log_div hi (softmax_pos x i).ne', log_softmax]
        ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, PiLp.inner_apply,
        Real.inner_apply, negEntropy]

theorem inner_sub_negEntropy_le_logSumExp (hp : p ∈ probabilitySimplex ι) :
    ⟪x, p⟫ - negEntropy p ≤ logSumExp x := by
  rw [← sub_nonneg, ← relativeEntropy_softmax x hp]
  exact relativeEntropy_nonneg hp (softmax_mem_probabilitySimplex x) (softmax_pos x)

theorem inner_sub_negEntropy_eq_logSumExp_iff (hp : p ∈ probabilitySimplex ι) :
    ⟪x, p⟫ - negEntropy p = logSumExp x ↔ p = softmax x := by
  rw [eq_comm, ← sub_eq_zero, ← relativeEntropy_softmax x hp]
  exact relativeEntropy_eq_zero_iff hp (softmax_mem_probabilitySimplex x) (softmax_pos x)

/-- The conjugate of the extended negative entropy is log-sum-exp. -/
theorem fenchelConjugate_simplexNegEntropy :
    fenchelConjugate (simplexNegEntropy (ι := ι)) = fun y => (logSumExp y : EReal) := by
  funext y
  apply le_antisymm
  · refine iSup_le fun p => ?_
    by_cases hp : p ∈ probabilitySimplex ι
    · rw [simplexNegEntropy_of_mem hp, ← EReal.coe_sub]
      exact EReal.coe_le_coe (inner_sub_negEntropy_le_logSumExp y hp)
    · simp [simplexNegEntropy_of_notMem hp]
  · have hp := softmax_mem_probabilitySimplex y
    have h := inner_sub_le_fenchelConjugate simplexNegEntropy (softmax y) y
    rw [simplexNegEntropy_of_mem hp, ← EReal.coe_sub,
      (inner_sub_negEntropy_eq_logSumExp_iff y hp).mpr rfl] at h
    exact h

/-- Log-sum-exp is a supremum of affine functions indexed by the simplex. -/
theorem convexOn_logSumExp : ConvexOn ℝ Set.univ (logSumExp (ι := ι)) := by
  refine convexOn_of_iSup_eq_coe
    (f := fun (p : probabilitySimplex ι) y => ⟪y, p.val⟫ - negEntropy p.val)
    convex_univ (fun p => ⟨convex_univ, ?_⟩) ?_
  · intro y _ z _ a b _ _ hab
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    linarith [congrArg (fun t : ℝ => t * negEntropy p.val) hab]
  · intro y _
    refine le_antisymm (iSup_le fun p =>
      EReal.coe_le_coe (inner_sub_negEntropy_le_logSumExp y p.property)) ?_
    have hp := softmax_mem_probabilitySimplex y
    exact le_iSup_of_le ⟨softmax y, hp⟩
      (EReal.coe_le_coe ((inner_sub_negEntropy_eq_logSumExp_iff y hp).mpr rfl).ge)

/-- Fenchel–Moreau recovers the extended objective, including the boundary. -/
theorem fenchelConjugate_logSumExp :
    fenchelConjugate (fun y : EuclideanSpace ℝ ι => (logSumExp y : EReal)) = simplexNegEntropy := by
  rw [← fenchelConjugate_simplexNegEntropy]
  exact fenchelMoreau isProperFunction_simplexNegEntropy convex_realEpigraph_simplexNegEntropy
    lowerSemicontinuous_simplexNegEntropy

theorem fenchelConjugate_logSumExp_of_notMem (hp : p ∉ probabilitySimplex ι) :
    fenchelConjugate (fun y => (logSumExp y : EReal)) p = ⊤ := by
  rw [fenchelConjugate_logSumExp, simplexNegEntropy_of_notMem hp]

/-- Finite logits attain the reverse supremum exactly for strictly positive weights. -/
theorem fenchelConjugate_logSumExp_attained_iff (hp : p ∈ probabilitySimplex ι) :
    (∃ y, (⟪p, y⟫ : EReal) - (logSumExp y : EReal) =
      fenchelConjugate (fun z => (logSumExp z : EReal)) p) ↔ ∀ i, 0 < p i := by
  rw [fenchelConjugate_logSumExp, simplexNegEntropy_of_mem hp]
  have he (y : EuclideanSpace ℝ ι) :
      (⟪p, y⟫ : EReal) - (logSumExp y : EReal) = negEntropy p ↔ p = softmax y := by
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff, real_inner_comm,
      ← inner_sub_negEntropy_eq_logSumExp_iff y hp]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨y, hy⟩
    rw [(he y).mp hy]
    exact softmax_pos y
  · intro hpos
    refine ⟨WithLp.toLp 2 (fun i => log (p i)), (he _).mpr ?_⟩
    ext i
    simp only [softmax, WithLp.ofLp_toLp, exp_log (hpos _), hp.2, div_one]

end Optimlib
