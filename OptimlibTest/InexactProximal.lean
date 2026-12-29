import Optimlib

set_option autoImplicit false

open Finset

namespace Optimlib.Examples.InexactProximal

theorem objective_gap_insufficient :
    let g := fun _ : ℝ => (0 : EReal)
    prox g 1 0 = 0 ∧ (1 : ℝ) ≠ 0 ∧
      proxObjective g 1 0 1 = proxObjective g 1 0 (prox g 1 0) + ↑(1 / 2 : ℝ) ∧
      ∀ ε, ¬ IsInexactProxStep g 1 0 1 ε := by
  intro g
  have hp : prox g 1 0 = 0 := prox_zero zero_lt_one _
  refine ⟨hp, one_ne_zero, ?_, fun ε h => ?_⟩
  · rw [hp]
    norm_num [proxObjective, g, halfSquaredDist]
  · have hy := h.2.2 (-ε)
    simp only [g, zero_add, EReal.coe_le_coe_iff, inv_one, one_smul, zero_sub,
      Real.inner_apply] at hy
    linarith

theorem single_step_sharp :
    let g := fun x : ℝ => (↑|x| : EReal)
    IsInexactProxStep g 1 1 2 4 ∧
      (g 2).toReal - (g 0).toReal =
        (‖(1 : ℝ) - 0‖ ^ 2 - ‖(2 : ℝ) - 0‖ ^ 2 - ‖(1 : ℝ) - 2‖ ^ 2) / (2 * 1) + 4 ∧
      ‖2 - prox g 1 1‖ ^ 2 = 1 * 4 ∧
      (g 2).toReal - (g 0).toReal ≤ ‖(1 : ℝ) - 0‖ ^ 2 / (2 * 1 * 1) + 4 / 1 := by
  intro g
  have hg : IsProperFunction g := isProperFunction_coe _
  have hc : Convex ℝ (realEpigraph g) := by
    apply convex_realEpigraph_coe_iff.mpr
    rw [← show (fun z : ℝ => ‖z‖) = abs from funext Real.norm_eq_abs]
    exact convexOn_norm convex_univ
  have hl : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous
  have hp : 0 ∈ effectiveDomain g := EReal.coe_ne_top _
  have h : IsInexactProxStep g 1 1 2 4 := by
    rw [IsInexactProxStep, mem_epsilonSubdiff_coe_iff]
    intro y
    norm_num [Real.inner_apply]
    linarith [neg_le_abs y]
  refine ⟨h, le_antisymm (h.gap_le hg zero_lt_one hp) ?_,
    le_antisymm (h.norm_sub_prox_sq_le hg hc hl zero_lt_one) ?_, ?_⟩
  · norm_num [g]
  · norm_num [g, prox_abs zero_lt_one, softThreshold]
  · let x : ℕ → ℝ := fun i => if i = 0 then 1 else 2
    have hs : ∀ i < 1, IsInexactProxStep g 1 (x i) (x (i + 1)) 4 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact h
    simpa [x, iterateAverage] using (inexactProximal_average_le hg hc zero_lt_one hp
      (N := 1) zero_lt_one (x := x) (e := fun _ => 4) hs).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {g : H → EReal} {x : ℕ → H} {p : H} {t ε : ℝ} {N : ℕ}

theorem constant_error (hg : IsProperFunction g) (hc : Convex ℝ (realEpigraph g))
    (ht : 0 < t) (hp : p ∈ effectiveDomain g) (hN : 0 < N)
    (hs : ∀ i < N, IsInexactProxStep g t (x i) (x (i + 1)) ε) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ (g z).toReal - (g p).toReal ≤ ‖x 0 - p‖ ^ 2 / (2 * t * N) + ε := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hn] using
    inexactProximal_average_le hg hc ht hp hN (x := x) (e := fun _ => ε) hs

theorem zero_error [FiniteDimensional ℝ H] (hg : IsProperFunction g)
    (hc : Convex ℝ (realEpigraph g)) (hl : LowerSemicontinuous g)
    (ht : 0 < t) (hp : p ∈ effectiveDomain g) (hN : 0 < N)
    (hs : ∀ i < N, x (i + 1) = prox g t (x i)) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ (g z).toReal - (g p).toReal ≤ ‖x 0 - p‖ ^ 2 / (2 * t * N) := by
  simpa only [add_zero] using constant_error (x := x) (ε := 0) hg hc ht hp hN
    (fun i hi => (isInexactProxStep_zero_iff hg hc hl ht).mpr (hs i hi).symm)

theorem negative_error (a b : H) (hε : ε < 0) : ¬ IsInexactProxStep g t a b ε := by
  simp [IsInexactProxStep, epsilonSubdiff_eq_empty_of_neg hε]

theorem last_iterate_fails :
    let g := fun x : ℝ => (↑|x| : EReal)
    let x : ℕ → ℝ := fun i => if i = 3 then 1 else 0
    let e : ℕ → ℝ := fun i => if i = 2 then 2 else 0
    let B := ‖x 0 - 0‖ ^ 2 / (2 * 1 * 3) + (∑ i ∈ range 3, e i) / 3
    (∀ i < 3, IsInexactProxStep g 1 (x i) (x (i + 1)) (e i)) ∧
      (g (iterateAverage (fun i => x (i + 1)) 3)).toReal - (g 0).toReal ≤ B ∧
      B < (g (x 3)).toReal - (g 0).toReal := by
  intro g x e B
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [IsInexactProxStep, mem_epsilonSubdiff_coe_iff]
    intro y
    interval_cases i <;> norm_num [x, e, Real.inner_apply]
    linarith [neg_le_abs y]
  · norm_num [B, g, iterateAverage, sum_range_succ, x, e, smul_eq_mul]
  · norm_num [B, g, sum_range_succ, x, e]

#print axioms Optimlib.IsInexactProxStep
#print axioms Optimlib.IsInexactProxStep.gap_le
#print axioms Optimlib.inexactProximal_average_le
#print axioms Optimlib.isInexactProxStep_zero_iff
#print axioms Optimlib.IsInexactProxStep.norm_sub_prox_sq_le
#print axioms objective_gap_insufficient
#print axioms single_step_sharp
#print axioms constant_error
#print axioms zero_error
#print axioms negative_error
#print axioms last_iterate_fails

end Optimlib.Examples.InexactProximal
