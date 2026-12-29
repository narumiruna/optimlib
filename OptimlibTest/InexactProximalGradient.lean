import Optimlib

set_option autoImplicit false

open Finset
open scoped NNReal

namespace Optimlib.Examples.InexactProximalGradient

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {g : H → EReal} {L : ℝ≥0} {t ε m μ r : ℝ}
  {x : ℕ → H} {N : ℕ} {p : H}
  (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
  (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hd hlip hg hgc hgl ht hLt

theorem exact_average (hc : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
    (hs : ∀ i < N, x (i + 1) = proximalGradientStep f g t (x i)) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ compositeValue f g z - compositeValue f g p ≤
      Metric.infDist (x 0) (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 / (2 * t * N) := by
  simpa only [sum_const_zero, add_zero, div_div] using
    inexactProximalGradient_average_le_infDist (x := x) (e := fun _ => 0) hc hd hlip hg hgc hgl
      ht hLt hp hN (fun i hi => (isInexactProxStep_zero_iff hg hgc hgl ht).mpr (hs i hi).symm)

theorem constant_error_average (hc : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
    (hs : ∀ i < N, IsInexactProxStep g t (x i - t • gradient f (x i)) (x (i + 1)) ε) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ compositeValue f g z - compositeValue f g p ≤
      Metric.infDist (x 0) (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 / (2 * t * N) + ε := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simpa only [sum_const, card_range, nsmul_eq_mul, add_div, div_div, mul_div_cancel_left₀ _ hn] using
    inexactProximalGradient_average_le_infDist (x := x) (e := fun _ => ε) hc hd hlip hg hgc hgl
      ht hLt hp hN hs

theorem geometric_errors (hpl : HasProximalPLOn f g t m μ Set.univ) (hμ : t * μ ≤ 1)
    (hx : x 0 ∈ effectiveDomain g)
    (hs : ∀ i < N, IsInexactProxStep g t (x i - t • gradient f (x i)) (x (i + 1)) (ε * r ^ i)) :
    let q := 1 - t * μ
    compositeValue f g (x N) - m ≤ q ^ N * (compositeValue f g (x 0) - m) +
      ε * (if r = q then N * q ^ (N - 1) else (r ^ N - q ^ N) / (r - q)) := by
  intro q
  apply (hpl.inexact_gap_le (e := fun i => ε * r ^ i) hd hlip hg hgc hgl ht hLt hμ hx
    (fun _ _ => Set.mem_univ _) hs).trans
  simp only [mul_assoc, ← mul_sum]
  change _ + ε * (∑ i ∈ range N, r ^ i * q ^ (N - 1 - i)) ≤ _
  split
  next he => rw [he, geom_sum₂_self]
  next he => rw [(Commute.all r q).geom_sum₂ he]

theorem error_floor (hpl : HasProximalPLOn f g t m μ Set.univ) (hμ : t * μ ≤ 1)
    (hpos : 0 < μ) (hx : x 0 ∈ effectiveDomain g)
    (hs : ∀ i < N, IsInexactProxStep g t (x i - t • gradient f (x i)) (x (i + 1)) ε) :
    let q := 1 - t * μ
    compositeValue f g (x N) - m ≤ q ^ N * (compositeValue f g (x 0) - m) +
      ε * ((1 - q ^ N) / (t * μ)) := by
  have hne : (1 : ℝ) ≠ 1 - t * μ := (sub_lt_self 1 (mul_pos ht hpos)).ne'
  simpa only [ite_eq_right hne, one_pow, sub_sub_cancel] using
    geometric_errors hd hlip hg hgc hgl ht hLt (r := 1) (ε := ε) (N := N) hpl hμ hx
      (fun i hi => by simpa only [one_pow, mul_one] using hs i hi)

theorem exact_last (hpl : HasProximalPLOn f g t m μ Set.univ) (hμ : t * μ ≤ 1)
    (hx : x 0 ∈ effectiveDomain g)
    (hs : ∀ i < N, x (i + 1) = proximalGradientStep f g t (x i)) :
    compositeValue f g (x N) - m ≤ (1 - t * μ) ^ N * (compositeValue f g (x 0) - m) := by
  simpa using hpl.inexact_gap_le (e := fun _ => 0) (N := N) hd hlip hg hgc hgl ht hLt hμ hx
    (fun _ _ => Set.mem_univ _) (fun i hi => (isInexactProxStep_zero_iff hg hgc hgl ht).mpr
      (hs i hi).symm)

end

theorem sharp_single_step :
    let f := halfSquaredDist (0 : ℝ)
    let g := fun z : ℝ => (↑|z| : EReal)
    IsInexactProxStep g 1 (0 - (1 : ℝ) • gradient f 0) 1 2 ∧
      compositeValue f g 1 - compositeValue f g 0 =
        (‖(0 : ℝ) - 0‖ ^ 2 - ‖(1 : ℝ) - 0‖ ^ 2) / (2 * 1) + 2 := by
  intro f g
  constructor
  · rw [show gradient f 0 = (0 : ℝ) by simpa using (hasGradientAt_halfSquaredDist (0 : ℝ) 0).gradient,
      IsInexactProxStep, mem_epsilonSubdiff_coe_iff]
    intro y
    norm_num [Real.inner_apply]
    linarith [neg_le_abs y]
  · norm_num [compositeValue, halfSquaredDist, f, g]

theorem small_model_error_insufficient :
    let f := halfSquaredDist (0 : ℝ)
    let g := fun _ : ℝ => (0 : EReal)
    proximalModel f g 1 2 1 - proximalModel f g 1 2 (proximalGradientStep f g 1 2) = 1 / 2 ∧
    ∀ ε, ¬ IsInexactProxStep g 1 (2 - (1 : ℝ) • gradient f 2) 1 ε := by
  intro f g
  have he : gradient f 2 = (2 : ℝ) := by
    simpa using (hasGradientAt_halfSquaredDist (0 : ℝ) 2).gradient
  constructor
  · norm_num [proximalModel, proximalGradientStep, he, g, prox_zero zero_lt_one, Real.inner_apply]
    ring
  · intro ε h
    have hs := h.2.2 (-ε)
    simp only [g, he, one_smul, sub_self, zero_sub, zero_add, EReal.coe_le_coe_iff,
      Real.inner_apply, inv_one] at hs
    linarith

#print axioms Optimlib.IsInexactProxStep.model_le
#print axioms Optimlib.IsInexactProxStep.proximalGradient_le
#print axioms Optimlib.inexactProximalGradient_average_le
#print axioms Optimlib.inexactProximalGradient_average_le_infDist
#print axioms Optimlib.HasProximalPLOn.inexact_step_le
#print axioms Optimlib.HasProximalPLOn.inexact_gap_le
#print axioms exact_average
#print axioms constant_error_average
#print axioms geometric_errors
#print axioms error_floor
#print axioms exact_last
#print axioms sharp_single_step
#print axioms small_model_error_insufficient

end Optimlib.Examples.InexactProximalGradient
