import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.AcceleratedSmoothing

private noncomputable abbrev ψ := convexIndicator (Icc (0 : ℝ) 1)
private noncomputable abbrev d (a u : ℝ) := (u - a) ^ 2 / 2
private noncomputable abbrev A := ContinuousLinearMap.id ℝ ℝ

private theorem interval_data {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsSmoothingData ψ (d a) 1 (1 / 2) := by
  refine ⟨by simp [ψ], convex_realEpigraph_convexIndicator (convex_Icc _ _), ?_,
    by rw [ψ, effectiveDomain_convexIndicator]; exact isCompact_Icc,
    by unfold d; fun_prop, ?_, one_pos, ?_⟩
  · rw [ψ, lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_Icc.prod isClosed_Ici
  · rw [ψ, effectiveDomain_convexIndicator, strongConvexOn_iff_convex]
    refine (((LinearMap.mul ℝ ℝ (-a)).convexOn (convex_Icc 0 1)).add_const (a ^ 2 / 2)).congr ?_
    intro u _
    simp only [Pi.add_apply, LinearMap.mul_apply', d, Real.norm_eq_abs, sq_abs]
    ring
  · rw [ψ, effectiveDomain_convexIndicator]
    rintro u ⟨hu, hu'⟩
    have hb : |u - a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
    unfold d
    exact ⟨by positivity, by nlinarith [sq_abs (u - a), abs_nonneg (u - a)]⟩

private theorem shifted_minimizer {a τ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hτ : 0 < τ) :
    let φ := regularizedPenalty ψ (d a) τ
    (-τ * a) ∈ minimizers (conjugateObjective φ A) univ ∧
      conjugateObjective φ A (-τ * a) = -(τ * (a ^ 2 / 2)) := by
  intro φ
  have h := interval_data ha
  have hl (y : ℝ) : -(τ * (a ^ 2 / 2)) ≤ conjugateObjective φ A y := by
    have hdom : y ∈ effectiveDomain (fenchelConjugate φ) := by
      rw [h.domain_regularizedConjugate hτ]; exact mem_univ _
    have hle := inner_sub_le_fenchelConjugate φ 0 y
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    simp only [inner_zero_right, φ, regularizedPenalty, ψ, convexIndicator_of_mem hz, zero_add,
      d, zero_sub, neg_sq, EReal.coe_zero, ← EReal.coe_neg] at hle
    exact EReal.coe_le_coe_iff.mp (hle.trans (EReal.le_coe_toReal hdom))
  have hu : fenchelConjugate φ (-τ * a) ≤ ↑(-(τ * (a ^ 2 / 2)) : ℝ) := by
    refine fenchelConjugate_le_coe_iff.mpr fun u => ?_
    unfold φ regularizedPenalty ψ
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rw [Real.inner_apply, convexIndicator_of_mem hu, zero_add,
        EReal.coe_le_coe_iff, d]
      linarith [mul_nonneg hτ.le (sq_nonneg u)]
    · rw [convexIndicator_of_notMem hu, EReal.top_add_coe]
      exact le_top
  have he : conjugateObjective φ A (-τ * a) = -(τ * (a ^ 2 / 2)) := by
    exact le_antisymm (EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le
      ((h.proper_regularizedPenalty τ).fenchelConjugate_ne_bot _)).trans hu)) (hl _)
  exact ⟨⟨mem_univ _, isMinOn_univ_iff.mpr fun y => he.le.trans (hl y)⟩, he⟩

theorem original_minimizer_not_smoothed {τ : ℝ} (hτ : 0 < τ) :
    let φ := regularizedPenalty ψ (d 1) τ
    0 ∈ minimizers (conjugateObjective ψ A) univ ∧
      -τ ∈ minimizers (conjugateObjective φ A) univ ∧
      0 ∉ minimizers (conjugateObjective φ A) univ := by
  intro φ
  have ha : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨hm, hv⟩ := shifted_minimizer ha hτ
  rw [mul_one] at hm hv
  refine ⟨⟨mem_univ _, isMinOn_univ_iff.mpr fun y => ?_⟩, hm, ?_⟩
  · have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rw [conjugateObjective, conjugateObjective, ψ, fenchelConjugate_convexIndicator, map_zero,
      supportFunction_zero ⟨_, hz⟩, EReal.toReal_zero]
    exact EReal.toReal_nonneg (by simpa using inner_le_supportFunction hz (A y))
  · have hle := inner_sub_le_fenchelConjugate φ 1 0
    have hn : 0 ≤ conjugateObjective φ A 0 := by
      apply EReal.toReal_nonneg
      simpa [φ, regularizedPenalty, ψ, d, ha] using hle
    intro hzero
    have := hn.trans ((eq_of_mem_minimizers hzero hm).le.trans hv.le)
    linarith

theorem one_step_bound :
    let F := conjugateObjective (regularizedPenalty ψ (d 1) 1) A
    let x := acceleratedProximalGradient F (fun _ => 0) 1 0
    (conjugateObjective ψ A (x 1) : EReal) - optimalValue (conjugateObjective ψ A) univ ≤ 1 := by
  intro F x
  have h := interval_data (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hm := (original_minimizer_not_smoothed one_pos).2.1
  have hstep := acceleratedProximalGradient_succ_of_zero F one_pos 0
  have hL : 0 < ‖A‖ ^ 2 / (1 / (2 * (1 / 2)) * 1) := by norm_num [A]
  rw [← EReal.coe_one]
  refine h.acceleratedSmoothing_gap_le_epsilon (x := x) (p := -1) (R := 1) A
    (by norm_num) one_pos hL ?_ ?_ ?_ (by decide) ?_
  · norm_num at hm ⊢
    exact hm
  · norm_num [x]
  · simpa [A, F] using hstep
  · rw [Real.sqrt_le_iff]
    norm_num [A]

theorem uniform_radius_bound {ε : ℝ} (hε : 0 < ε) :
    let F := conjugateObjective (regularizedPenalty ψ (d 0) ε) A
    let x := acceleratedProximalGradient F (fun _ => 0) ε 1
    (conjugateObjective ψ A (x (⌈2 / ε⌉₊ + 1)) : EReal) -
      optimalValue (conjugateObjective ψ A) univ ≤ ↑ε := by
  have ha : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h := interval_data ha
  have hA : A ≠ 0 := norm_pos_iff.mp (by norm_num [A])
  have hR (τ : ℝ) (hτ : 0 < τ) : ∃ p ∈ minimizers
      (conjugateObjective (regularizedPenalty ψ (d 0) τ) A) univ, ‖(1 : ℝ) - p‖ ≤ 1 := by
    exact ⟨_, (shifted_minimizer ha hτ).1, by simp⟩
  have hs : √(8 * ‖A‖ ^ 2 * (1 / 2) * 1 ^ 2 / 1) = 2 := by
    rw [show 8 * ‖A‖ ^ 2 * (1 / 2) * 1 ^ 2 / 1 = 2 ^ 2 by norm_num [A],
      Real.sqrt_sq (by norm_num)]
  have hbound := h.acceleratedSmoothing_uniform_rate A hA (by norm_num) 1 hR hε
  simp only [hs] at hbound
  simpa [A] using hbound

theorem zero_map_no_step (x : ℝ) :
    let Z : ℝ →L[ℝ] ℝ := 0
    ¬ 0 < ‖Z‖ ^ 2 / ((1 : ℝ) * 1) ∧
      fenchelConjugate ψ (Z x) - optimalValue (conjugateObjective ψ Z) univ = 0 := by
  have h := interval_data (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  exact ⟨by simp, conjugateObjective_zero_map_gap h.proper (by rw [h.domain_conjugate]; trivial) x⟩

theorem zero_bound_no_bias :
    let g := convexIndicator {(0 : ℝ)}
    let F := conjugateObjective (regularizedPenalty g (d 0) 1) A
    let x := acceleratedProximalGradient F (fun _ => 0) 1 1
    (conjugateObjective g A (x 1) : EReal) - optimalValue (conjugateObjective g A) univ ≤
      ↑(1 / 2 : ℝ) := by
  intro g F x
  have h : IsSmoothingData g (d 0) 1 0 := by
    refine ⟨by simp [g], convex_realEpigraph_convexIndicator (convex_singleton _), ?_,
      by simp [g], by unfold d; fun_prop, ?_, one_pos, by simp [g, d]⟩
    · unfold g
      rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
      exact isClosed_singleton.prod isClosed_Ici
    · unfold g
      rw [effectiveDomain_convexIndicator, strongConvexOn_iff_convex]
      simpa [d, Real.norm_eq_abs, div_eq_inv_mul] using
        convexOn_const (0 : ℝ) (convex_singleton (𝕜 := ℝ) (0 : ℝ))
  have hz (y : ℝ) : F y = 0 := by
    obtain ⟨hl, hu⟩ := h.sandwich A one_pos y
    have he : conjugateObjective g A y = 0 := by
      simp [g, conjugateObjective, fenchelConjugate_convexIndicator, supportFunction]
    exact le_antisymm (hl.trans he.le) (by simpa [he] using hu)
  have hm : (0 : ℝ) ∈ minimizers F univ :=
    ⟨mem_univ _, isMinOn_univ_iff.mpr fun y => by rw [hz, hz]⟩
  refine h.acceleratedSmoothing_gap_le_epsilon_of_zero_bound (x := x) (R := 1)
    A one_pos (by norm_num [A]) hm (by norm_num [x]) ?_ (by decide) (by norm_num) ?_
  · simpa [A] using acceleratedProximalGradient_succ_of_zero F one_pos 1
  · rw [Real.sqrt_le_iff]
    norm_num [A]

end Optimlib.Examples.AcceleratedSmoothing

#print axioms Optimlib.conjugateObjective_zero_map_gap
#print axioms Optimlib.IsSmoothingData.acceleratedSmoothing_gap_le
#print axioms Optimlib.IsSmoothingData.acceleratedSmoothing_gap_le_epsilon
#print axioms Optimlib.IsSmoothingData.acceleratedSmoothing_gap_le_epsilon_of_zero_bound
#print axioms Optimlib.IsSmoothingData.acceleratedSmoothing_uniform_rate
#print axioms Optimlib.Examples.AcceleratedSmoothing.original_minimizer_not_smoothed
#print axioms Optimlib.Examples.AcceleratedSmoothing.one_step_bound
#print axioms Optimlib.Examples.AcceleratedSmoothing.uniform_radius_bound
#print axioms Optimlib.Examples.AcceleratedSmoothing.zero_map_no_step
#print axioms Optimlib.Examples.AcceleratedSmoothing.zero_bound_no_bias
