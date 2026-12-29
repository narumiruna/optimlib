module

public import Optimlib.Convex.NesterovSmoothing

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Set

namespace Optimlib

variable {τ : ℝ}

noncomputable def huber (τ x : ℝ) : ℝ :=
  if |x| ≤ τ then x ^ 2 / (2 * τ) else |x| - τ / 2

theorem isSmoothingData_huber :
    IsSmoothingData (convexIndicator (Icc (-1 : ℝ) 1)) (fun u => u ^ 2 / 2) 1 (1 / 2) := by
  refine ⟨isProperFunction_convexIndicator_iff.mpr ⟨0, by norm_num⟩,
    convex_realEpigraph_convexIndicator (convex_Icc _ _), ?_, ?_, by fun_prop, ?_, one_pos, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_Icc.prod isClosed_Ici
  · rw [effectiveDomain_convexIndicator]
    exact isCompact_Icc
  · rw [effectiveDomain_convexIndicator, strongConvexOn_iff_convex]
    refine (convexOn_const (0 : ℝ) (convex_Icc _ _)).congr ?_
    intro u _
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  · rw [effectiveDomain_convexIndicator]
    intro u hu
    exact ⟨by positivity, div_le_div_of_nonneg_right (by nlinarith [hu.1, hu.2]) (by norm_num)⟩

private theorem huber_max (hτ : 0 < τ) (x : ℝ) :
    let v := if x < -τ then -1 else if τ < x then 1 else x / τ
    v ∈ Icc (-1 : ℝ) 1 ∧ huber τ x = x * v - τ * (v ^ 2 / 2) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, x * u - τ * (u ^ 2 / 2) ≤ huber τ x := by
  unfold huber
  by_cases hx : |x| ≤ τ
  · obtain ⟨hl, hr⟩ := abs_le.mp hx
    rw [ite_eq_left hx, ite_eq_right (not_lt.mpr hl), ite_eq_right (not_lt.mpr hr)]
    refine ⟨⟨(le_div_iff₀ hτ).mpr (by linarith), (div_le_iff₀ hτ).mpr (by linarith)⟩,
      by field_simp; ring, fun u _ => ?_⟩
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - τ * u)]
  rw [ite_eq_right hx]
  rcases lt_abs.mp (lt_of_not_ge hx) with hr | hl
  · rw [ite_eq_right (by linarith : ¬ x < -τ), ite_eq_left hr, abs_of_pos (hτ.trans hr)]
    refine ⟨by norm_num, by ring, fun u hu => ?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hu.2),
      mul_nonneg hτ.le (sq_nonneg (1 - u))]
  · rw [ite_eq_left (by linarith : x < -τ), abs_of_neg (by linarith : x < 0)]
    refine ⟨by norm_num, by ring, fun u hu => ?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu.1),
      mul_nonneg hτ.le (sq_nonneg (u + 1))]

theorem fenchelConjugate_regularized_interval (hτ : 0 < τ) (x : ℝ) :
    fenchelConjugate (regularizedPenalty (convexIndicator (Icc (-1 : ℝ) 1))
      (fun u => u ^ 2 / 2) τ) x = (huber τ x : EReal) := by
  obtain ⟨hv, he, hu⟩ := huber_max hτ x
  apply le_antisymm
  · refine iSup_le fun u => ?_
    by_cases h : u ∈ Icc (-1 : ℝ) 1
    · rw [regularizedPenalty, convexIndicator_of_mem h, zero_add, ← EReal.coe_sub,
        Real.inner_apply]
      exact EReal.coe_le_coe (hu u h)
    · simp only [regularizedPenalty, convexIndicator_of_notMem h, EReal.top_add_coe,
        EReal.sub_top, bot_le]
  · refine le_iSup_of_le (if x < -τ then -1 else if τ < x then 1 else x / τ) ?_
    rw [regularizedPenalty, convexIndicator_of_mem hv, zero_add, ← EReal.coe_sub,
      Real.inner_apply, he]

theorem hasGradientAt_huber (hτ : 0 < τ) (x : ℝ) :
    HasGradientAt (huber τ) (if x < -τ then -1 else if τ < x then 1 else x / τ) x := by
  obtain ⟨hv, he, _⟩ := huber_max hτ x
  have h := isSmoothingData_huber.hasGradientAt_of_eq hτ (x := x)
    (u := if x < -τ then -1 else if τ < x then 1 else x / τ) (by
      rw [fenchelConjugate_regularized_interval hτ, regularizedPenalty,
        convexIndicator_of_mem hv, zero_add, ← EReal.coe_sub, Real.inner_apply, he])
  simpa only [fenchelConjugate_regularized_interval hτ, EReal.toReal_coe] using h

theorem huber_bounds (hτ : 0 < τ) (x : ℝ) :
    huber τ x ≤ |x| ∧ |x| ≤ huber τ x + τ / 2 := by
  unfold huber
  split_ifs with hx
  · rw [div_le_iff₀ (by positivity), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg x), sq_abs x]
    · nlinarith [sq_nonneg (τ - |x|), sq_abs x]
  · constructor <;> linarith

end Optimlib
