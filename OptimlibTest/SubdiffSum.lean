/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace
open Set

namespace Optimlib.Examples

private theorem indicator_epi_convex {s : Set ℝ} (hs : Convex ℝ s) :
    Convex ℝ (realEpigraph (convexIndicator s)) := by
  have he : realEpigraph (convexIndicator s) = s ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    by_cases hx : x ∈ s <;> simp [mem_realEpigraph, hx]
  rw [he]
  exact hs.prod (convex_Ici _)

-- Both indicators are discontinuous at 0, but 1 supplies the qualification.
theorem sum_rule_indicator_boundary :
    convexSubdiff (convexIndicator (Ici (0 : ℝ)) + convexIndicator (Icc 0 2)) 0 =
      convexSubdiff (convexIndicator (Ici (0 : ℝ))) 0 +
        convexSubdiff (convexIndicator (Icc 0 2)) 0 := by
  refine convexSubdiff_add (isProperFunction_convexIndicator_iff.mpr ⟨0, by simp⟩)
    (isProperFunction_convexIndicator_iff.mpr ⟨0, by simp⟩)
    (indicator_epi_convex (convex_Ici _)) (indicator_epi_convex (convex_Icc _ _))
    (by simp) (by simp) ⟨1, by simp, by simp, ?_⟩
  apply (continuousAt_const (y := (0 : EReal))).congr
  filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
    with x hx using (convexIndicator_of_mem hx).symm

private noncomputable def negRoot (x : ℝ) : EReal :=
  if 0 ≤ x then ↑(-Real.sqrt x) else ⊤

private theorem negRoot_epi_convex : Convex ℝ (realEpigraph negRoot) := by
  have he (x t : ℝ) : (x, t) ∈ realEpigraph negRoot ↔ 0 ≤ x ∧ -Real.sqrt x ≤ t := by
    by_cases hx : 0 ≤ x <;> simp [mem_realEpigraph, negRoot, hx, -EReal.coe_neg]
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
  obtain ⟨hx, hr⟩ := (he x r).mp hx
  obtain ⟨hy, hs⟩ := (he y s).mp hy
  change (a * x + b * y, a * r + b * s) ∈ realEpigraph negRoot
  refine (he _ _).mpr ⟨by positivity, ?_⟩
  have h : a * √x + b * √y ≤ √(a * x + b * y) := by
    apply Real.le_sqrt_of_sq_le
    have hsq := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√x - √y))
    linear_combination hsq + (a * x + b * y) * hab +
      (a * (a + b)) * (Real.sq_sqrt hx) + (b * (a + b)) * (Real.sq_sqrt hy)
  linarith [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_left hs hb]

-- At the only common finite point, neither function is continuous. The sum is minimized
-- there, but -√x has no finite supporting slope there.
theorem sum_rule_failure_without_continuity :
    IsProperFunction negRoot ∧ IsProperFunction (convexIndicator {(0 : ℝ)}) ∧
    Convex ℝ (realEpigraph negRoot) ∧ Convex ℝ (realEpigraph (convexIndicator {(0 : ℝ)})) ∧
    0 ∈ convexSubdiff (negRoot + convexIndicator {0}) 0 ∧
    0 ∉ convexSubdiff negRoot 0 + convexSubdiff (convexIndicator {0}) 0 := by
  refine ⟨⟨fun x => ?_, ⟨0, by simp [mem_effectiveDomain, negRoot]⟩⟩,
    isProperFunction_convexIndicator_iff.mpr (singleton_nonempty _),
    negRoot_epi_convex, indicator_epi_convex (convex_singleton _), ?_, ?_⟩
  · unfold negRoot
    split <;> simp
  · simp only [mem_convexSubdiff, Pi.add_apply, inner_zero_left, EReal.coe_zero, add_zero]
    refine ⟨by simp [negRoot], by simp [negRoot], fun y => ?_⟩
    by_cases hy : y = 0
    · exact hy.symm ▸ le_rfl
    · by_cases hy' : 0 ≤ y <;> simp [hy, negRoot, hy', -EReal.coe_neg]
  · rintro ⟨u, hu, -, -, -⟩
    let t := (|u| + 1)⁻¹
    have ht : 0 < t := by unfold t; positivity
    have h := hu.2.2 (t ^ 2)
    rw [show negRoot 0 = 0 by simp [negRoot], zero_add, sub_zero, Real.inner_apply,
      negRoot, ite_eq_left (sq_nonneg _), Real.sqrt_sq ht.le, EReal.coe_le_coe_iff] at h
    have hlt : -1 < u * t := by
      unfold t
      rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
      linarith [neg_abs_le u]
    nlinarith [mul_lt_mul_of_pos_right hlt ht]

end Optimlib.Examples

#print axioms Optimlib.add_convexSubdiff_subset
#print axioms Optimlib.convexSubdiff_add
#print axioms Optimlib.Examples.sum_rule_indicator_boundary
#print axioms Optimlib.Examples.sum_rule_failure_without_continuity
