/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples

private theorem indicator_epigraph (s : Set ℝ) :
    realEpigraph (convexIndicator s) = s ×ˢ Ici 0 := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ s <;> simp [mem_realEpigraph, hx, EReal.coe_nonneg, EReal.coe_ne_top]

private theorem closedInterval_biconjugate :
    fenchelConjugate (fenchelConjugate (convexIndicator (Icc (0 : ℝ) 1))) =
      convexIndicator (Icc 0 1) := by
  apply fenchelMoreau
  · exact isProperFunction_convexIndicator_iff.mpr (nonempty_Icc.mpr zero_le_one)
  · rw [indicator_epigraph]
    exact (convex_Icc _ _).prod (convex_Ici _)
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, indicator_epigraph]
    exact isClosed_Icc.prod isClosed_Ici

/-- A strict separator at `(2, 0)` can have zero height coefficient. The biconjugate
must still recover the infinite value outside the closed interval. -/
theorem closedInterval_vertical_separator :
    (∃ F : StrongDual ℝ (ℝ × ℝ), F (0, 1) = 0 ∧
      (∀ p ∈ realEpigraph (convexIndicator (Icc (0 : ℝ) 1)), F p < 3 / 2) ∧
      3 / 2 < F (2, 0)) ∧
    fenchelConjugate (fenchelConjugate (convexIndicator (Icc (0 : ℝ) 1))) 2 = ⊤ := by
  rw [indicator_epigraph, closedInterval_biconjugate]
  refine ⟨⟨ContinuousLinearMap.fst ℝ ℝ ℝ, rfl, fun p hp => ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt hp.1.2 (by norm_num)
  · norm_num
  · exact convexIndicator_of_notMem (by norm_num)

/-- Taking the closure does not change a support function. The biconjugate of this
open interval's indicator is therefore the indicator of the closed interval. -/
theorem openInterval_biconjugate :
    fenchelConjugate (fenchelConjugate (convexIndicator (Ioo (0 : ℝ) 1))) =
      convexIndicator (Icc 0 1) := by
  have hs : supportFunction (Ioo (0 : ℝ) 1) = supportFunction (Icc 0 1) := by
    funext u
    apply le_antisymm
    · exact iSup₂_le fun x hx => le_iSup₂ (f := fun y _ => (⟪u, y⟫ : EReal)) x
        (Ioo_subset_Icc_self hx)
    have hc : IsClosed {x | (⟪u, x⟫ : EReal) ≤ supportFunction (Ioo 0 1) u} :=
      isClosed_le (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id))
        continuous_const
    have h := closure_minimal (s := Ioo 0 1)
      (fun x hx => le_iSup₂ (f := fun y _ => (⟪u, y⟫ : EReal)) x hx) hc
    rw [closure_Ioo zero_ne_one] at h
    exact iSup₂_le fun _ hx => h hx
  rw [fenchelConjugate_convexIndicator, hs, ← fenchelConjugate_convexIndicator,
    closedInterval_biconjugate]

/-- Without lower semicontinuity the biconjugate can be strictly smaller at an endpoint. -/
theorem openInterval_biconjugate_lt_at_zero :
    let f := convexIndicator (Ioo (0 : ℝ) 1)
    IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧ ¬ LowerSemicontinuous f ∧
      fenchelConjugate (fenchelConjugate f) 0 < f 0 := by
  intro f
  have hp : IsProperFunction f :=
    isProperFunction_convexIndicator_iff.mpr (nonempty_Ioo.mpr zero_lt_one)
  have hc : Convex ℝ (realEpigraph f) := by
    unfold f
    rw [indicator_epigraph]
    exact (convex_Ioo _ _).prod (convex_Ici _)
  have h : fenchelConjugate (fenchelConjugate f) 0 < f 0 := by
    unfold f
    rw [openInterval_biconjugate, convexIndicator_of_mem (by norm_num),
      convexIndicator_of_notMem (by norm_num)]
    exact EReal.zero_lt_top
  exact ⟨hp, hc, fun hl => h.ne (congrFun (fenchelMoreau hp hc hl) 0), h⟩

end Optimlib.Examples

#print axioms Optimlib.lowerSemicontinuous_iff_isClosed_realEpigraph
#print axioms Optimlib.fenchelConjugate_fenchelConjugate_le
#print axioms Optimlib.exists_affine_minorant_of_lt
#print axioms Optimlib.fenchelMoreau
#print axioms Optimlib.Examples.closedInterval_vertical_separator
#print axioms Optimlib.Examples.openInterval_biconjugate
#print axioms Optimlib.Examples.openInterval_biconjugate_lt_at_zero
