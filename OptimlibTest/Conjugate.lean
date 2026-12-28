/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An empty effective domain gives no finite base point, even at a global minimum. -/
theorem emptyIndicator_no_subgradient (x : H) :
    effectiveDomain (convexIndicator (∅ : Set H)) = ∅ ∧
    ¬ IsProperFunction (convexIndicator (∅ : Set H)) ∧
    IsMinOn (convexIndicator ∅) Set.univ x ∧ convexSubdiff (convexIndicator ∅) x = ∅ := by
  simp [isMinOn_univ_iff, Set.eq_empty_iff_forall_notMem, mem_convexSubdiff]

/-- Without properness, `⊤ + ⊥` does not even give the Fenchel–Young inequality. -/
theorem emptyIndicator_fenchelYoung_fails (x u : H) :
    fenchelConjugate (convexIndicator ∅) u = ⊥ ∧
    ¬ (⟪u, x⟫ : EReal) ≤ convexIndicator ∅ x + fenchelConjugate (convexIndicator ∅) u := by
  simp [fenchelConjugate_convexIndicator, supportFunction]

/-- Excluding only `⊤` would admit an invalid base at `⊥`. -/
theorem bot_no_subgradient (x : H) : convexSubdiff (fun _ => ⊥) x = ∅ := by
  ext
  simp [mem_convexSubdiff]

theorem singletonIndicator_zero_subgrad_iff (x y : H) :
    0 ∈ convexSubdiff (convexIndicator {x}) y ↔ y = x := by
  have hp : IsProperFunction (convexIndicator {x}) := by simp
  rw [zero_mem_convexSubdiff_iff hp, isMinOn_univ_iff]
  constructor
  · intro h
    by_contra hy
    simpa [hy] using h x
  · rintro rfl z
    by_cases hz : z = y <;> simp [hz]

theorem singletonIndicator_conjugate (x u : H) :
    fenchelConjugate (convexIndicator {x}) u = (⟪u, x⟫ : EReal) := by
  simp [fenchelConjugate_convexIndicator, supportFunction]

theorem singletonIndicator_subdiff (x : H) : convexSubdiff (convexIndicator {x}) x = Set.univ := by
  have hp : IsProperFunction (convexIndicator {x}) := by simp
  ext u
  simp [← fenchelYoung_eq_iff hp, singletonIndicator_conjugate]

/-- The conjugate of zero is infinite in every nonzero direction. -/
theorem zeroFunction_conjugate :
    fenchelConjugate (fun _ : H => 0) = convexIndicator {0} := by
  funext u
  by_cases hu : u = 0
  · simp [hu, fenchelConjugate]
  rw [convexIndicator_of_notMem (show u ∉ ({0} : Set H) from hu)]
  by_contra h
  obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  have hle := inner_sub_le_fenchelConjugate (fun _ => 0) ((r / ‖u‖ ^ 2) • u) u
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), sub_zero] at hle
  exact hr.not_ge hle

theorem zeroFunction_subdiff (x : H) : convexSubdiff (fun _ => 0) x = {0} := by
  have hp : IsProperFunction (fun _ : H => 0) :=
    ⟨fun _ => EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  ext u
  rw [← fenchelYoung_eq_iff hp, zeroFunction_conjugate]
  by_cases hu : u = 0 <;> simp [hu]

theorem abs_subdiff_zero :
    convexSubdiff (fun x : ℝ => ↑|x|) 0 = Set.Icc (-1) 1 := by
  ext u
  simp only [mem_convexSubdiff, abs_zero, EReal.coe_zero, and_iff_right EReal.zero_ne_top,
    and_iff_right EReal.zero_ne_bot, sub_zero, Real.inner_apply, zero_add, EReal.coe_le_coe_iff,
    Set.mem_Icc]
  constructor
  · intro h
    exact ⟨by simpa [neg_le] using h (-1), by simpa using h 1⟩
  · intro hu y
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)

/-- The square norm has no factor `1/2`, so its conjugate has factor `1/4`. -/
theorem normSq_conjugate (u : H) :
    fenchelConjugate (fun x => ↑(‖x‖ ^ 2 : ℝ)) u = ↑(‖u‖ ^ 2 / 4 : ℝ) := by
  apply le_antisymm
  · refine fenchelConjugate_le_coe_iff.mpr fun y => EReal.coe_le_coe ?_
    have h := sq_nonneg ‖u - (2 : ℝ) • y‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    linarith
  · refine le_trans ?_ (inner_sub_le_fenchelConjugate _ ((1 / 2 : ℝ) • u) u)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)

end Optimlib.Examples

#print axioms Optimlib.effectiveDomain
#print axioms Optimlib.mem_effectiveDomain
#print axioms Optimlib.IsProperFunction
#print axioms Optimlib.IsProperFunction.coe_toReal
#print axioms Optimlib.realEpigraph
#print axioms Optimlib.mem_realEpigraph
#print axioms Optimlib.mem_effectiveDomain_iff_exists_mem_realEpigraph
#print axioms Optimlib.convexIndicator
#print axioms Optimlib.convexIndicator_of_mem
#print axioms Optimlib.convexIndicator_of_notMem
#print axioms Optimlib.effectiveDomain_convexIndicator
#print axioms Optimlib.isProperFunction_convexIndicator_iff
#print axioms Optimlib.supportFunction
#print axioms Optimlib.convexSubdiff
#print axioms Optimlib.mem_convexSubdiff
#print axioms Optimlib.zero_mem_convexSubdiff_iff
#print axioms Optimlib.fenchelConjugate
#print axioms Optimlib.inner_sub_le_fenchelConjugate
#print axioms Optimlib.fenchelConjugate_le_coe_iff
#print axioms Optimlib.fenchelConjugate_convexIndicator
#print axioms Optimlib.IsProperFunction.fenchelConjugate_ne_bot
#print axioms Optimlib.fenchelYoung
#print axioms Optimlib.fenchelYoung_eq_iff
#print axioms Optimlib.Examples.emptyIndicator_no_subgradient
#print axioms Optimlib.Examples.emptyIndicator_fenchelYoung_fails
#print axioms Optimlib.Examples.bot_no_subgradient
#print axioms Optimlib.Examples.singletonIndicator_zero_subgrad_iff
#print axioms Optimlib.Examples.singletonIndicator_conjugate
#print axioms Optimlib.Examples.singletonIndicator_subdiff
#print axioms Optimlib.Examples.zeroFunction_conjugate
#print axioms Optimlib.Examples.zeroFunction_subdiff
#print axioms Optimlib.Examples.abs_subdiff_zero
#print axioms Optimlib.Examples.normSq_conjugate
