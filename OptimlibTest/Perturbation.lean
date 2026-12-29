import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.Perturbation

private noncomputable def exponential (x : ℝ) : EReal := ↑(Real.exp x)
private noncomputable def absolute (z : ℝ) : EReal := ↑|z|
private noncomputable abbrev V := perturbationValue exponential absolute (0 : ℝ →L[ℝ] ℝ)

private theorem hf : IsProperFunction exponential := isProperFunction_coe _
private theorem hg : IsProperFunction absolute := isProperFunction_coe _

theorem exp_abs_value (b : ℝ) : V b = ↑|b| := by
  change (⨅ x : ℝ, (Real.exp x : EReal) + ↑|0 + b|) = ↑|b|
  simp only [zero_add, ← EReal.coe_add]
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
    (le_iInf fun x => EReal.coe_le_coe (le_add_of_nonneg_left (Real.exp_pos x).le))
  refine iInf_le_of_le (Real.log (r - |b|)) ?_
  rw [Real.exp_log (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)), sub_add_cancel]

private theorem hV : IsProperFunction V := by
  rw [show V = absolute from funext exp_abs_value]
  exact hg

private theorem hcV : Convex ℝ (realEpigraph V) := by
  rw [show V = absolute from funext exp_abs_value]
  exact convex_realEpigraph_coe_iff.mpr (convexOn_norm convex_univ)

private theorem h₀ : 0 ∈ interior (effectiveDomain V) := by simp [effectiveDomain, exp_abs_value]

theorem dual_attained_without_primal :
    (∃ y, fenchelDual exponential absolute 0 y = V 0) ∧
      ¬ ∃ x, exponential x + absolute 0 = V 0 := by
  have hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain exponential),
      (0 : ℝ →L[ℝ] ℝ) a ∈ intrinsicInterior ℝ (effectiveDomain absolute) := by
    exact ⟨0, interior_subset_intrinsicInterior (by simp [effectiveDomain, exponential]),
      interior_subset_intrinsicInterior (by simp [effectiveDomain, absolute])⟩
  have he := convexSubdiff_perturbationValue_nonempty_of_ri 0 hf hg
    (convex_realEpigraph_coe_iff.mpr convexOn_exp)
    (convex_realEpigraph_coe_iff.mpr (convexOn_norm convex_univ)) hcq (hV.ne_bot 0)
  rw [convexSubdiff_perturbationValue_zero hf hg (interior_subset h₀) (hV.ne_bot 0)] at he
  refine ⟨he, ?_⟩
  simp [exponential, absolute, exp_abs_value, Real.exp_ne_zero]

theorem multiple_multipliers :
    fenchelDual exponential absolute 0 1 = V 0 ∧ fenchelDual exponential absolute 0 (-1) = V 0 ∧
      ¬ DifferentiableAt ℝ (fun b => (V b).toReal) 0 := by
  have he (y : ℝ) : fenchelDual exponential absolute 0 y = V 0 ↔ y ∈ convexSubdiff V 0 := by
    rw [convexSubdiff_perturbationValue_zero hf hg (interior_subset h₀) (hV.ne_bot 0)]
    rfl
  have h₁ : (1 : ℝ) ∈ convexSubdiff V 0 := by
    rw [show V = absolute from funext exp_abs_value]
    unfold absolute
    simp [mem_convexSubdiff_coe_iff, le_abs_self]
  have hn : (-1 : ℝ) ∈ convexSubdiff V 0 := by
    rw [show V = absolute from funext exp_abs_value]
    unfold absolute
    simp [mem_convexSubdiff_coe_iff, neg_le_abs]
  refine ⟨(he 1).mpr h₁, (he (-1)).mpr hn, fun hd => ?_⟩
  have hu := (differentiableAt_perturbationValue_zero_iff hf hg hV hcV h₀).mp hd
  have : (1 : ℝ) = -1 := hu.unique ((he 1).mpr h₁) ((he (-1)).mpr hn)
  norm_num at this

theorem directional_max : convexDirectionalDeriv V 0 (-1) = 1 := by
  rw [convexDirectionalDeriv_perturbationValue_zero hf hg hV hcV h₀]
  refine le_antisymm (iSup₂_le fun y hy => ?_)
    (le_iSup₂_of_le (-1) multiple_multipliers.2.1 (by norm_num [Real.inner_apply]))
  have hm : y ∈ convexSubdiff V 0 := by
    rw [convexSubdiff_perturbationValue_zero hf hg (interior_subset h₀) (hV.ne_bot 0)]
    exact hy
  simpa [exp_abs_value, real_inner_comm y] using hm.2.2 (-1)

private noncomputable def cost (x : ℝ) : EReal := ↑((x - 1) ^ 2 / 2 : ℝ)
private noncomputable abbrev C := ProperCone.nonneg ℝ ℝ
private noncomputable abbrev W := conicRhsValue C cost (ContinuousLinearMap.id ℝ ℝ)

theorem rhs_value {b : ℝ} (hb : b ≤ 1) : W b = ↑((b - 1) ^ 2 / 2 : ℝ) := by
  refine le_antisymm (iInf_le_of_le b (iInf_le_of_le (by simp [C]) le_rfl))
    (le_iInf₂ fun x hx => ?_)
  have hxb : x ≤ b := sub_nonneg.mp (ProperCone.mem_nonneg.mp hx)
  apply EReal.coe_le_coe
  nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hb)]

theorem rhs_multiplier {y : ℝ} (hy : 0 ≤ y) :
    y ∈ ProperCone.innerDual (C : Set ℝ) ∧
    -fenchelConjugate cost (-y) - (⟪y, 1 - y⟫ : EReal) = W (1 - y) ∧
    -y ∈ convexSubdiff W (1 - y) := by
  have hval := rhs_value (sub_le_self 1 hy)
  have ht : W (1 - y) ≠ ⊤ := hval ▸ EReal.coe_ne_top _
  have hb : W (1 - y) ≠ ⊥ := hval ▸ EReal.coe_ne_bot _
  have hdual : y ∈ ProperCone.innerDual (C : Set ℝ) := by
    refine ProperCone.mem_innerDual.mpr fun z hz => ?_
    rw [Real.inner_apply]
    exact mul_nonneg (ProperCone.mem_nonneg.mp hz) hy
  have he : fenchelConjugate cost (-y) = ↑(y ^ 2 / 2 - y : ℝ) := by
    refine le_antisymm (fenchelConjugate_le_coe_iff.mpr fun x => ?_)
      (le_trans ?_ (inner_sub_le_fenchelConjugate cost (1 - y) (-y)))
    · rw [Real.inner_apply]
      apply EReal.coe_le_coe
      nlinarith [sq_nonneg (x - (1 - y))]
    · rw [Real.inner_apply, cost, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hgap : -fenchelConjugate cost (-y) - (⟪y, 1 - y⟫ : EReal) = W (1 - y) := by
    rw [he, hval, Real.inner_apply, ← EReal.coe_neg, ← EReal.coe_sub]
    congr 1
    ring
  refine ⟨hdual, hgap, (neg_mem_convexSubdiff_conicRhsValue_iff C
    (show IsProperFunction cost from isProperFunction_coe _) ht hb).mpr ⟨hdual, ?_⟩⟩
  rw [ContinuousLinearMap.adjoint_id]
  exact hgap

theorem rhs_sign :
    (1 : ℝ) ∈ ProperCone.innerDual (C : Set ℝ) ∧
    -fenchelConjugate cost (-1) = W 0 ∧ (-1 : ℝ) ∈ convexSubdiff W 0 ∧
    (1 : ℝ) ∉ convexSubdiff W 0 ∧ HasDerivAt (fun b => (W b).toReal) (-1) 0 := by
  have h := rhs_multiplier zero_le_one
  simp only [sub_self, inner_zero_right, EReal.coe_zero, sub_zero] at h
  refine ⟨h.1, h.2.1, h.2.2, fun hpos => ?_, ?_⟩
  · have hbad := hpos.2.2 1
    rw [rhs_value zero_le_one, rhs_value le_rfl, Real.inner_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hbad
    norm_num at hbad
  · have hd : HasDerivAt (fun b : ℝ => (b - 1) ^ 2 / 2) (-1) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).sub_const 1).fun_pow 2).div_const 2 using 1
      norm_num
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with b hb
    rw [rhs_value hb.le, EReal.toReal_coe]

#print axioms Optimlib.perturbationValue
#print axioms Optimlib.perturbationValue_zero
#print axioms Optimlib.fenchelConjugate_perturbationValue
#print axioms Optimlib.mem_convexSubdiff_perturbationValue_iff
#print axioms Optimlib.convexSubdiff_perturbationValue_zero
#print axioms Optimlib.convexSubdiff_perturbationValue_nonempty_of_ri
#print axioms Optimlib.convexDirectionalDeriv_perturbationValue_zero
#print axioms Optimlib.differentiableAt_perturbationValue_zero_iff
#print axioms Optimlib.conicRhsValue
#print axioms Optimlib.conicRhsValue_eq_perturbationValue
#print axioms Optimlib.neg_mem_convexSubdiff_conicRhsValue_iff
#print axioms exp_abs_value
#print axioms dual_attained_without_primal
#print axioms multiple_multipliers
#print axioms directional_max
#print axioms rhs_value
#print axioms rhs_multiplier
#print axioms rhs_sign

end Optimlib.Examples.Perturbation
