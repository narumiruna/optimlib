module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Optimlib.Convex.Conjugate

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

open Real

variable {y : ℝ}

theorem fenchelConjugate_exp_of_pos (hy : 0 < y) :
    fenchelConjugate (fun x : ℝ => (exp x : EReal)) y = ↑(y * log y - y) := by
  apply le_antisymm
  · refine fenchelConjugate_le_coe_iff.mpr fun x => EReal.coe_le_coe ?_
    have h := add_one_le_exp (x - log y)
    rw [exp_sub, exp_log hy, le_div_iff₀ hy] at h
    rw [Real.inner_apply]
    linarith
  · refine le_trans ?_ (inner_sub_le_fenchelConjugate _ (log y) y)
    rw [Real.inner_apply, exp_log hy, EReal.coe_sub]

theorem fenchelConjugate_exp_zero :
    fenchelConjugate (fun x : ℝ => (exp x : EReal)) 0 = 0 := by
  apply le_antisymm
  · refine iSup_le fun x => EReal.sub_nonpos.mpr ?_
    rw [inner_zero_left, EReal.coe_le_coe_iff]
    exact (exp_pos x).le
  · apply EReal.ge_of_forall_gt_iff_ge.mp
    intro r hr
    refine le_trans ?_ (inner_sub_le_fenchelConjugate _ (log (-r)) 0)
    rw [inner_zero_left, exp_log (neg_pos.mpr (EReal.coe_neg'.mp hr)), ← EReal.coe_sub,
      zero_sub, neg_neg]

theorem fenchelConjugate_exp_zero_not_attained :
    ¬ ∃ x : ℝ, (⟪(0 : ℝ), x⟫ : EReal) - (exp x : EReal) =
      fenchelConjugate (fun z : ℝ => (exp z : EReal)) 0 := by
  rintro ⟨x, hx⟩
  rw [fenchelConjugate_exp_zero, inner_zero_left, ← EReal.coe_sub, zero_sub,
    EReal.coe_eq_zero, neg_eq_zero] at hx
  exact exp_ne_zero x hx

theorem fenchelConjugate_exp_of_neg (hy : y < 0) :
    fenchelConjugate (fun x : ℝ => (exp x : EReal)) y = ⊤ := by
  apply top_unique
  apply EReal.ge_of_forall_gt_iff_ge.mp
  intro r _
  let x := min 0 ((r + 1) / y)
  have h : r + 1 ≤ y * x := by
    rw [mul_comm, ← le_div_iff_of_neg hy]
    exact min_le_right _ _
  refine le_trans ?_ (inner_sub_le_fenchelConjugate _ x y)
  rw [Real.inner_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith [exp_le_one_iff.mpr (show x ≤ 0 from min_le_left _ _)]

noncomputable def negLog (x : ℝ) : EReal := if 0 < x then ↑(-log x) else ⊤

@[simp] theorem effectiveDomain_negLog : effectiveDomain negLog = Set.Ioi 0 := by
  ext x
  by_cases hx : 0 < x <;> simp [mem_effectiveDomain, negLog, hx]

theorem fenchelConjugate_negLog_of_neg (hy : y < 0) :
    fenchelConjugate negLog y = ↑(-1 - log (-y)) := by
  have hy' := neg_pos.mpr hy
  apply le_antisymm
  · refine fenchelConjugate_le_coe_iff.mpr fun x => ?_
    by_cases hx : 0 < x
    · have h := log_le_sub_one_of_pos (mul_pos hy' hx)
      rw [log_mul hy'.ne' hx.ne'] at h
      rw [negLog, ite_eq_left hx, Real.inner_apply, EReal.coe_le_coe_iff]
      linarith
    · simp [negLog, hx]
  · refine le_trans ?_ (inner_sub_le_fenchelConjugate _ (-y)⁻¹ y)
    rw [Real.inner_apply, negLog, ite_eq_left (inv_pos.mpr hy'), log_inv, neg_neg, inv_neg,
      mul_neg, mul_inv_cancel₀ hy.ne, EReal.coe_sub]

theorem fenchelConjugate_negLog_of_nonneg (hy : 0 ≤ y) :
    fenchelConjugate negLog y = ⊤ := by
  apply top_unique
  apply EReal.ge_of_forall_gt_iff_ge.mp
  intro r _
  refine le_trans ?_ (inner_sub_le_fenchelConjugate _ (exp r) y)
  rw [Real.inner_apply, negLog, ite_eq_left (exp_pos r), log_exp, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, sub_neg_eq_add]
  exact le_add_of_nonneg_left (mul_nonneg hy (exp_pos r).le)

end Optimlib
