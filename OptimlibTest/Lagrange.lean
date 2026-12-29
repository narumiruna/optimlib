/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "K₊" => ProperCone.nonneg ℝ ℝ

private theorem scalar_dual_iff {y : ℝ} : y ∈ ProperCone.innerDual (K₊ : Set ℝ) ↔ 0 ≤ y := by
  rw [ProperCone.mem_innerDual]
  constructor
  · intro h
    simpa [Real.inner_apply] using h (x := 1) (ProperCone.mem_nonneg.mpr zero_le_one)
  · intro hy x hx
    rw [Real.inner_apply]
    exact mul_nonneg (ProperCone.mem_nonneg.mp hx) hy

/-- `min x` subject to `x ≥ b` has value `b` and optimal multiplier `1`. -/
theorem lagrange_threshold (b : ℝ) :
    optimalValue id (lagrangeFeasible K₊ (fun x => b - x)) = (b : EReal) ∧
    lagrangeDualFunction id (fun x => b - x) 1 = (b : EReal) ∧
    lagrangeDualValue K₊ id (fun x => b - x) = (b : EReal) := by
  have hx : b ∈ lagrangeFeasible K₊ (fun x => b - x) := by simp [lagrangeFeasible]
  have hy := scalar_dual_iff.mpr zero_le_one
  have hl : (b : EReal) ≤ lagrangeDualFunction id (fun x => b - x) 1 := by
    simp [le_lagrangeDualFunction_iff, lagrangian]
  have hw := lagrangeWeakDuality K₊ id (fun x => b - x)
  have hp : optimalValue id (lagrangeFeasible K₊ (fun x => b - x)) ≤ (b : EReal) :=
    optimalValue_le id hx
  have hd := lagrangeDualFunction_le_dualValue id (fun x => b - x) hy
  exact ⟨le_antisymm hp (hl.trans (hd.trans hw)), le_antisymm (hd.trans (hw.trans hp)) hl,
    le_antisymm (hw.trans hp) (hl.trans hd)⟩

/-- Relaxation by `d` lowers the threshold by `d`, not the other way round. -/
theorem lagrange_threshold_sensitivity (b d : ℝ) :
    optimalValue id {x | d - (b - x) ∈ K₊} = (↑(b - d) : EReal) := by
  obtain ⟨hp, hd, _⟩ := lagrange_threshold b
  have h := lagrange_rhs_support (scalar_dual_iff.mpr zero_le_one) (hd.trans hp.symm) d
  rw [hp, Real.inner_apply, mul_one, ← EReal.coe_sub] at h
  refine le_antisymm (optimalValue_le id (x := b - d) ?_) h
  simp

/-- Feasible zero gap certifies both optimality and a saddle point. -/
theorem lagrange_threshold_certificate (b : ℝ) :
    b ∈ minimizers id (lagrangeFeasible K₊ (fun x => b - x)) ∧
      IsSaddlePointOn univ (ProperCone.innerDual (K₊ : Set ℝ) : Set ℝ)
        (lagrangian id (fun x => b - x)) b 1 := by
  have hx : b ∈ lagrangeFeasible K₊ (fun x => b - x) := by simp [lagrangeFeasible]
  have hy := scalar_dual_iff.mpr zero_le_one
  have hz : primalDualGap id (fun x => b - x) b 1 = 0 :=
    primalDualGap_eq_zero_iff.mpr (lagrange_threshold b).2.1
  exact ⟨((primalDualGap_eq_zero_iff_optimal hx hy).mp hz).1,
    (lagrangian_isSaddlePointOn_iff hy).mpr ⟨hx, hz⟩⟩

/-- Even with a finite primal minimum, a dual feasible point can have value `⊥`. -/
theorem lagrange_unbounded_inner (b : ℝ) :
    lagrangeDualFunction id (fun x => b - x) 0 = ⊥ ∧
      primalDualGap id (fun x => b - x) b 0 = ⊤ := by
  have h : lagrangeDualFunction id (fun x => b - x) 0 = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra! h
    obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real h
    exact hr.not_ge (by simpa [lagrangian] using lagrangeDualFunction_le id (fun x => b - x) r 0)
  exact ⟨h, by rw [primalDualGap, h, EReal.coe_sub_bot]⟩

/-- When `x` is unconstrained below, weak duality forces the dual value to `⊥`. -/
theorem lagrange_unbounded_primal :
    optimalValue id (lagrangeFeasible K₊ (fun _ : ℝ => -1)) = ⊥ ∧
    lagrangeDualValue K₊ id (fun _ : ℝ => -1) = ⊥ := by
  have hp : optimalValue id (lagrangeFeasible K₊ (fun _ : ℝ => -1)) = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra! h
    obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real h
    exact hr.not_ge (optimalValue_le id (x := r) (by simp [lagrangeFeasible]))
  exact ⟨hp, eq_bot_iff.mpr ((lagrangeWeakDuality _ _ _).trans hp.le)⟩

/-- The impossible inequality `1 ≤ 0` makes the dual unbounded above. -/
theorem lagrange_unbounded_dual :
    lagrangeDualValue K₊ (fun _ : ℝ => 0) (fun _ => 1) = ⊤ := by
  apply eq_top_iff.mpr
  by_contra! h
  obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real h
  have hy := scalar_dual_iff.mpr (le_max_left (0 : ℝ) r)
  apply hr.not_ge
  refine le_trans ?_ (lagrangeDualFunction_le_dualValue _ _ hy)
  simp [le_lagrangeDualFunction_iff, lagrangian]

/-- Slater gives an attained dual maximum although `exp` has no minimizer. -/
theorem slater_unattained_primal :
    let g := fun _ : ℝ => (-1 : ℝ)
    minimizers Real.exp (lagrangeFeasible K₊ g) = ∅ ∧ lagrangeDualValue K₊ Real.exp g = 0 ∧
      ∃ y ∈ ProperCone.innerDual (K₊ : Set ℝ), lagrangeDualFunction Real.exp g y = 0 := by
  intro g
  have hv : optimalValue Real.exp (lagrangeFeasible K₊ g) = (↑(0 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_optimalValue_iff.mpr fun x _ => EReal.coe_le_coe (Real.exp_pos x).le)
    by_contra! h
    obtain ⟨r, hr, hu⟩ := EReal.exists_between_coe_real h
    have hx : Real.log r ∈ lagrangeFeasible K₊ g := by simp [lagrangeFeasible, g]
    apply hu.not_ge
    simpa [Real.exp_log (EReal.coe_lt_coe_iff.mp hr)] using optimalValue_le Real.exp hx
  have hg : ConeConvexOn K₊ univ g := by
    refine ⟨convex_univ, fun _ _ _ _ a b _ _ hab => ?_⟩
    simp only [ProperCone.mem_nonneg, g, smul_eq_mul]
    linarith
  have hs : ∃ x, -g x ∈ interior (K₊ : Set ℝ) := ⟨0, by simp [g]⟩
  obtain ⟨he, y, hy, _, hd⟩ := lagrangeStrongDuality_of_slater convexOn_exp hg hs hv
  rw [EReal.coe_zero] at hv
  refine ⟨eq_empty_of_forall_notMem fun x hx => ?_, he.trans hv, y, hy, hd.trans hv⟩
  exact (EReal.coe_pos.mpr (Real.exp_pos x)).ne (hv.symm.trans
    (mem_minimizers_iff_optimalValue.mp hx).2)

/-- Without Slater, `min x` subject to `x² ≤ 0` has equal finite values but
no dual maximizer. -/
theorem lagrange_unattained_dual :
    let g := fun x : ℝ => x ^ 2
    optimalValue id (lagrangeFeasible K₊ g) = 0 ∧ lagrangeDualValue K₊ id g = 0 ∧
      ∀ y ∈ ProperCone.innerDual (K₊ : Set ℝ), lagrangeDualFunction id g y < 0 := by
  intro g
  have hp : optimalValue id (lagrangeFeasible K₊ g) = 0 := by
    have hx : (0 : ℝ) ∈ minimizers id (lagrangeFeasible K₊ g) := by
      refine ⟨by simp [lagrangeFeasible, g], fun z hz => ?_⟩
      have h : 0 ≤ -(z ^ 2) := hz
      change 0 ≤ z
      nlinarith
    simpa using (mem_minimizers_iff_optimalValue.mp hx).2
  refine ⟨hp, le_antisymm ((lagrangeWeakDuality _ _ _).trans hp.le) ?_, fun y hy => ?_⟩
  · by_contra! h
    obtain ⟨r, hr, hn⟩ := EReal.exists_between_coe_real h
    have hr' := EReal.coe_neg'.mp hn
    apply hr.not_ge
    refine le_trans (le_lagrangeDualFunction_iff.mpr fun x => ?_)
      (lagrangeDualFunction_le_dualValue _ _ (scalar_dual_iff.mpr
        (inv_nonneg.mpr (neg_nonneg.mpr hr'.le))))
    simp only [lagrangian, Real.inner_apply, id_eq, g]
    rw [← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀ (neg_pos.mpr hr')]
    nlinarith [sq_nonneg (x - r / 2)]
  · have hy' := scalar_dual_iff.mp hy
    have hpos : 0 < y + 1 := by linarith
    refine (lagrangeDualFunction_le id g (-(y + 1)⁻¹) y).trans_lt (EReal.coe_neg'.mpr ?_)
    simp only [lagrangian, id_eq, g, Real.inner_apply]
    field_simp
    linarith

/-- A feasible but suboptimal point has a positive gap, not a saddle certificate. -/
theorem lagrange_positive_gap :
    primalDualGap id (fun x : ℝ => -x) 1 1 = 1 ∧
    ¬ IsSaddlePointOn univ (ProperCone.innerDual (K₊ : Set ℝ) : Set ℝ)
      (lagrangian id (fun x : ℝ => -x)) 1 1 := by
  have h : primalDualGap id (fun x : ℝ => -x) 1 1 = 1 := by
    have he : lagrangeDualFunction id (fun x : ℝ => -x) 1 = 0 := by
      simpa using (lagrange_threshold 0).2.1
    simp [primalDualGap, he]
  exact ⟨h, fun hs => one_ne_zero (h.symm.trans
    ((lagrangian_isSaddlePointOn_iff (scalar_dual_iff.mpr zero_le_one)).mp hs).2)⟩

/-- Zero gap at an infeasible primal point is not an optimality certificate. -/
theorem lagrange_infeasible_zero_gap :
    primalDualGap (fun _ : ℝ => 0) (fun x => 1 - x) 0 0 = 0 ∧
    (0 : ℝ) ∉ minimizers (fun _ => 0) (lagrangeFeasible K₊ (fun x => 1 - x)) := by
  simp [primalDualGap_eq_zero_iff, lagrangeDualFunction, optimalValue, lagrangian,
    mem_minimizers_iff, lagrangeFeasible]

/-- The infeasible multiplier `-1` gives zero gap at a suboptimal feasible point. -/
theorem lagrange_invalid_multiplier :
    (-1 : ℝ) ∉ ProperCone.innerDual (K₊ : Set ℝ) ∧
    primalDualGap (fun x : ℝ => x ^ 2) (fun _ : ℝ => (-1 : ℝ)) 1 (-1) = 0 ∧
    (1 : ℝ) ∉ minimizers (fun x => x ^ 2) (lagrangeFeasible K₊ (fun _ => -1)) := by
  refine ⟨by rw [scalar_dual_iff]; norm_num, primalDualGap_eq_zero_iff.mpr ?_, ?_⟩
  · refine le_antisymm ((lagrangeDualFunction_le _ _ 0 _).trans ?_)
      (le_lagrangeDualFunction_iff.mpr fun x => ?_)
    · norm_num [lagrangian, Real.inner_apply]
    · norm_num [lagrangian, Real.inner_apply, sq_nonneg]
  · intro h
    have hle := h.2 (show (0 : ℝ) ∈ lagrangeFeasible K₊ (fun _ => -1) by simp [lagrangeFeasible])
    norm_num at hle

end Optimlib.Examples

#print axioms Optimlib.lagrangeFeasible
#print axioms Optimlib.lagrangian
#print axioms Optimlib.lagrangeDualFunction
#print axioms Optimlib.primalDualGap
#print axioms Optimlib.mem_lagrangeFeasible_iff
#print axioms Optimlib.lagrangeDualFunction_le
#print axioms Optimlib.le_lagrangeDualFunction_iff
#print axioms Optimlib.primalDualGap_eq_zero_iff
#print axioms Optimlib.lagrangeDualValue
#print axioms Optimlib.lagrangian_le_of_feasible
#print axioms Optimlib.lagrangeDualFunction_le_optimalValue
#print axioms Optimlib.lagrangeDualFunction_le_dualValue
#print axioms Optimlib.lagrangeWeakDuality
#print axioms Optimlib.primalDualGap_nonneg
#print axioms Optimlib.primalDualGap_eq_zero_iff_optimal
#print axioms Optimlib.lagrangian_isSaddlePointOn_iff
#print axioms Optimlib.primalDualGap_eq_zero_iff_complementary
#print axioms Optimlib.lagrange_rhs_support
#print axioms Optimlib.ConeConvexOn
#print axioms Optimlib.exists_lagrangeMultiplier_of_slater
#print axioms Optimlib.lagrangeStrongDuality_of_slater
#print axioms Optimlib.exists_lagrangian_saddlePoint_of_slater
#print axioms Optimlib.Examples.lagrange_threshold
#print axioms Optimlib.Examples.lagrange_threshold_sensitivity
#print axioms Optimlib.Examples.lagrange_threshold_certificate
#print axioms Optimlib.Examples.lagrange_unbounded_inner
#print axioms Optimlib.Examples.lagrange_unbounded_primal
#print axioms Optimlib.Examples.lagrange_unbounded_dual
#print axioms Optimlib.Examples.slater_unattained_primal
#print axioms Optimlib.Examples.lagrange_unattained_dual
#print axioms Optimlib.Examples.lagrange_positive_gap
#print axioms Optimlib.Examples.lagrange_infeasible_zero_gap
#print axioms Optimlib.Examples.lagrange_invalid_multiplier
