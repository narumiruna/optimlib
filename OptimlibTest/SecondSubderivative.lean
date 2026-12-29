/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Second subderivatives at a corner

For `|x| + x²` at zero with slope one, constant directions recover every value.
At direction zero a moving direction nevertheless gives a different limit.
-/

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.SecondSubderivative

/-- A nonsmooth function with a quadratic term on both sides of zero. -/
noncomputable def corner (x : ℝ) : EReal := ((|x| + x ^ 2 : ℝ) : EReal)

theorem finite_zero : corner 0 ≠ ⊤ ∧ corner 0 ≠ ⊥ :=
  ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

theorem slope_one : (1 : ℝ) ∈ regularSubdiff corner 0 := by
  refine mem_regularSubdiff_iff_eventually.mpr
    ⟨finite_zero.1, finite_zero.2, fun ε hε => .of_forall fun y => ?_⟩
  rw [corner, corner, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.inner_apply, sub_zero,
    one_mul, abs_zero]
  linarith [mul_nonneg hε.le (norm_nonneg y), sq_nonneg y, le_abs_self y]

local notation "Q" => secondDifferenceQuotient corner 0 1 finite_zero
local notation "D" => secondSubderivative corner 0 1 finite_zero

/-- Split off the nonnegative penalty for directions outside the right half-line. -/
theorem quotient_eq {t : ℝ} (ht : 0 < t) (w : ℝ) :
    Q t w = ((2 * w ^ 2 + 2 * (|w| - w) / t : ℝ) : EReal) := by
  rw [secondDifferenceQuotient, corner, corner, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_div, EReal.coe_eq_coe_iff, zero_add, smul_eq_mul, abs_mul, abs_of_pos ht,
    Real.inner_apply, one_mul, abs_zero]
  field_simp
  ring

/-- The joint lower bound includes perturbations across the corner. -/
theorem quadratic_lower (w : ℝ) : ((2 * w ^ 2 : ℝ) : EReal) ≤ D w := by
  have hu : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have ht : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝[>] 0) := tendsto_fst
  unfold secondSubderivative
  refine (EReal.tendsto_coe.mpr ((hu.pow 2).const_mul 2)).liminf_eq.ge.trans
    (liminf_le_liminf ?_)
  filter_upwards [ht.eventually self_mem_nhdsWithin] with p (hp : 0 < p.1)
  rw [quotient_eq hp, EReal.coe_le_coe_iff]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg two_pos.le (sub_nonneg.mpr (le_abs_self _))) hp.le)

theorem fixed_nonneg {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun t => Q t w) (𝓝[>] 0) (𝓝 ((2 * w ^ 2 : ℝ) : EReal)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [quotient_eq ht, abs_of_nonneg hw]

theorem second_nonneg {w : ℝ} (hw : 0 ≤ w) : D w = ((2 * w ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (le_trans ?_ (fixed_nonneg hw).liminf_eq.le) (quadratic_lower w)
  exact secondSubderivative_le_liminf tendsto_id tendsto_const_nhds

/-- For a negative limiting direction the numerator of the penalty stays positive,
so even varying the direction cannot prevent divergence. -/
theorem joint_negative {w : ℝ} (hw : w < 0) :
    Tendsto (fun p : ℝ × ℝ => Q p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 ⊤) := by
  have hu : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have ht : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝[>] 0) := tendsto_fst
  have hpos : 0 < 2 * (|w| - w) := mul_pos two_pos (sub_pos.mpr (hw.trans_le (abs_nonneg w)))
  have hd := ((hu.abs.sub hu).const_mul 2).pos_mul_atTop hpos ht.inv_tendsto_nhdsGT_zero
  refine (EReal.tendsto_coe_atTop.comp (((hu.pow 2).const_mul 2).add_atTop hd)).congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with p (hp : 0 < p.1)
  rw [quotient_eq hp, div_eq_mul_inv]
  rfl

theorem second_negative {w : ℝ} (hw : w < 0) : D w = ⊤ :=
  (joint_negative hw).liminf_eq

/-- Scaling by three multiplies the value by nine. -/
theorem scale_three : D 3 = ((18 : ℝ) : EReal) := by
  have h := secondSubderivative_smul corner 0 1 finite_zero 1 (show (0 : ℝ) < 3 by norm_num)
  rw [smul_eq_mul, mul_one, second_nonneg zero_le_one, ← EReal.coe_mul] at h
  norm_num at h ⊢
  exact h

/-- In contrast, the degree-two formula cannot hold at scale `-1`. -/
theorem reflection_fails : D (-1) ≠ D 1 := by
  rw [second_negative (by norm_num), second_nonneg zero_le_one]
  exact (EReal.coe_ne_top _).symm

/-- Holding `w` fixed recovers the joint lower limit, including when it is infinite. -/
theorem constant_recovery (w : ℝ) : Tendsto (fun t => Q t w) (𝓝[>] 0) (𝓝 (D w)) := by
  rcases lt_or_ge w 0 with hw | hw
  · rw [second_negative hw]
    have hpath : Tendsto (fun t : ℝ => (t, w)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 w) :=
      tendsto_id.prodMk tendsto_const_nhds
    simpa only [Function.comp_def] using (joint_negative hw).comp hpath
  · rw [second_nonneg hw]
    exact fixed_nonneg hw

theorem twice_epi : IsTwiceEpiDifferentiableAt corner 0 1 finite_zero := by
  refine isTwiceEpiDifferentiableAt_iff_recovery.mpr fun t ht w => ?_
  exact ⟨fun _ => w, tendsto_const_nhds, (constant_recovery w).comp ht⟩

theorem fixed_zero : Tendsto (fun t => Q t 0) (𝓝[>] 0) (𝓝 0) := by
  simpa using fixed_nonneg (w := 0) le_rfl

/-- The direction `-t` tends to zero but leaves a penalty of four. -/
theorem moving_zero : Tendsto (fun t => Q t (-t)) (𝓝[>] 0) (𝓝 ((4 : ℝ) : EReal)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h4 : Tendsto (fun t : ℝ => 2 * t ^ 2 + 4) (𝓝[>] 0) (𝓝 4) := by
    simpa using ((ht.pow 2).const_mul 2).add_const 4
  refine (EReal.tendsto_coe.mpr h4).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [quotient_eq ht, abs_neg, abs_of_pos ht, EReal.coe_eq_coe_iff]
  field_simp
  ring

/-- Twice epi-differentiability does not imply an ordinary joint limit. -/
theorem no_joint_limit :
    ¬ ∃ a : EReal, Tendsto (fun p : ℝ × ℝ => Q p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 a) := by
  rintro ⟨a, ha⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).neg
  have h0 : a = 0 := tendsto_nhds_unique (ha.comp (tendsto_id.prodMk tendsto_const_nhds)) fixed_zero
  have h4 : a = ((4 : ℝ) : EReal) := tendsto_nhds_unique (ha.comp (tendsto_id.prodMk hn)) moving_zero
  exact (EReal.coe_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0)) (h4.symm.trans h0)

end Optimlib.Examples.SecondSubderivative

#print axioms Optimlib.secondDifferenceQuotient
#print axioms Optimlib.secondSubderivative
#print axioms Optimlib.IsTwiceEpiDifferentiableAt
#print axioms Optimlib.secondSubderivative_smul
#print axioms Optimlib.secondSubderivative_le_liminf
#print axioms Optimlib.epiConverges_secondDifferenceQuotient_iff
#print axioms Optimlib.isTwiceEpiDifferentiableAt_iff_recovery
#print axioms Optimlib.Examples.SecondSubderivative.corner
#print axioms Optimlib.Examples.SecondSubderivative.finite_zero
#print axioms Optimlib.Examples.SecondSubderivative.slope_one
#print axioms Optimlib.Examples.SecondSubderivative.quotient_eq
#print axioms Optimlib.Examples.SecondSubderivative.quadratic_lower
#print axioms Optimlib.Examples.SecondSubderivative.fixed_nonneg
#print axioms Optimlib.Examples.SecondSubderivative.second_nonneg
#print axioms Optimlib.Examples.SecondSubderivative.joint_negative
#print axioms Optimlib.Examples.SecondSubderivative.second_negative
#print axioms Optimlib.Examples.SecondSubderivative.scale_three
#print axioms Optimlib.Examples.SecondSubderivative.reflection_fails
#print axioms Optimlib.Examples.SecondSubderivative.constant_recovery
#print axioms Optimlib.Examples.SecondSubderivative.twice_epi
#print axioms Optimlib.Examples.SecondSubderivative.fixed_zero
#print axioms Optimlib.Examples.SecondSubderivative.moving_zero
#print axioms Optimlib.Examples.SecondSubderivative.no_joint_limit
