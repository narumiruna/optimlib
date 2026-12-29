/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- A step towards zero on the ray attains both upper bounds, including at zero step. -/
theorem negLog_sharp_estimates {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    let f := fun x => -Real.log x
    localNorm (negLogHessian 1) (-r) = r ∧
    localNorm (negLogHessian (1 + -r)) 1 = localNorm (negLogHessian 1) 1 / (1 - r) ∧
    |⟪gradient f (1 + -r) - gradient f 1 - negLogHessian 1 (-r), (1 : ℝ)⟫| =
      r ^ 2 / (1 - r) * localNorm (negLogHessian 1) 1 := by
  intro f
  have hy : 0 < 1 + -r := by linarith
  rw [localNorm_negLogHessian zero_lt_one, abs_neg, abs_of_nonneg hr, div_one,
    localNorm_negLogHessian hy, localNorm_negLogHessian zero_lt_one, abs_one, div_one,
    ← sub_eq_add_neg]
  refine ⟨rfl, rfl, ?_⟩
  have hs := sub_pos.mpr hr'
  unfold f
  rw [gradient_negLog hs, gradient_negLog zero_lt_one, Real.inner_apply, mul_one, mul_one]
  have he : -(1 - r)⁻¹ - -(1 : ℝ)⁻¹ - negLogHessian 1 (-r) = -(r ^ 2 / (1 - r)) := by
    simp [negLogHessian]
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hs.le)]

/-- Exercise the comparison and Taylor theorems themselves at the zero direction. -/
theorem negLog_zero_step (u : ℝ) :
    let f := fun x => -Real.log x
    localNorm (negLogHessian 1) u ≤ localNorm (negLogHessian (1 + 0)) u ∧
    |⟪gradient f (1 + 0) - gradient f 1 - negLogHessian 1 0, u⟫| ≤ 0 := by
  intro f
  have hx : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have hr : localNorm (negLogHessian 1) 0 < 1 := by simp
  have hy := dikinOn_negLog _ hx 0 hr
  have h := hasLocalHessian_negLog.compare mixedSelfConcordantOn_negLog hessianPosOn_negLog
    hx hy hr u
  have ht := hasLocalHessian_negLog.taylor mixedSelfConcordantOn_negLog hessianPosOn_negLog
    hx hy hr u
  simpa only [localNorm_zero, sub_zero, one_mul, zero_pow (by decide : 2 ≠ 0), zero_div,
    zero_mul, f] using And.intro h.1 ht

/-- Scaling by a positive constant below one can destroy even the diagonal bound. -/
theorem quarter_negLog_not_selfConcordant :
    let H := (1 / 4 : ℝ) • negLogHessian
    HasLocalHessian (Ioi 0) (fun x => -(1 / 4) * Real.log x) H ∧
    ¬ SelfConcordantOn (Ioi 0) H := by
  intro H
  constructor
  · have he : (fun x => -(1 / 4) * Real.log x) = (1 / 4 : ℝ) • (fun x => -Real.log x) := by
      ext x
      simp
    rw [he]
    exact hasLocalHessian_negLog.smul (by norm_num)
  · intro hs
    obtain ⟨a, ha, hb⟩ := hs 1 (mem_Ioi.mpr zero_lt_one) 1
    have hd : HasDerivAt (fun t : ℝ => ⟪H (1 + t • (1 : ℝ)) 1, (1 : ℝ)⟫) (-(1 / 2)) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).fun_div
        (((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow 2) (by norm_num)
      simpa [H, negLogHessian, div_eq_mul_inv] using h.congr_deriv
        (show _ = -(1 / 2 : ℝ) by norm_num)
    have hn : localNorm (H 1) 1 = 1 / 2 := by
      rw [localNorm, show ⟪H 1 1, (1 : ℝ)⟫ = (1 / 2 : ℝ) ^ 2 by norm_num [H, negLogHessian],
        Real.sqrt_sq (by norm_num)]
    rw [ha.unique hd, hn] at hb
    norm_num at hb

/-- A positive-definite square restricted to a small open interval fails Dikin containment. -/
theorem restricted_square_not_dikin :
    let D := Ioo (-(1 / 4) : ℝ) (1 / 4)
    let H := fun _ : ℝ => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    HasLocalHessian D (fun x => x ^ 2) H ∧ HessianPosOn D H ∧
      MixedSelfConcordantOn D H ∧ ¬ DikinOn D H := by
  intro D H
  have he : (fun x : ℝ => x ^ 2) = (2 : ℝ) • (fun x : ℝ => ‖x‖ ^ 2 / 2) := by
    ext x
    simp [Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨?_, ?_, mixedSelfConcordantOn_const D _, ?_⟩
  · rw [he]
    exact (hasLocalHessian_normSq.restrict (subset_univ D) isOpen_Ioo (convex_Ioo _ _)).smul
      (by norm_num)
  · intro x hx u hu
    change 0 < ⟪(2 : ℝ) • u, u⟫
    rw [real_inner_smul_left]
    exact mul_pos (by norm_num) (real_inner_self_pos.mpr hu)
  · intro hd
    have h := hd 0 (by norm_num [D]) (1 / 2) (by
      rw [localNorm, Real.sqrt_lt (by norm_num [H]) zero_le_one]
      norm_num [H])
    norm_num [D] at h

/-- A noninjective affine pullback preserves both third-derivative bounds but loses strict
positivity even when its image is wholly inside the domain. -/
theorem constant_log_pullback :
    let H := pullHessian negLogHessian (0 : ℝ →L[ℝ] ℝ) 1
    HasLocalHessian univ (fun _ : ℝ => -Real.log 1) H ∧
      MixedSelfConcordantOn univ H ∧ SelfConcordantOn univ H ∧ ¬ HessianPosOn univ H := by
  intro H
  have hm : MixedSelfConcordantOn univ H := by
    simpa [H] using mixedSelfConcordantOn_negLog.pull (0 : ℝ →L[ℝ] ℝ) 1
  refine ⟨?_, hm, hm.diagonal, ?_⟩
  · simpa [H] using hasLocalHessian_negLog.pull (0 : ℝ →L[ℝ] ℝ) 1
  · intro hp
    have h := hp 0 (mem_univ _) 1 one_ne_zero
    unfold H at h
    rw [pullHessian_inner] at h
    simp at h

section Orthant

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι
private abbrev positiveCoordinates (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 < x i}
local notation "P" => positiveCoordinates ι

/-- Pull back the scalar log along each coordinate and add on the common domain. -/
private theorem finite_logs (s : Finset ι) :
    ∃ H : X → X →L[ℝ] X, HasLocalHessian P (fun x => -∑ i ∈ s, Real.log (x i)) H ∧
      MixedSelfConcordantOn P H ∧ ∀ x u : X, ⟪H x u, u⟫ = ∑ i ∈ s, u i ^ 2 / x i ^ 2 := by
  classical
  have ho : IsOpen P := by
    rw [positiveCoordinates, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  have hc : Convex ℝ P := by
    rw [positiveCoordinates, ofPred_forall]
    exact convex_iInter fun i =>
      (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj i).toLinearMap
  induction s using Finset.induction_on with
  | empty =>
    have h := (hasLocalHessian_normSq.restrict (subset_univ P) ho hc).smul (le_refl (0 : ℝ))
    refine ⟨fun _ => 0, ?_, mixedSelfConcordantOn_const _ _, ?_⟩
    · simpa [Pi.zero_def] using h
    · intros
      simp
  | @insert i s hi ih =>
    obtain ⟨H, hf, hm, he⟩ := ih
    let A := EuclideanSpace.proj (𝕜 := ℝ) i
    have hsub : P ⊆ {x | A x + 0 ∈ Ioi 0} := by
      intro x hx
      change 0 < x i + 0
      simpa using hx i
    have hk := (hasLocalHessian_negLog.pull A 0).restrict hsub ho hc
    have hn : MixedSelfConcordantOn P (pullHessian negLogHessian A 0) :=
      fun x hx => mixedSelfConcordantOn_negLog.pull A 0 x (hsub hx)
    refine ⟨pullHessian negLogHessian A 0 + H, ?_, hn.add hm hk hf, ?_⟩
    · have hfun : (fun x : X => -∑ j ∈ insert i s, Real.log (x j)) =
          (fun x => -Real.log (A x + 0)) + (fun x : X => -∑ j ∈ s, Real.log (x j)) := by
        ext x
        simp only [Finset.sum_insert hi, neg_add, Pi.add_apply, add_zero]
        rfl
      rw [hfun]
      exact hk.add hf
    · intro x u
      change ⟪pullHessian negLogHessian A 0 x u + H x u, u⟫ = _
      rw [inner_add_left, pullHessian_inner, add_zero, he, Finset.sum_insert hi]
      change ⟪negLogHessian (x i) (u i), u i⟫ + _ = _
      simp [negLogHessian, div_eq_mul_inv]
      ring

/-- The existing finite-coordinate LP barrier is a nondegenerate mixed witness. -/
theorem lpLogBarrier_selfConcordant :
    let D := {x : X | ∀ i, 0 < x i}
    ∃ H : X → X →L[ℝ] X, HasLocalHessian D lpLogBarrier H ∧
      MixedSelfConcordantOn D H ∧ HessianPosOn D H := by
  intro D
  obtain ⟨H, hf, hm, he⟩ := finite_logs (Finset.univ : Finset ι)
  refine ⟨H, hf, hm, ?_⟩
  intro x hx u hu
  obtain ⟨i, hi⟩ := not_forall.mp (mt PiLp.ext hu)
  rw [he]
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _,
    div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_ne_zero (hx i).ne')⟩

end Orthant

end Optimlib.Examples

#print axioms Optimlib.localNorm
#print axioms Optimlib.HessianPosOn
#print axioms Optimlib.DikinOn
#print axioms Optimlib.HasLocalHessian
#print axioms Optimlib.MixedSelfConcordantOn
#print axioms Optimlib.SelfConcordantOn
#print axioms Optimlib.MixedSelfConcordantOn.diagonal
#print axioms Optimlib.localNorm_nonneg
#print axioms Optimlib.localNorm_smul
#print axioms Optimlib.localNorm_zero
#print axioms Optimlib.HessianPosOn.localNorm_pos
#print axioms Optimlib.HasLocalHessian.hasGradientAt
#print axioms Optimlib.HasLocalHessian.localNorm_sq
#print axioms Optimlib.HasLocalHessian.convexOn
#print axioms Optimlib.HasLocalHessian.cauchy_schwarz
#print axioms Optimlib.HasLocalHessian.localNorm_add_le
#print axioms Optimlib.HasLocalHessian.dual_bound_iff
#print axioms Optimlib.HasLocalHessian.exists_dual_norm
#print axioms Optimlib.HasLocalHessian.gradient_add_linear
#print axioms Optimlib.HasLocalHessian.add_linear
#print axioms Optimlib.pullHessian
#print axioms Optimlib.pullHessian_inner
#print axioms Optimlib.HessianPosOn.pull
#print axioms Optimlib.HasLocalHessian.restrict
#print axioms Optimlib.HasLocalHessian.fderiv_two
#print axioms Optimlib.HasLocalHessian.hasDerivAt_form
#print axioms Optimlib.HasLocalHessian.mixed_iff
#print axioms Optimlib.HasLocalHessian.diagonal_iff
#print axioms Optimlib.HasLocalHessian.add
#print axioms Optimlib.HasLocalHessian.smul
#print axioms Optimlib.HasLocalHessian.pull
#print axioms Optimlib.MixedSelfConcordantOn.smul
#print axioms Optimlib.SelfConcordantOn.smul
#print axioms Optimlib.MixedSelfConcordantOn.add
#print axioms Optimlib.SelfConcordantOn.add
#print axioms Optimlib.MixedSelfConcordantOn.pull
#print axioms Optimlib.SelfConcordantOn.pull

#print axioms Optimlib.HasLocalHessian.compare
#print axioms Optimlib.HasLocalHessian.taylor
#print axioms Optimlib.mixedSelfConcordantOn_const
#print axioms Optimlib.hessianPosOn_id
#print axioms Optimlib.localNorm_id
#print axioms Optimlib.gradient_halfNormSq
#print axioms Optimlib.hasLocalHessian_normSq
#print axioms Optimlib.negLogHessian
#print axioms Optimlib.localNorm_negLogHessian
#print axioms Optimlib.gradient_negLog
#print axioms Optimlib.hasLocalHessian_negLog
#print axioms Optimlib.hessianPosOn_negLog
#print axioms Optimlib.mixedSelfConcordantOn_negLog
#print axioms Optimlib.dikinOn_negLog

#print axioms Optimlib.Examples.negLog_sharp_estimates
#print axioms Optimlib.Examples.negLog_zero_step
#print axioms Optimlib.Examples.quarter_negLog_not_selfConcordant
#print axioms Optimlib.Examples.restricted_square_not_dikin
#print axioms Optimlib.Examples.constant_log_pullback
#print axioms Optimlib.Examples.lpLogBarrier_selfConcordant
