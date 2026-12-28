/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples

/-- All scalar equations `x² = a` have the same Lipschitz Jacobian. -/
theorem newton_square_data (a : ℝ) :
    let f := fun x : ℝ => x ^ 2 - a
    Differentiable ℝ f ∧ (∀ x, fderiv ℝ f x = (2 * x) • ContinuousLinearMap.id ℝ ℝ) ∧
      LipschitzWith 2 (fderiv ℝ f) := by
  intro f
  have hd (x : ℝ) : HasDerivAt f (2 * x) x := by
    simpa [f] using (hasDerivAt_pow 2 x).sub_const a
  have he (x : ℝ) : fderiv ℝ f x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    rw [(hd x).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun y => mul_comm y (2 * x)
  refine ⟨fun x => (hd x).differentiableAt, he, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [he, he, dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, ContinuousLinearMap.norm_id,
    norm_mul, dist_eq_norm]
  norm_num

/-- At the positive root of `x² = 1`, all nearby starts have a well-defined
orbit with a uniform quadratic error bound and limit `1`. -/
theorem newton_square_simple_root :
    let f := fun x : ℝ => x ^ 2 - 1
    ∃ r > 0, ∃ C : ℝ, ∀ x ∈ closedBall (1 : ℝ) r,
      let u := fun k => (newtonStep f)^[k] x
      (∀ k, u k ∈ closedBall 1 r ∧ (fderiv ℝ f (u k)).IsInvertible ∧
        dist (u (k + 1)) 1 ≤ C * dist (u k) 1 ^ 2) ∧ Tendsto u atTop (𝓝 1) := by
  intro f
  obtain ⟨hd, he, hL⟩ := newton_square_data 1
  have hi : (fderiv ℝ f 1).IsInvertible := by
    apply isInvertible_of_inner_pos
    intro u hu
    rw [he]
    change 0 < ⟪(2 * (1 : ℝ)) • u, u⟫
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨r, h⟩ := exists_newtonBall (s := univ) univ_mem (by norm_num [f] : f 1 = 0) hi
    (fun x _ => hd x) hL.lipschitzOnWith
  exact ⟨r, h.radius_pos, _, fun _ hx => ⟨fun k => ⟨h.mapsTo.iterate k hx,
    h.isInvertible_iterate hx k, h.dist_iterate_succ_le hx k⟩, h.tendsto hx⟩⟩

/-- At the double root of `x² = 0` the Jacobian is singular, even though it is
Lipschitz. At every positive start the Newton step only halves the error. -/
theorem newton_square_double_root :
    let f := fun x : ℝ => x ^ 2
    f 0 = 0 ∧ LipschitzWith 2 (fderiv ℝ f) ∧ ¬ (fderiv ℝ f 0).IsInvertible ∧
      ∀ x > 0, newtonStep f x = x / 2 := by
  rw [show (fun x : ℝ => x ^ 2) = (fun x => x ^ 2 - 0) by simp]
  intro f
  obtain ⟨_, he, hL⟩ := newton_square_data 0
  refine ⟨by norm_num [f], hL, fun hi => ?_, fun x hx => ?_⟩
  · exact one_ne_zero (hi.injective (a₁ := 1) (a₂ := 0) (by simp [f]))
  · have hi : (fderiv ℝ f x).IsInvertible := by
      apply isInvertible_of_inner_pos
      intro u hu
      rw [he]
      change 0 < ⟪(2 * x) • u, u⟫
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
    apply (newtonStep_eq_iff hi).mpr
    rw [he]
    change (2 * x) * (x / 2 - x) = -(x ^ 2 - 0)
    ring

/-- No fixed quadratic error coefficient works on any ball about the double root. -/
theorem newton_square_no_quadratic_bound (C r : ℝ) (hr : 0 < r) :
    let f := fun x : ℝ => x ^ 2
    ∃ x ∈ ball (0 : ℝ) r, C * dist x 0 ^ 2 < dist (newtonStep f x) 0 := by
  intro f
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), C * x < 1 / 2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hx', hx''⟩ := (hpos.and
    (((eventually_lt_nhds hr).and h).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨x, by simpa [mem_ball, Real.dist_eq, abs_of_pos hx] using hx', ?_⟩
  rw [newton_square_double_root.2.2.2 x hx, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_pos hx, abs_of_pos (half_pos hx)]
  linarith only [mul_lt_mul_of_pos_right hx'' hx]

section Quadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform positivity, not a separate inverse hypothesis, suffices to solve
any symmetric positive definite quadratic with this lower bound in one step. -/
theorem newton_uniformly_positive_quadratic {A : H →L[ℝ] H} {m : ℝ}
    (hs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (hm : 0 < m)
    (hpos : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫) (b x : H) :
    let f := quadraticObjective A b
    A (newtonStep (gradient f) x) = b ∧ IsMinOn f univ (newtonStep (gradient f) x) := by
  intro f
  have hi := isInvertible_of_uniform_inner_pos hm hpos
  exact ⟨(congrArg A (newtonStep_gradient_quadraticObjective hs hi b x)).trans
    (hi.self_apply_inverse b), isMinOn_newtonStep_quadraticObjective hs hi
      (fun u => (mul_nonneg hm.le (sq_nonneg ‖u‖)).trans (hpos u)) b x⟩

/-- The identity Hessian is positive definite on any real Hilbert space. Newton
reaches the minimizer of `‖y‖² / 2 - ⟪b,y⟫` in one step from arbitrary `x`. -/
theorem newton_identity_quadratic (b x : H) :
    let f := quadraticObjective (ContinuousLinearMap.id ℝ H) b
    newtonStep (gradient f) x = b ∧ IsMinOn f univ (newtonStep (gradient f) x) := by
  exact newton_uniformly_positive_quadratic (A := ContinuousLinearMap.id ℝ H)
    (fun _ _ => rfl) zero_lt_one (fun _ => by simp) b x

/-- A constant Hessian permits Lipschitz constant zero, also at a stationary start. -/
theorem newton_identity_gradient_ball (b : H) :
    let f := quadraticObjective (ContinuousLinearMap.id ℝ H) b
    ∃ r, NewtonBall (gradient f) b r 0 := by
  intro f
  let A := ContinuousLinearMap.id ℝ H
  have hg (y : H) : HasGradientAt f (A y - b) y :=
    hasGradientAt_quadraticObjective (A := A) (fun _ _ => rfl) b y
  have hp : HasGradientAt f 0 b := by simpa [A] using hg b
  have hd (y : H) : HasFDerivAt (gradient f) A y := by
    rw [show gradient f = fun z => A z - b from funext fun z => (hg z).gradient]
    exact A.hasFDerivAt.sub_const b
  have hi : (fderiv ℝ (gradient f) b).IsInvertible := by
    rw [(hd b).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ H, rfl⟩
  have hl : LipschitzWith 0 (fderiv ℝ (gradient f)) := by
    rw [show fderiv ℝ (gradient f) = fun _ => A from funext fun y => (hd y).fderiv]
    exact LipschitzWith.const _
  simpa using exists_newtonBall_gradient (s := univ) univ_mem hp hi
    (fun y _ => (hd y).differentiableAt) hl.lipschitzOnWith

end Quadratic

end Optimlib.Examples

#print axioms Optimlib.quadraticObjective
#print axioms Optimlib.hasGradientAt_quadraticObjective
#print axioms Optimlib.newtonStep
#print axioms Optimlib.newtonStep_eq_iff
#print axioms Optimlib.dist_newtonStep_le
#print axioms Optimlib.NewtonBall
#print axioms Optimlib.exists_newtonBall
#print axioms Optimlib.NewtonBall.mapsTo
#print axioms Optimlib.NewtonBall.isInvertible_iterate
#print axioms Optimlib.NewtonBall.dist_iterate_succ_le
#print axioms Optimlib.NewtonBall.tendsto
#print axioms Optimlib.exists_newtonBall_gradient
#print axioms Optimlib.newtonStep_gradient_quadraticObjective
#print axioms Optimlib.isMinOn_newtonStep_quadraticObjective
#print axioms Optimlib.isInvertible_of_uniform_inner_pos
#print axioms Optimlib.isInvertible_of_inner_pos
#print axioms Optimlib.Examples.newton_square_data
#print axioms Optimlib.Examples.newton_square_simple_root
#print axioms Optimlib.Examples.newton_square_double_root
#print axioms Optimlib.Examples.newton_square_no_quadratic_bound
#print axioms Optimlib.Examples.newton_uniformly_positive_quadratic
#print axioms Optimlib.Examples.newton_identity_quadratic
#print axioms Optimlib.Examples.newton_identity_gradient_ball
