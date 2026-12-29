/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples

private theorem lineSearch_quadratic_gradient (x : ℝ) :
    HasGradientAt (fun y : ℝ => y ^ 2 / 2) x x := by
  apply HasDerivAt.hasGradientAt'
  refine (((hasDerivAt_id' x).fun_pow 2).div_const 2).congr_deriv ?_
  ring

/-- With `c = 3/4`, the first trial fails but one halving attains equality. -/
theorem quadratic_armijo_one_halving {x : ℝ} (hx : x ≠ 0) :
    let f := fun y : ℝ => y ^ 2 / 2
    (∃! n, IsArmijoBacktracking f x (-x) (3 / 4) 1 (1 / 2) n) ∧
      IsArmijoBacktracking f x (-x) (3 / 4) 1 (1 / 2) 1 := by
  intro f
  have hg : gradient f x = x := (lineSearch_quadratic_gradient x).gradient
  have hdir : ⟪gradient f x, -x⟫ < 0 := by
    rw [hg, Real.inner_apply]
    nlinarith [sq_pos_of_ne_zero hx]
  refine ⟨existsUnique_armijoBacktracking (lineSearch_quadratic_gradient x).differentiableAt
    hdir (by norm_num) zero_lt_one (by norm_num) (by norm_num), ?_, ?_⟩
  · change Armijo f x (-x) _ _
    rw [Armijo, hg, Real.inner_apply, smul_eq_mul]
    unfold f
    exact le_of_eq (by ring)
  · intro n hn
    apply Nat.one_le_iff_ne_zero.mpr
    rintro rfl
    change Armijo f x (-x) _ _ at hn
    rw [Armijo, hg, Real.inner_apply, smul_eq_mul] at hn
    unfold f at hn
    nlinarith [sq_pos_of_ne_zero hx]

/-- The accepted half steps on `x²/2` give a nonstationary orbit tending to zero. -/
theorem quadratic_armijo_gradient_limit :
    Tendsto (fun i : ℕ => ‖gradient (fun y : ℝ => y ^ 2 / 2) ((1 / 2 : ℝ) ^ i)‖)
      atTop (𝓝 0) := by
  let f := fun y : ℝ => y ^ 2 / 2
  let x := fun i : ℕ => (1 / 2 : ℝ) ^ i
  have hg : gradient f = id := funext fun y => (lineSearch_quadratic_gradient y).gradient
  have hL : LipschitzWith 1 (gradient f) := hg.symm ▸ LipschitzWith.id
  refine armijoBacktracking_tendsto_norm_gradient (f := f) (x := x) (d := fun i => -x i)
    (n := fun _ => 1) (b := 0) (c := 3 / 4) (t₀ := 1) (β := 1 / 2) (a := 1) (μ := 1)
    (fun y => (lineSearch_quadratic_gradient y).differentiableAt) hL
    (fun y => by unfold f; positivity) (by norm_num) (by norm_num) zero_lt_one (by norm_num)
    zero_lt_one zero_lt_one ?_ ?_ (fun i => (quadratic_armijo_one_halving
      (x := x i) (by unfold x; positivity)).2) ?_
  · intro i
    simp [hg]
  · intro i
    simp [hg]
  · intro i
    simp only [x, pow_succ, smul_eq_mul]
    ring

/-- A positive definite Hessian allows full Newton steps near the minimizer. -/
theorem quadratic_armijo_newton_full :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      IsArmijoBacktracking (fun y : ℝ => y ^ 2 / 2) x (-x) (1 / 4) 1 (1 / 2) 0 := by
  let f := fun y : ℝ => y ^ 2 / 2
  have hg : gradient f = id := funext fun y => (lineSearch_quadratic_gradient y).gradient
  have hA : ∀ᶠ x in 𝓝 (0 : ℝ), HasFDerivAt (gradient f) (ContinuousLinearMap.id ℝ ℝ) x := by
    rw [hg]
    exact .of_forall fun x => hasFDerivAt_id x
  have h := eventually_armijo_newton (f := f) (m := 1) (c := 1 / 4)
    (A := fun _ => ContinuousLinearMap.id ℝ ℝ)
    (.of_forall fun x => (lineSearch_quadratic_gradient x).differentiableAt) hA
    continuousAt_const (by simp [hg]) zero_lt_one (fun d => by simp)
    (by norm_num) (by norm_num)
  exact h.mono fun x hx => isArmijoBacktracking_zero_iff.mpr (hx (-x) (by simp [hg]))

/-- On the real plane `ℂ`, conjugation is the Hessian of `(x² - y²)/2`.
It has both signs. Arbitrarily close to the stationary origin the Newton direction is
an ascent direction and the full step fails even with `c = 1/4`. -/
theorem indefinite_newton_not_armijo :
    let A := Complex.conjCLE.toContinuousLinearMap
    let f := fun z : ℂ => (1 / 2 : ℝ) * ⟪A z, z⟫
    gradient f 0 = 0 ∧ (∀ z, HasFDerivAt (gradient f) A z) ∧
      0 < ⟪A 1, 1⟫ ∧ ⟪A Complex.I, Complex.I⟫ < 0 ∧
      ∀ r > 0, ∃ z ∈ Metric.ball (0 : ℂ) r, A (-z) = -gradient f z ∧
        0 < ⟪gradient f z, -z⟫ ∧ ¬Armijo f z (-z) (1 / 4) 1 := by
  intro A f
  have hg : gradient f = A := by
    funext z
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (Complex.conjCLE.hasFDerivAt.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) z)).const_mul
      (1 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext w
    simp [A, fderivInnerCLM_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
    ring
  refine ⟨by simp [hg], fun z => by rw [hg]; exact A.hasFDerivAt, ?_, ?_, ?_⟩
  · simp [A]
  · simp [A]
  intro r hr
  let z := (r / 2) • Complex.I
  have hz : ‖z‖ = r / 2 := by simp [z, hr.le]
  have hAz : A z = -z := by
    unfold z
    rw [map_smul, show A Complex.I = -Complex.I by simp [A], smul_neg]
  refine ⟨z, by rw [Metric.mem_ball, dist_zero_right, hz]; exact half_lt_self hr,
    by rw [hg, map_neg], ?_, ?_⟩
  · rw [hg, hAz, real_inner_self_eq_norm_sq, norm_neg, hz]
    positivity
  · rw [Armijo, hg, one_smul, add_neg_cancel, hAz]
    simp only [f, map_zero, inner_zero_left, hAz, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, hz]
    nlinarith [sq_pos_of_pos hr]

end Optimlib.Examples

#print axioms Optimlib.Armijo
#print axioms Optimlib.IsArmijoBacktracking
#print axioms Optimlib.isArmijoBacktracking_zero_iff
#print axioms Optimlib.eventually_armijo
#print axioms Optimlib.existsUnique_armijoBacktracking
#print axioms Optimlib.IsArmijoBacktracking.le_step_norm
#print axioms Optimlib.armijoBacktracking_tendsto_norm_gradient
#print axioms Optimlib.armijo_one_of_hessian_le
#print axioms Optimlib.eventually_armijo_newton
#print axioms Optimlib.Examples.quadratic_armijo_one_halving
#print axioms Optimlib.Examples.quadratic_armijo_gradient_limit
#print axioms Optimlib.Examples.quadratic_armijo_newton_full
#print axioms Optimlib.Examples.indefinite_newton_not_armijo
