/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib.Examples.InexactNewton

/-- The scalar equation `x² - 1 = 0` has a nonconstant Jacobian. -/
theorem square_derivative (x : ℝ) :
    HasFDerivAt (fun z : ℝ => z ^ 2 - 1) ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := by
  have hd : HasDerivAt (fun z : ℝ => z ^ 2 - 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const 1
  exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y => mul_comm y (2 * x))

/-- The Jacobian is invertible on the positive half-line. -/
theorem square_invertible {x : ℝ} (hx : 0 < x) :
    (fderiv ℝ (fun z : ℝ => z ^ 2 - 1) x).IsInvertible := by
  apply isInvertible_of_inner_pos
  intro u hu
  rw [(square_derivative x).fderiv]
  change 0 < ⟪(2 * x) • u, u⟫
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  positivity

/-- Zero forcing at `2` gives exactly the Newton point `5/4`, not yet a root. -/
theorem zero_forcing_exact :
    let f := fun z : ℝ => z ^ 2 - 1
    IsInexactNewtonStep f 2 (5 / 4) 0 ∧ newtonStep f 2 = 5 / 4 ∧ f (5 / 4) ≠ 0 := by
  intro f
  have hi := square_invertible (x := 2) (by norm_num)
  have he : newtonStep f 2 = 5 / 4 := by
    apply (newtonStep_eq_iff hi).mpr
    rw [(square_derivative 2).fderiv]
    change 2 * (2 : ℝ) * (5 / 4 - 2) = -(2 ^ 2 - 1)
    norm_num
  exact ⟨(isInexactNewtonStep_zero_iff (square_derivative 2).differentiableAt hi).mpr he,
    he, by norm_num [f]⟩

/-- At the positive root, local quadratic convergence follows from the
residual stopping rule alone. No uniform forcing cap is assumed here. -/
theorem square_local_quadratic :
    let f := fun z : ℝ => z ^ 2 - 1
    ∃ ρ > 0, ∃ D > 0, ∀ (u η : ℕ → ℝ), u 0 ∈ closedBall (1 : ℝ) ρ →
      (∀ k, IsInexactNewtonStep f (u k) (u (k + 1)) (η k)) → (∀ k, η k ≤ ‖f (u k)‖) →
      (∀ k, u k ∈ closedBall 1 ρ) ∧ Tendsto u atTop (𝓝 1) ∧
        ∀ k, dist (u (k + 1)) 1 ≤ D * dist (u k) 1 ^ 2 := by
  intro f
  have hL : LipschitzWith 2 (fderiv ℝ f) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [(square_derivative x).fderiv, (square_derivative y).fderiv, dist_eq_norm, ← sub_smul,
      ← mul_sub, norm_smul, ContinuousLinearMap.norm_id, norm_mul, dist_eq_norm]
    norm_num
  obtain ⟨r, M, K, ηmax, h⟩ := exists_inexactNewtonBall (s := univ) univ_mem
    (by norm_num [f] : f 1 = 0) (square_invertible zero_lt_one)
    (fun x _ => (square_derivative x).differentiableAt) hL.lipschitzOnWith
  obtain ⟨ρ, hρ, hq⟩ := h.exists_quadratic_radius (C := 1) zero_le_one
  refine ⟨ρ, hρ, M * (2 + K ^ 2), ?_, ?_⟩
  · have := h.inverseBound_pos
    positivity
  · intro u η hu hs hη
    simpa using hq u η hu hs (by simpa using hη)

/-- The linear residual for the identity is exactly the next point. -/
theorem identity_step_iff {x y η : ℝ} (hη : 0 ≤ η) :
    IsInexactNewtonStep id x y η ↔ ‖y‖ ≤ η * ‖x‖ := by
  constructor
  · intro h
    simpa [fderiv_id] using h.residual_le
  · intro h
    exact ⟨differentiableAt_id, hη, by simpa [fderiv_id] using h⟩

/-- Unit forcing allows zero steps forever at the nonroot `1`. -/
theorem unit_forcing_stalls :
    let u := fun _ : ℕ => (1 : ℝ)
    id (u 0) ≠ 0 ∧ (∀ k, IsInexactNewtonStep id (u k) (u (k + 1)) 1) ∧
      ¬ Tendsto u atTop (𝓝 0) := by
  intro u
  refine ⟨one_ne_zero, fun k => (identity_step_iff zero_le_one).mpr (by simp [u]), ?_⟩
  exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- A sharp choice of bounds for the identity permits forcing up to `1/2`. -/
theorem identity_ball : InexactNewtonBall (id : ℝ → ℝ) 0 0 1 1 1 (1 / 2) := by
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, rfl,
    fun _ _ => differentiableAt_id, ?_, ?_, ?_, ?_⟩
  · rw [show fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ from
      funext fun _ => fderiv_id]
    exact (LipschitzWith.const _).lipschitzOnWith
  · intro x _
    rw [fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  · intro x _
    rw [fderiv_id, ContinuousLinearMap.inverse_id, ContinuousLinearMap.norm_id]
  · intro x _
    rw [fderiv_id, ContinuousLinearMap.norm_id]

/-- Starting at a root forces the next error to be zero, even without a cap. -/
theorem root_is_fixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p y : E} {L : ℝ≥0}
    {r M K ηmax η : ℝ} (h : InexactNewtonBall f p L r M K ηmax)
    (hs : IsInexactNewtonStep f p y η) : y = p := by
  have hd := h.error (mem_closedBall_self h.radius_pos.le) hs
  rw [dist_self, mul_zero] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

/-- Fixed forcing `1/2` permits steps `-x/2` at every index. Their exact
linear rate excludes the superlinear estimate, even with constant Jacobian. -/
theorem fixed_forcing_not_superlinear :
    let u := fun k : ℕ => (1 / 2 : ℝ) ^ k
    (∀ k, IsInexactNewtonStep id (u k) (u (k + 1)) (1 / 2) ∧
      u (k + 1) - u k = -u k / 2 ∧ dist (u (k + 1)) 0 = 1 / 2 * dist (u k) 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      ¬ (∀ ε > 0, ∀ᶠ k in atTop, dist (u (k + 1)) 0 ≤ ε * dist (u k) 0) := by
  intro u
  have hpos (k : ℕ) : 0 < u k := by unfold u; positivity
  have hd (k : ℕ) : dist (u (k + 1)) 0 = 1 / 2 * dist (u k) 0 := by
    rw [dist_zero_right, dist_zero_right, Real.norm_of_nonneg (hpos _).le,
      Real.norm_of_nonneg (hpos _).le]
    exact (pow_succ _ _).trans (mul_comm _ _)
  have hs (k : ℕ) : IsInexactNewtonStep id (u k) (u (k + 1)) (1 / 2) :=
    (identity_step_iff (by norm_num)).mpr (by simpa only [dist_zero_right] using (hd k).le)
  refine ⟨fun k => ⟨hs k, ?_, hd k⟩, identity_ball.tendsto (u := u) (η := fun _ => 1 / 2)
    (by norm_num [u, mem_closedBall]) hs (fun _ => le_rfl), ?_⟩
  · simp only [u, pow_succ]
    ring
  · intro h
    obtain ⟨k, hk⟩ := (h (1 / 4) (by norm_num)).exists
    rw [hd] at hk
    linarith only [hk, dist_pos.mpr (hpos k).ne']

/-- Forcing equal to the residual gives nonzero errors `2^(-2^k)`. The
public rate estimates give both superlinear and quadratic convergence. -/
theorem residual_forcing_quadratic :
    let u := fun k : ℕ => (1 / 2 : ℝ) ^ (2 ^ k)
    (∀ k, 0 < u k ∧ IsInexactNewtonStep id (u k) (u (k + 1)) (u k) ∧
      dist (u (k + 1)) 0 ≤ dist (u k) 0 ^ 2) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, dist (u (k + 1)) 0 ≤ ε * dist (u k) 0 := by
  intro u
  have hpos (k : ℕ) : 0 < u k := by unfold u; positivity
  have hcap (k : ℕ) : u k ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero k (by norm_num))
  have hnext (k : ℕ) : u (k + 1) = u k ^ 2 := by simp only [u, pow_succ 2 k, pow_mul]
  have hs (k : ℕ) : IsInexactNewtonStep id (u k) (u (k + 1)) (u k) := by
    apply (identity_step_iff (hpos _).le).mpr
    rw [Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le, hnext, sq]
  have h₀ : u 0 ∈ closedBall (0 : ℝ) 1 := by norm_num [u, mem_closedBall]
  have ht := identity_ball.tendsto h₀ hs hcap
  have hC (k : ℕ) : u k ≤ 1 * ‖id (u k)‖ := by simp [Real.norm_of_nonneg (hpos k).le]
  refine ⟨fun k => ⟨hpos k, hs k, ?_⟩, ht, identity_ball.superlinear h₀ hs hcap ht⟩
  simpa using identity_ball.quadratic h₀ hs hcap zero_le_one hC k

end Optimlib.Examples.InexactNewton

#print axioms Optimlib.IsInexactNewtonStep
#print axioms Optimlib.isInexactNewtonStep_zero_iff
#print axioms Optimlib.IsInexactNewtonStep.dist_newtonStep_le
#print axioms Optimlib.inexactNewton_error
#print axioms Optimlib.InexactNewtonBall
#print axioms Optimlib.exists_inexactNewtonBall
#print axioms Optimlib.InexactNewtonBall.error
#print axioms Optimlib.InexactNewtonBall.dist_le
#print axioms Optimlib.InexactNewtonBall.residual_le
#print axioms Optimlib.InexactNewtonBall.mem
#print axioms Optimlib.InexactNewtonBall.tendsto
#print axioms Optimlib.InexactNewtonBall.superlinear
#print axioms Optimlib.InexactNewtonBall.quadratic
#print axioms Optimlib.InexactNewtonBall.exists_quadratic_radius
#print axioms Optimlib.Examples.InexactNewton.square_derivative
#print axioms Optimlib.Examples.InexactNewton.square_invertible
#print axioms Optimlib.Examples.InexactNewton.zero_forcing_exact
#print axioms Optimlib.Examples.InexactNewton.square_local_quadratic
#print axioms Optimlib.Examples.InexactNewton.identity_step_iff
#print axioms Optimlib.Examples.InexactNewton.unit_forcing_stalls
#print axioms Optimlib.Examples.InexactNewton.identity_ball
#print axioms Optimlib.Examples.InexactNewton.root_is_fixed
#print axioms Optimlib.Examples.InexactNewton.fixed_forcing_not_superlinear
#print axioms Optimlib.Examples.InexactNewton.residual_forcing_quadratic
