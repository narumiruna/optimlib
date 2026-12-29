/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Nocedal and Wright, Numerical Optimization (2nd ed., 2006), Chapters 3, 5 and 6

Our two-dimensional example compares linear CG and direct BFGS with exact line
searches. Starting at zero with the identity model, both methods take the same
two steps. We check the strong Wolfe conditions and show that the second BFGS
update recovers the Hessian. This is an example, not a general equivalence.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.NocedalWright2006

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)
local notation "rhs" => vec (1, 1)
local notation "d₁" => vec (3 / 4, -1 / 4)

/-- The Hessian `diag(1,3)`. -/
noncomputable def A : Plane →L[ℝ] Plane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ ℝ ℝ).prod ((3 : ℝ) • WithLp.sndL 2 ℝ ℝ ℝ))

theorem A_apply (x : Plane) : A x = vec (x.fst, 3 * x.snd) := rfl

theorem system_spd : QuasiNewtonSPD A := by
  constructor
  · intro x y
    simp [A_apply, WithLp.prod_inner_apply]
    ring
  · intro x hx
    have h := real_inner_self_pos.mpr hx
    rw [WithLp.prod_inner_apply] at h
    simp [A_apply, WithLp.prod_inner_apply] at h ⊢
    nlinarith [sq_nonneg x.snd]

/-- The objective `x₁²/2 + 3x₂²/2 - x₁ - x₂`. -/
noncomputable def f := quadraticObjective A rhs

theorem gradient_at (x : Plane) : HasGradientAt f (A x - rhs) x :=
  hasGradientAt_quadraticObjective system_spd.symm rhs x

/-- The first displacement, along `(1,1)`. -/
noncomputable def s₀ : Plane := (1 / 2 : ℝ) • rhs

/-- The second displacement, along `(3/4,-1/4)`. -/
noncomputable def s₁ : Plane := (2 / 3 : ℝ) • d₁

/-- The first iterate from the origin. -/
noncomputable def x₁ : Plane := 0 + s₀

/-- The common endpoint. -/
noncomputable def x₂ : Plane := x₁ + s₁

local notation "z" => linearCG A rhs 0

/-- The first exact line search yields `1/2`; the new CG direction is not
parallel to the new residual. -/
theorem cg_first :
    (z 0).d = rhs ∧ (z 1).x = x₁ ∧ (z 1).r = vec (1 / 2, -1 / 2) ∧ (z 1).d = d₁ ∧
    minimizers (fun t : ℝ => f (0 + t • rhs)) Set.univ = {1 / 2} := by
  have hr : (z 0).r ≠ 0 := by
    simp only [cg_zero, map_zero, sub_zero]
    exact fun h => one_ne_zero (congrArg WithLp.fst h)
  have hd : (z 0).d = rhs := by simp [cg_zero]
  have hα : ‖(z 0).r‖ ^ 2 / ⟪(z 0).d, A (z 0).d⟫ = 1 / 2 := by
    norm_num [cg_zero, A_apply, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  obtain ⟨_, hx, hr', hd'⟩ := cg_step system_spd.pos hr
  rw [hα, hd] at hx hr'
  have hres : (z 1).r = vec (1 / 2, -1 / 2) := by
    rw [hr']
    apply WithLp.ofLp_injective 2
    norm_num [cg_zero, A_apply]
  refine ⟨hd, hx, hres, ?_, ?_⟩
  · rw [hd', hres, hd, cg_zero]
    apply WithLp.ofLp_injective 2
    norm_num [WithLp.prod_norm_sq_eq_of_L2]
  · have h := cg_exact_line_search system_spd.symm system_spd.pos hr
    rw [hα, hd] at h
    exact h

/-- The second exact step is `2/3` and leads to the unique global minimizer. -/
theorem cg_second :
    (z 2).x = x₂ ∧ x₂ = vec (1, 1 / 3) ∧
    minimizers (fun t : ℝ => f (x₁ + t • d₁)) Set.univ = {2 / 3} ∧
    minimizers f Set.univ = {x₂} := by
  obtain ⟨_, hx, hres, hd, _⟩ := cg_first
  have hr : (z 1).r ≠ 0 := by
    rw [hres]
    intro h
    have he := congrArg WithLp.fst h
    norm_num at he
  have hα : ‖(z 1).r‖ ^ 2 / ⟪(z 1).d, A (z 1).d⟫ = 2 / 3 := by
    rw [hres, hd]
    norm_num [A_apply, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  have hx' := (cg_step system_spd.pos hr).2.1
  rw [hα, hx, hd] at hx'
  refine ⟨hx', ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    norm_num [x₂, x₁, s₀, s₁]
  · have h := cg_exact_line_search system_spd.symm system_spd.pos hr
    rw [hα, hx, hd] at h
    exact h
  · have h := (cg_terminates rhs 0 system_spd.symm system_spd.pos).2.2
    have hdim : Module.finrank ℝ Plane = 2 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    rw [hdim, hx'] at h
    exact h

/-- The exact searches also pass both strong Wolfe tests with `c₁ = 1/4` and
`c₂ = 1/2`. The directional derivative at each endpoint vanishes. -/
theorem strong_wolfe :
    StrongWolfe f 0 rhs (1 / 4) (1 / 2) (1 / 2) ∧
    StrongWolfe f x₁ d₁ (1 / 4) (1 / 2) (2 / 3) := by
  have hd (x : Plane) := (gradient_at x).differentiableAt
  have hg (x : Plane) := (gradient_at x).gradient
  constructor
  · refine ⟨by norm_num, hd _, hd _, ?_, ?_⟩
    · rw [Armijo, hg]
      norm_num [f, quadraticObjective, A_apply, WithLp.prod_inner_apply]
    · rw [hg, hg]
      norm_num [A_apply, WithLp.prod_inner_apply]
  · refine ⟨by norm_num, hd _, hd _, ?_, ?_⟩
    · rw [Armijo, hg]
      norm_num [x₁, s₀, f, quadraticObjective, A_apply, WithLp.prod_inner_apply]
    · rw [hg, hg]
      norm_num [x₁, s₀, A_apply, WithLp.prod_inner_apply]

local notation "B₀" => ContinuousLinearMap.id ℝ Plane

/-- Direct BFGS update from the identity at the first displacement. -/
noncomputable def B₁ := bfgs B₀ s₀ (gradient f x₁ - gradient f 0)

/-- Second update using the gradient difference from `x₁` to `x₂`. -/
noncomputable def B₂ := bfgs B₁ s₁ (gradient f x₂ - gradient f x₁)

private theorem first_update :
    B₁ s₀ = A s₀ ∧ QuasiNewtonSPD B₁ ∧
    (∀ d, B₁ d = -gradient f x₁ ↔ d = d₁) ∧ ⟪gradient f x₁, d₁⟫ < 0 := by
  have hI : QuasiNewtonSPD B₀ := ⟨fun _ _ => rfl, fun _ hx => real_inner_self_pos.mpr hx⟩
  have hw := strong_wolfe.1
  have hdir : ⟪gradient f 0, rhs⟫ < 0 := by
    rw [(gradient_at 0).gradient]
    norm_num [WithLp.prod_inner_apply]
  obtain ⟨_, hsec, hspd, huniq, hdesc⟩ := bfgs_of_wolfe hI hw.start.hasGradientAt
    hw.finish.hasGradientAt hw.pos hdir (by norm_num) (by norm_num) hw.wolfe.curvature
  have hsolve : B₁ d₁ = -gradient f x₁ := by
    rw [B₁, bfgs_apply, (gradient_at x₁).gradient, (gradient_at 0).gradient]
    apply WithLp.ofLp_injective 2
    norm_num [x₁, s₀, A_apply, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  have hne : gradient f x₁ ≠ 0 := by
    intro h
    rw [(gradient_at x₁).gradient] at h
    have he := congrArg WithLp.fst h
    norm_num [x₁, s₀, A_apply] at he
  refine ⟨?_, hspd, fun d => ⟨fun h => huniq.unique h hsolve, fun h => h ▸ hsolve⟩,
    hdesc hne _ hsolve⟩
  change B₁ s₀ = gradient f x₁ - gradient f 0 at hsec
  rw [hsec, (gradient_at x₁).gradient, (gradient_at 0).gradient, x₁, zero_add, map_zero]
  abel

/-- Both CG directions are the unique solutions of the corresponding BFGS
systems, starting with `B₀ = I`. -/
theorem shared_directions :
    (z 0).d = rhs ∧ (z 1).d = d₁ ∧
    (∀ d, B₀ d = -gradient f 0 ↔ d = (z 0).d) ∧
    (∀ d, B₁ d = -gradient f x₁ ↔ d = (z 1).d) := by
  obtain ⟨hd₀, _, _, hd₁, _⟩ := cg_first
  refine ⟨hd₀, hd₁, ?_, ?_⟩
  · simp [hd₀, (gradient_at 0).gradient]
  · rw [hd₁]
    exact first_update.2.2.1

/-- Conjugacy preserves the first secant through the second BFGS update. -/
theorem both_secants : B₂ s₀ = A s₀ ∧ B₂ s₁ = A s₁ := by
  obtain ⟨hsec, hspd, _, hdir⟩ := first_update
  have hw := strong_wolfe.2
  obtain ⟨hy, hsec', _⟩ := bfgs_of_wolfe hspd hw.start.hasGradientAt hw.finish.hasGradientAt
    hw.pos hdir (by norm_num) (by norm_num) hw.wolfe.curvature
  have hdiff : gradient f x₂ - gradient f x₁ = A s₁ := by
    rw [(gradient_at x₂).gradient, (gradient_at x₁).gradient, x₂, map_add]
    abel
  have hconj : ⟪s₁, A s₀⟫ = 0 := by
    have he := (cg_orthogonality rhs 0 system_spd.symm system_spd.pos 1).2.2 0 (by decide)
    rw [shared_directions.1, shared_directions.2.1] at he
    rw [s₁, s₀, map_smul, real_inner_smul_left, real_inner_smul_right, he, mul_zero, mul_zero]
  change 0 < ⟪s₁, gradient f x₂ - gradient f x₁⟫ at hy
  change B₂ s₁ = gradient f x₂ - gradient f x₁ at hsec'
  refine ⟨?_, hsec'.trans hdiff⟩
  have hden := bfgs_denom_pos hspd hy
  rw [B₂, bfgs_apply, hspd.symm s₁ s₀, hsec, hconj, hdiff, system_spd.symm s₁ s₀, hconj]
  rw [hdiff] at hy
  rw [(div_eq_iff hden.ne').mpr (zero_mul _).symm,
    (div_eq_iff hy.ne').mpr (zero_mul _).symm, zero_smul, zero_smul, sub_zero, add_zero]

/-- The displacements span the plane. Thus the two secants determine the
entire Hessian, not just its action on the final direction. -/
theorem hessian_recovered : B₂ = A := by
  apply ContinuousLinearMap.ext
  intro u
  have he : u = ((u.fst + 3 * u.snd) / 2) • s₀ + (3 * (u.fst - u.snd) / 2) • s₁ := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> norm_num [s₀, s₁] <;> ring
  rw [he, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    both_secants.1, both_secants.2]

end Optimlib.NocedalWright2006

#print axioms Optimlib.NocedalWright2006.A
#print axioms Optimlib.NocedalWright2006.A_apply
#print axioms Optimlib.NocedalWright2006.system_spd
#print axioms Optimlib.NocedalWright2006.f
#print axioms Optimlib.NocedalWright2006.gradient_at
#print axioms Optimlib.NocedalWright2006.s₀
#print axioms Optimlib.NocedalWright2006.s₁
#print axioms Optimlib.NocedalWright2006.x₁
#print axioms Optimlib.NocedalWright2006.x₂
#print axioms Optimlib.NocedalWright2006.cg_first
#print axioms Optimlib.NocedalWright2006.cg_second
#print axioms Optimlib.NocedalWright2006.strong_wolfe
#print axioms Optimlib.NocedalWright2006.B₁
#print axioms Optimlib.NocedalWright2006.B₂
#print axioms Optimlib.NocedalWright2006.first_update
#print axioms Optimlib.NocedalWright2006.shared_directions
#print axioms Optimlib.NocedalWright2006.both_secants
#print axioms Optimlib.NocedalWright2006.hessian_recovered
