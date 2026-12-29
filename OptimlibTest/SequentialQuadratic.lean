/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # SQP certificates, nonlinear full steps and local convergence -/

set_option autoImplicit false

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.SequentialQuadratic

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)

/-- Minimize `x₁ + x₂` with `x₁ ≥ 0` and `x₂ = 1`. The active inequality has
multiplier `1`, the equality has multiplier `-1`, and the model Hessian is zero. -/
theorem mixed_zero_step :
    let a := vec (-1, 0)
    let b := vec (0, 1)
    let f := fun x : Plane => ⟪b - a, x⟫
    let g := fun _ : Unit => fun x : Plane => ⟪a, x⟫
    let h := fun _ : Unit => fun x : Plane => ⟪b, x⟫ - 1
    let S := qpFeasible (fun _ => a) (fun i => -g i b) (fun _ => b) (fun j => -h j b)
    NLP.KKT f g h b 1 (-1) ∧
      QPCertificate 0 (-(b - a)) (fun _ => a) (fun i => -g i b) (fun _ => b)
        (fun j => -h j b) 0 1 (-1) ∧
      0 ∈ minimizers (quadraticObjective 0 (-(b - a))) S ∧ vec (1, 0) ∈ S := by
  intro a b f g h S
  have hf : HasGradientAt f (b - a) b := (innerSL ℝ (b - a)).hasFDerivAt
  have hg (i : Unit) : HasGradientAt (g i) a b := (innerSL ℝ a).hasFDerivAt
  have hh (j : Unit) : HasGradientAt (h j) b b := (innerSL ℝ b).hasFDerivAt.sub_const 1
  have hk : NLP.KKT f g h b 1 (-1) := by
    constructor
    · simp [NLP.feasibleSet, g, h, a, b, WithLp.prod_inner_apply]
    · simp
    · simp [g, a, b, WithLp.prod_inner_apply]
    · simp [hf.gradient, fun i => (hg i).gradient, fun j => (hh j).gradient]
  refine ⟨hk, (sqp_zero_iff_kkt 0 hf hg hh).mpr hk,
    sqp_zero_mem_minimizers hf hg hh hk (by simp) (by simp), ?_⟩
  simp [S, mem_qpFeasible_iff, g, h, a, b, WithLp.prod_inner_apply]

private noncomputable def cost (x : ℝ) : ℝ := x ^ 2 / 2

private theorem cost_gradient (x : ℝ) : HasGradientAt cost x x := by
  unfold cost
  simpa using ((hasDerivAt_pow 2 x).div_const 2).hasGradientAt'

/-- At the unconstrained minimum of `x²/2`, `B = -1` gives a valid zero-step
certificate, but displacement `1` strictly improves this concave model. -/
theorem negative_model :
    let B := -ContinuousLinearMap.id ℝ ℝ
    let a : Empty → ℝ := 0
    NLP.KKT cost (0 : Empty → ℝ → ℝ) (0 : Empty → ℝ → ℝ) 0 0 0 ∧
      QPCertificate B 0 a 0 a 0 0 0 0 ∧
      0 ∉ minimizers (quadraticObjective B 0) (qpFeasible a 0 a 0) := by
  intro B a
  have hk : NLP.KKT cost (0 : Empty → ℝ → ℝ) (0 : Empty → ℝ → ℝ) 0 0 0 := by
    constructor <;> simp [NLP.feasibleSet, (cost_gradient 0).gradient]
  have hd : ∀ i, HasGradientAt ((0 : Empty → ℝ → ℝ) i) (a i) 0 := fun i => nomatch i
  refine ⟨hk, ?_, fun h => ?_⟩
  · simpa [Pi.zero_def] using (sqp_zero_iff_kkt B (cost_gradient 0) hd hd).mpr hk
  · have hle := h.2 (show (1 : ℝ) ∈ qpFeasible a 0 a 0 by simp [mem_qpFeasible_iff])
    norm_num [quadraticObjective, B, Real.inner_apply] at hle

private noncomputable def constraint (x : ℝ) : ℝ := x ^ 2 - 1

private theorem constraint_deriv (x : ℝ) : HasDerivAt constraint (2 * x) x := by
  unfold constraint
  simpa using (hasDerivAt_pow 2 x).sub_const 1

private theorem constraint_map (x u : ℝ) : fderiv ℝ constraint x u = 2 * x * u := by
  rw [(constraint_deriv x).hasFDerivAt.fderiv]
  exact mul_comm _ _

private theorem constraint_adjoint (x w : ℝ) :
    (fderiv ℝ constraint x).adjoint w = 2 * x * w := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, constraint_map, Real.inner_apply, Real.inner_apply]
  ring

/-- Stacking the equality as a single row gives the same KKT root `(1,-1/2)`. -/
theorem stacked_root :
    sqpResidual cost (fun x => WithLp.toLp 2 fun _ : Unit => constraint x)
      (1, WithLp.toLp 2 fun _ : Unit => -1 / 2) = 0 := by
  have hh (j : Unit) : HasGradientAt ((fun _ : Unit => constraint) j) (2 * 1) 1 :=
    (constraint_deriv 1).hasGradientAt'
  rw [sqpResidual_rows (cost_gradient 1) hh]
  refine Prod.ext (by norm_num) ?_
  apply PiLp.ext
  intro j
  norm_num [constraint]

/-- The curvature of `x²/2 + w(x²-1)` is `1 + 2w`, not the objective curvature. -/
theorem exact_hessian (x w u : ℝ) : sqpHessian cost constraint (x, w) u = (1 + 2 * w) * u := by
  have hg : gradient (sqpLagrangian cost constraint w) = fun t => (1 + 2 * w) * t := by
    funext t
    rw [gradient_sqpLagrangian (cost_gradient t).differentiableAt
      (constraint_deriv t).differentiableAt, (cost_gradient t).gradient, constraint_adjoint]
    ring
  rw [sqpHessian, hg, ((hasDerivAt_id' x).const_mul (1 + 2 * w)).hasFDerivAt.fderiv]
  simp [mul_comm]

/-- The full step from `(2,0)` solves the linearized QP but does not restore
nonlinear feasibility: the new equality residual is `9/16`. -/
theorem nonlinear_full_step :
    let z : ℝ × ℝ := (2, 0)
    let y := newtonStep (sqpResidual cost constraint) z
    SQPStep cost constraint z y ∧ y.1 - z.1 = -3 / 4 ∧ y.2 = -5 / 16 ∧
      minimizers (quadraticObjective (sqpHessian cost constraint z) (-gradient cost z.1))
        {d | fderiv ℝ constraint z.1 d = -constraint z.1} = {-3 / 4} ∧
      (sqpResidual cost constraint y).2 = 9 / 16 ∧ constraint y.1 ≠ 0 := by
  intro z y
  have hf : ContDiffAt ℝ 2 cost z.1 := by unfold cost; fun_prop
  have hh : ContDiffAt ℝ 2 constraint z.1 := by unfold constraint; fun_prop
  have hA : Function.Surjective (fderiv ℝ constraint z.1) := by
    intro v
    exact ⟨v / 4, by rw [constraint_map]; dsimp [z]; ring⟩
  have hpos : ∀ u, fderiv ℝ constraint z.1 u = 0 → u ≠ 0 →
      0 < ⟪sqpHessian cost constraint z u, u⟫ := by
    intro u _ hu
    simpa [z, exact_hessian, Real.inner_apply, sq] using sq_pos_of_ne_zero hu
  have hstep : SQPStep cost constraint z (5 / 4, -5 / 16) := by
    constructor
    · norm_num [z, exact_hessian, constraint_adjoint, (cost_gradient 2).gradient]
    · rw [constraint_map]
      norm_num [z, constraint]
  have hy : y = (5 / 4, -5 / 16) := (sqp_eq_newton hf hh hA hpos).mp hstep
  rw [hy, hstep.minimizers hf hh hpos]
  exact ⟨hstep, by norm_num [z], rfl, by norm_num [z], by norm_num [sqpResidual, constraint],
    by norm_num [constraint]⟩

/-- At zero the same equality has zero derivative and nonzero residual. Its
linearization is inconsistent, so no SQP update exists. -/
theorem inconsistent_linearization :
    ¬ Function.Surjective (fderiv ℝ constraint 0) ∧
      ¬ ∃ y, SQPStep cost constraint (0, 0) y := by
  constructor
  · intro hs
    obtain ⟨d, hd⟩ := hs 1
    rw [constraint_map] at hd
    norm_num at hd
  · rintro ⟨y, hy⟩
    have h := hy.feasible
    rw [constraint_map] at h
    norm_num [constraint] at h

/-- The Hessian vanishes at the root, but the constraint derivative is bijective.
The full SQP orbit still converges quadratically for all sufficiently close starts. -/
theorem nonlinear_root_convergence :
    let p : ℝ × ℝ := (1, -1 / 2)
    sqpHessian cost constraint p = 0 ∧
      ∃ r > 0, ∃ C : ℝ, ∀ z ∈ closedBall p r,
        let u := fun k => (newtonStep (sqpResidual cost constraint))^[k] z
        (∀ k, SQPStep cost constraint (u k) (u (k + 1)) ∧
          dist (u (k + 1)) p ≤ C * dist (u k) p ^ 2) ∧ Tendsto u atTop (𝓝 p) := by
  intro p
  have hf : ContDiffAt ℝ 2 cost p.1 := by unfold cost; fun_prop
  have hh : ContDiffAt ℝ 2 constraint p.1 := by unfold constraint; fun_prop
  have he : sqpResidual cost constraint = fun z =>
      (z.1 + 2 * z.1 * z.2, z.1 ^ 2 - 1) := by
    funext z
    rw [sqpResidual, (cost_gradient z.1).gradient, constraint_adjoint]
    rfl
  have hp : sqpResidual cost constraint p = 0 := by rw [he]; norm_num [p, Prod.ext_iff]
  have hA : Function.Surjective (fderiv ℝ constraint p.1) := by
    intro v
    exact ⟨v / 2, by rw [constraint_map]; dsimp [p]; ring⟩
  have hpos : ∀ u, fderiv ℝ constraint p.1 u = 0 → u ≠ 0 →
      0 < ⟪sqpHessian cost constraint p u, u⟫ := by
    intro u hu hn
    rw [constraint_map] at hu
    norm_num [p, hn] at hu
  have hR : ContDiffAt ℝ 2 (sqpResidual cost constraint) p := by rw [he]; fun_prop
  obtain ⟨L, s, hs, hL⟩ := (hR.fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
  obtain ⟨r, hr, C, hu⟩ := exists_sqp_convergence hf hh hp hA hpos hs hL
  refine ⟨?_, r, hr, C, fun z hz => ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    norm_num [p, exact_hessian]
  · obtain ⟨hstep, ht⟩ := hu z hz
    exact ⟨fun k => ⟨(hstep k).2.1, (hstep k).2.2.2.2⟩, ht⟩

end Optimlib.Examples.SequentialQuadratic

#print axioms Optimlib.sqp_zero_iff_kkt
#print axioms Optimlib.sqp_zero_mem_minimizers
#print axioms Optimlib.sqpLagrangian
#print axioms Optimlib.sqpHessian
#print axioms Optimlib.sqpResidual
#print axioms Optimlib.hasFDerivAt_sqpRows
#print axioms Optimlib.sqpResidual_rows
#print axioms Optimlib.gradient_sqpLagrangian
#print axioms Optimlib.sqpHessian_symmetric
#print axioms Optimlib.hasFDerivAt_sqpResidual
#print axioms Optimlib.SQPStep
#print axioms Optimlib.SQPStep.minimizers
#print axioms Optimlib.sqp_eq_newton
#print axioms Optimlib.existsUnique_sqp
#print axioms Optimlib.exists_sqp_convergence
#print axioms Optimlib.Examples.SequentialQuadratic.mixed_zero_step
#print axioms Optimlib.Examples.SequentialQuadratic.cost
#print axioms Optimlib.Examples.SequentialQuadratic.cost_gradient
#print axioms Optimlib.Examples.SequentialQuadratic.negative_model
#print axioms Optimlib.Examples.SequentialQuadratic.constraint
#print axioms Optimlib.Examples.SequentialQuadratic.constraint_deriv
#print axioms Optimlib.Examples.SequentialQuadratic.constraint_map
#print axioms Optimlib.Examples.SequentialQuadratic.constraint_adjoint
#print axioms Optimlib.Examples.SequentialQuadratic.stacked_root
#print axioms Optimlib.Examples.SequentialQuadratic.exact_hessian
#print axioms Optimlib.Examples.SequentialQuadratic.nonlinear_full_step
#print axioms Optimlib.Examples.SequentialQuadratic.inconsistent_linearization
#print axioms Optimlib.Examples.SequentialQuadratic.nonlinear_root_convergence
