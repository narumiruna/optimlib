/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Wolfe steps, summable projections and vanishing angles
-/

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.WolfeSteps

theorem halfSquare_gradient (x : ℝ) : HasGradientAt (fun u : ℝ => u ^ 2 / 2) x x := by
  apply HasDerivAt.hasGradientAt'
  refine (((hasDerivAt_id' x).fun_pow 2).div_const 2).congr_deriv ?_
  ring

/-- At a positive point on the parabola, a strong Wolfe step along `-1` exists,
and weak curvature already forces it to reach at least halfway to zero. -/
theorem strong_step_at_least_half {x : ℝ} (hx : 0 < x) :
    ∃ t, StrongWolfe (fun u : ℝ => u ^ 2 / 2) x (-1) (1 / 4) (1 / 2) t ∧ x / 2 ≤ t := by
  let f := fun u : ℝ => u ^ 2 / 2
  have hg : gradient f = id := funext fun u => (halfSquare_gradient u).gradient
  have hdir : ⟪gradient f x, -1⟫ < 0 := by simp [hg, hx]
  obtain ⟨t, hw⟩ := exists_strongWolfe (b := 0) (c₁ := 1 / 4) (c₂ := 1 / 2)
    (fun _ _ => (halfSquare_gradient _).differentiableAt) (fun _ _ => by positivity)
    hdir (by norm_num) (by norm_num) (by norm_num)
  have hL : LipschitzWith 1 (gradient f) := hg.symm ▸ LipschitzWith.id
  have ht := hw.wolfe.step_lower_bound hL zero_lt_one hdir
  refine ⟨t, hw, ?_⟩
  norm_num [(halfSquare_gradient x).gradient, Real.inner_apply] at ht
  linarith only [ht]

/-- The exact minimizer passes strong Wolfe. A quarter step passes only Armijo. -/
theorem unit_and_quarter_steps :
    let f := fun u : ℝ => u ^ 2 / 2
    StrongWolfe f 1 (-1) (1 / 4) (1 / 2) 1 ∧
      Armijo f 1 (-1) (1 / 4) (1 / 4) ∧ ¬ Wolfe f 1 (-1) (1 / 4) (1 / 2) (1 / 4) := by
  intro f
  have hg : gradient f = id := funext fun u => (halfSquare_gradient u).gradient
  refine ⟨⟨zero_lt_one, (halfSquare_gradient _).differentiableAt,
    (halfSquare_gradient _).differentiableAt, ?_, ?_⟩, ?_, fun hw => ?_⟩
  · rw [Armijo, hg]
    norm_num [f, Real.inner_apply]
  · norm_num [hg, Real.inner_apply]
  · rw [Armijo, hg]
    norm_num [f, Real.inner_apply]
  · have hc := hw.curvature
    norm_num [hg, Real.inner_apply] at hc

/-- Every positive step passes Armijo on the unbounded decreasing affine ray,
but none can satisfy weak curvature. -/
theorem decreasing_ray_no_wolfe :
    let f := fun u : ℝ => -u
    (¬ ∃ b, ∀ t : ℝ, 0 ≤ t → b ≤ f (0 + t • 1)) ∧
      (∀ t > 0, Armijo f 0 1 (1 / 4) t) ∧ ¬ ∃ t, Wolfe f 0 1 (1 / 4) (1 / 2) t := by
  intro f
  have hg : gradient f = fun _ => -1 :=
    funext fun u => (hasDerivAt_neg u).hasGradientAt'.gradient
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have h := hb (|b| + 1) (by positivity)
    simp [f] at h
    linarith [neg_le_abs b]
  · intro t ht
    rw [Armijo, hg]
    simp [f]
    linarith
  · rintro ⟨t, hw⟩
    have hc := hw.curvature
    norm_num [hg, Real.inner_apply] at hc

/-- Half steps for the negative gradient on `u²/2` attain the curvature threshold
and give the prefix bound `4`, summability and convergence of gradient norms. -/
theorem half_step_trajectory :
    let f := fun u : ℝ => u ^ 2 / 2
    let x := fun i : ℕ => (1 / 2 : ℝ) ^ i
    let d := fun i => -x i
    (∀ i, StrongWolfe f (x i) (d i) (1 / 4) (1 / 2) (1 / 2)) ∧
      (∀ k, ∑ i ∈ Finset.range k, ⟪gradient f (x i), d i⟫ ^ 2 / ‖d i‖ ^ 2 ≤ 4) ∧
      (Summable fun i => ⟪gradient f (x i), d i⟫ ^ 2 / ‖d i‖ ^ 2) ∧
      Tendsto (fun i => ‖gradient f (x i)‖) atTop (𝓝 0) := by
  intro f x d
  have hg : gradient f = id := funext fun u => (halfSquare_gradient u).gradient
  have hL : LipschitzWith 1 (gradient f) := hg.symm ▸ LipschitzWith.id
  have hb (i : ℕ) : 0 ≤ f (x i) := by unfold f; positivity
  have hdir (i : ℕ) : ⟪gradient f (x i), d i⟫ < 0 := by
    rw [hg, Real.inner_apply]
    change x i * -x i < 0
    have hx : 0 < x i := by unfold x; positivity
    exact mul_neg_of_pos_of_neg hx (neg_neg_of_pos hx)
  have hw (i : ℕ) : StrongWolfe f (x i) (d i) (1 / 4) (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, (halfSquare_gradient _).differentiableAt,
      (halfSquare_gradient _).differentiableAt, ?_, ?_⟩
    · rw [Armijo, hg, Real.inner_apply, smul_eq_mul]
      simp only [f, d, id_eq]
      linarith only [sq_nonneg (x i)]
    · rw [hg, Real.inner_apply, Real.inner_apply, smul_eq_mul, abs_le]
      simp only [d, id_eq]
      constructor <;> linarith only [sq_nonneg (x i)]
  have hstep (i : ℕ) : x (i + 1) = x i + (1 / 2 : ℝ) • d i := by
    simp only [d, x, pow_succ, smul_eq_mul]
    ring
  have hs := zoutendijk_summable hL zero_lt_one hb (by norm_num) (by norm_num)
    hdir (fun i => (hw i).wolfe) hstep
  refine ⟨hw, fun k => ?_, hs, zoutendijk_tendsto_norm_gradient hs hdir zero_lt_one ?_⟩
  · have h := zoutendijk_sum_le hL zero_lt_one hb (by norm_num) (by norm_num)
      hdir (fun i => (hw i).wolfe) hstep k
    norm_num [f, x] at h ⊢
    exact h
  · intro i
    simp [hg, d]

local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)

/-- These descent directions approach a right angle with the fixed gradient.
Even square summability of the projections does not force the gradient to vanish. -/
theorem vanishing_projection_nonzero_gradient :
    let g := vec (1, 0)
    let d := fun i : ℕ => vec (-((1 / 2 : ℝ) ^ i), 1)
    (∀ i, ⟪g, d i⟫ < 0) ∧
      (Summable fun i => ⟪g, d i⟫ ^ 2 / ‖d i‖ ^ 2) ∧
      Tendsto (fun i => ⟪g, d i⟫ / ‖d i‖) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℕ => ‖g‖) atTop (𝓝 0) ∧
      ¬ ∃ a > 0, ∀ i, a * ‖g‖ * ‖d i‖ ≤ -⟪g, d i⟫ := by
  intro g d
  have hs (i : ℕ) : ⟪g, d i⟫ = -((1 / 2 : ℝ) ^ i) := by
    simp [g, d, WithLp.prod_inner_apply]
  have hdir (i : ℕ) : ⟪g, d i⟫ < 0 := by rw [hs]; exact neg_neg_of_pos (by positivity)
  have hn (i : ℕ) : 1 ≤ ‖d i‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [d]
  have hsum : Summable fun i => ⟪g, d i⟫ ^ 2 / ‖d i‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
      (summable_geometric_of_abs_lt_one (r := (1 / 2 : ℝ) ^ 2) (by norm_num))
    rw [hs, neg_sq, pow_right_comm]
    exact div_le_self (by positivity) (hn i)
  have hnot : ¬ Tendsto (fun _ : ℕ => ‖g‖) atTop (𝓝 0) := by
    intro h
    have hg : ‖g‖ = 0 := tendsto_nhds_unique tendsto_const_nhds h
    exact one_ne_zero (congrArg WithLp.fst (norm_eq_zero.mp hg))
  refine ⟨hdir, hsum, ?_, hnot, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [← div_pow, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      hsum.tendsto_atTop_zero.sqrt
  · rintro ⟨a, ha, hang⟩
    exact hnot (zoutendijk_tendsto_norm_gradient (g := fun _ => g) hsum hdir ha hang)

end Optimlib.Examples.WolfeSteps

#print axioms Optimlib.Wolfe
#print axioms Optimlib.StrongWolfe
#print axioms Optimlib.StrongWolfe.wolfe
#print axioms Optimlib.exists_strongWolfe
#print axioms Optimlib.Wolfe.step_lower_bound
#print axioms Optimlib.zoutendijk_sum_le
#print axioms Optimlib.zoutendijk_summable
#print axioms Optimlib.zoutendijk_tendsto_norm_gradient
#print axioms Optimlib.Examples.WolfeSteps.halfSquare_gradient
#print axioms Optimlib.Examples.WolfeSteps.strong_step_at_least_half
#print axioms Optimlib.Examples.WolfeSteps.unit_and_quarter_steps
#print axioms Optimlib.Examples.WolfeSteps.decreasing_ray_no_wolfe
#print axioms Optimlib.Examples.WolfeSteps.half_step_trajectory
#print axioms Optimlib.Examples.WolfeSteps.vanishing_projection_nonzero_gradient
