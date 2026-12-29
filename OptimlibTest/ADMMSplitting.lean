/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Dual splitting for quadratic consensus and the limits of primal convergence -/

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples.ADMMSplitting

private theorem square_convex : Convex ℝ (realEpigraph (fun x : ℝ => ↑(x ^ 2 : ℝ))) := by
  have hc := (convexOn_univ_norm (E := ℝ)).pow (fun _ _ => norm_nonneg _) 2
  simpa [realEpigraph, Real.norm_eq_abs, sq_abs, -EReal.coe_pow] using hc.convex_epigraph

/-- Minimize `x² + z²` subject to `x = z`, with the multiplier of `x - z`. -/
noncomputable def consensus (ρ : ℝ) (hρ : 0 < ρ) : ADMMProblem ℝ ℝ ℝ where
  f x := ↑(x ^ 2 : ℝ)
  g z := ↑(z ^ 2 : ℝ)
  A := LinearMap.id
  B := -LinearMap.id
  b := 0
  ρ := ρ
  ρ_pos := hρ
  proper_f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  proper_g := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  closed_f := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  closed_g := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  convex_f := square_convex
  convex_g := square_convex

noncomputable abbrev P₂ := consensus 2 (by norm_num)
noncomputable abbrev P₁ := consensus 1 one_pos

/-- Completing both squares checks the exact minimizations, not just the multiplier update. -/
theorem step_of_equations {ρ : ℝ} {hρ : 0 < ρ} {s t : ADMMState ℝ ℝ ℝ}
    (hx : (2 + ρ) * t.x = ρ * s.z - s.y) (hz : (2 + ρ) * t.z = ρ * t.x + s.y)
    (hy : t.y = s.y + ρ * (t.x - t.z)) : (consensus ρ hρ).Step s t := by
  have hpos : 0 ≤ 2 + ρ := by positivity
  constructor
  · refine isMinOn_univ_iff.mpr fun a => ?_
    simp only [consensus, admmBlockObjective, LinearMap.id_apply, LinearMap.neg_apply,
      Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [congrArg (fun r => r * (a - t.x)) hx, mul_nonneg hpos (sq_nonneg (a - t.x))]
  · refine isMinOn_univ_iff.mpr fun a => ?_
    simp only [consensus, admmBlockObjective, LinearMap.id_apply, LinearMap.neg_apply,
      Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [congrArg (fun r => r * (a - t.z)) hz, mul_nonneg hpos (sq_nonneg (a - t.z))]
  · simpa [ADMMProblem.residual, consensus, sub_eq_add_neg] using hy

/-- The zero state is a saddle point for both penalties. -/
theorem consensus_saddle {ρ : ℝ} {hρ : 0 < ρ} : (consensus ρ hρ).IsSaddle ⟨0, 0, 0⟩ := by
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_top _, ?_, fun s _ _ => ?_⟩
  · simp [ADMMProblem.residual, consensus]
  simp [ADMMProblem.value, consensus, -EReal.coe_pow]
  positivity

/-- The first two unscaled multiplier updates are `4 → 2 → 1`. -/
theorem first_two_steps :
    P₂.Step ⟨0, 2, 4⟩ ⟨0, 1, 2⟩ ∧ P₂.Step ⟨0, 1, 2⟩ ⟨0, 1 / 2, 1⟩ ∧
    P₂.dualPoint ⟨0, 2, 4⟩ = 8 ∧ P₂.dualPoint ⟨0, 1, 2⟩ = 4 ∧
    P₂.dualPoint ⟨0, 1 / 2, 1⟩ = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply step_of_equations <;> norm_num
  · apply step_of_equations <;> norm_num
  · norm_num [ADMMProblem.dualPoint, P₂, consensus]

/-- Every scalar `w` occurs after a step, so two steps determine the entire DR map. -/
theorem dr_half (w : ℝ) : P₂.dualDR w = w / 2 := by
  have h₁ : P₂.Step ⟨0, w / 2, w⟩ ⟨0, w / 4, w / 2⟩ := by
    apply step_of_equations <;> ring
  have h₂ : P₂.Step ⟨0, w / 4, w / 2⟩ ⟨0, w / 8, w / 4⟩ := by
    apply step_of_equations <;> ring
  have h := h₂.dualDR h₁
  have hpoint (a b : ℝ) : P₂.dualPoint ⟨0, a, b⟩ = b + 2 * a := by
    simp [ADMMProblem.dualPoint, P₂, consensus, sub_eq_add_neg]
  rw [hpoint, hpoint, show w / 2 + 2 * (w / 4) = w by ring] at h
  rw [← h]
  ring

/-- From the previous initial state, all primal and dual sequences converge to zero. -/
theorem consensus_convergence :
    ∃ u, u 0 = (⟨0, 2, 4⟩ : ADMMState ℝ ℝ ℝ) ∧ P₂.IsOrbit u ∧
      Tendsto (fun k => P₂.dualPoint (u k)) atTop (𝓝 0) ∧
      Tendsto (fun k => (u k).y) atTop (𝓝 0) ∧ Tendsto (fun k => (u k).x) atTop (𝓝 0) ∧
      Tendsto (fun k => (u k).z) atTop (𝓝 0) := by
  let u : ℕ → ADMMState ℝ ℝ ℝ := fun k => ⟨0, 2 * (1 / 2) ^ k, 4 * (1 / 2) ^ k⟩
  have hu : P₂.IsOrbit u := by
    intro k
    apply step_of_equations <;> simp only [u, pow_succ] <;> ring
  have hp : P₂.IsSaddle ⟨0, 0, 0⟩ := consensus_saddle
  obtain ⟨w, hfix, _, hw, hy⟩ := hu.tendsto_dual hp
  rw [dr_half] at hfix
  have hw0 : w = 0 := by linarith
  have h0 : prox P₂.dualG P₂.ρ 0 = 0 := by
    have he : P₂.dualPoint ⟨0, 0, 0⟩ = 0 := by simp [ADMMProblem.dualPoint]
    simpa only [he] using hp.dual_fixedPoint.2
  rw [hw0, h0] at hy
  rw [hw0] at hw
  obtain ⟨x, hx⟩ := hu.tendsto_x_of_injective hp (fun _ _ h => h)
  obtain ⟨z, hz⟩ := hu.tendsto_z_of_injective hp neg_injective
  have hvalue : x ^ 2 + z ^ 2 = 0 := by
    apply tendsto_nhds_unique ((hx.pow 2).add (hz.pow 2))
    simpa [ADMMProblem.value, P₂, consensus, -EReal.coe_pow] using hu.tendsto_value hp
  rw [add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
    sq_eq_zero_iff] at hvalue
  rw [hvalue.1] at hx
  rw [hvalue.2] at hz
  exact ⟨u, by simp [u], hu, hw, hy, hx, hz⟩

/-- A compatible state with `w = 1` gives the actual shadow and DR image at penalty one. -/
theorem unit_shadow_and_step : prox P₁.dualG 1 1 = 2 / 3 ∧ P₁.dualDR 1 = 5 / 9 := by
  have h₁ : P₁.Step ⟨0, 0, 3 / 2⟩ ⟨-1 / 2, 1 / 3, 2 / 3⟩ := by
    apply step_of_equations <;> norm_num
  have h₂ : P₁.Step ⟨-1 / 2, 1 / 3, 2 / 3⟩ ⟨-1 / 9, 5 / 27, 10 / 27⟩ := by
    apply step_of_equations <;> norm_num
  have h := h₁.prox_dualG
  have he := h₂.dualDR h₁
  have hw : P₁.dualPoint ⟨-1 / 2, 1 / 3, 2 / 3⟩ = 1 := by
    norm_num [ADMMProblem.dualPoint, P₁, consensus]
  rw [hw] at h he
  refine ⟨h, ?_⟩
  rw [← he]
  norm_num [ADMMProblem.dualPoint, P₁, consensus]

/-- The same `w = 1` at initialization need not satisfy either identity. -/
theorem initial_failure :
    P₁.IsSaddle ⟨0, 0, 0⟩ ∧ ∃ u, P₁.IsOrbit u ∧ u 0 = ⟨0, 0, 1⟩ ∧ u 1 = ⟨-1 / 3, 2 / 9, 4 / 9⟩ ∧
      (∀ k : ℕ, P₁.dualPoint (u (k + 1)) = P₁.dualDR^[k] (2 / 3)) ∧
      P₁.dualPoint (u 0) = 1 ∧ prox P₁.dualG 1 (P₁.dualPoint (u 0)) = 2 / 3 ∧
      prox P₁.dualG 1 (P₁.dualPoint (u 0)) ≠ (u 0).y ∧ P₁.dualPoint (u 1) = 2 / 3 ∧
      P₁.dualDR (P₁.dualPoint (u 0)) = 5 / 9 ∧
      P₁.dualPoint (u 1) ≠ P₁.dualDR (P₁.dualPoint (u 0)) := by
  let next (s : ADMMState ℝ ℝ ℝ) : ADMMState ℝ ℝ ℝ :=
    let x := (s.z - s.y) / 3
    let z := (x + s.y) / 3
    ⟨x, z, 2 * z⟩
  let u (k : ℕ) := next^[k] ⟨0, 0, 1⟩
  have hu : P₁.IsOrbit u := by
    intro k
    rw [show u (k + 1) = next (u k) from Function.iterate_succ_apply' _ _ _]
    apply step_of_equations <;> dsimp only [next] <;> ring
  have ht : u 1 = ⟨-1 / 3, 2 / 9, 4 / 9⟩ := by norm_num [u, next]
  have hw : P₁.dualPoint (u 0) = 1 := by simp [u, ADMMProblem.dualPoint]
  have hw' : P₁.dualPoint (u 1) = 2 / 3 := by norm_num [ht, ADMMProblem.dualPoint, P₁, consensus]
  refine ⟨consensus_saddle, u, hu, rfl, ht, fun k => ?_, hw, ?_⟩
  · rw [hu.dualPoint_eq_iterate k, hw']
  rw [hw, hw', unit_shadow_and_step.1, unit_shadow_and_step.2]
  norm_num [u]

/-- Neither block is visible in the constraint or the cost. -/
noncomputable def flat : ADMMProblem ℝ ℝ ℝ where
  f _ := 0
  g _ := 0
  A := 0
  B := 0
  b := 0
  ρ := 1
  ρ_pos := one_pos
  proper_f := isProperFunction_zero ℝ
  proper_g := isProperFunction_zero ℝ
  closed_f := lowerSemicontinuous_const
  closed_g := lowerSemicontinuous_const
  convex_f := convex_realEpigraph_zero ℝ
  convex_g := convex_realEpigraph_zero ℝ

/-- Exact minimizers can oscillate even with a saddle point and identically zero residuals. -/
theorem oscillating_primal :
    flat.IsSaddle ⟨0, 0, 0⟩ ∧ ¬ Function.Injective flat.A ∧ ¬ Function.Injective flat.B ∧
    ∃ u, flat.IsOrbit u ∧ (∀ k, flat.residual (u k) = 0) ∧ (∀ k, (u k).y = 0) ∧
      (¬ ∃ x, Tendsto (fun k => (u k).x) atTop (𝓝 x)) ∧
      (¬ ∃ z, Tendsto (fun k => (u k).z) atTop (𝓝 z)) := by
  let u : ℕ → ADMMState ℝ ℝ ℝ := fun k => ⟨(-1) ^ k, (-1) ^ k, 0⟩
  have hosc : ¬ ∃ p, Tendsto (fun k : ℕ => (-1 : ℝ) ^ k) atTop (𝓝 p) := by
    rintro ⟨p, h⟩
    have hneg : p = -p := tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_add_atTop_iff_nat 1).mpr h) h.neg (.of_forall fun k => by simp [pow_succ])
    have habs : |p| = 1 := tendsto_nhds_unique_of_eventuallyEq h.abs tendsto_const_nhds
      (.of_forall fun k => abs_neg_one_pow k)
    simp [show p = 0 by linarith] at habs
  have hnon : ¬ Function.Injective (0 : ℝ →ₗ[ℝ] ℝ) := fun h =>
    zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)
  refine ⟨⟨EReal.zero_ne_top, EReal.zero_ne_top, ?_, fun s _ _ => ?_⟩, hnon, hnon,
    u, ?_, fun k => ?_, fun _ => rfl, hosc, hosc⟩
  · simp [flat, ADMMProblem.residual]
  · simp [flat, ADMMProblem.residual, ADMMProblem.value]
  · intro k
    exact ⟨isMinOn_univ_iff.mpr fun _ => le_rfl, isMinOn_univ_iff.mpr fun _ => le_rfl,
      by simp [flat, ADMMProblem.residual, u]⟩
  · simp [flat, ADMMProblem.residual]

end Optimlib.Examples.ADMMSplitting

#print axioms Optimlib.admmDualBlock
#print axioms Optimlib.admmDualBlock_subgradient
#print axioms Optimlib.ADMMProblem.dualF
#print axioms Optimlib.ADMMProblem.dualG
#print axioms Optimlib.ADMMProblem.dualG_apply
#print axioms Optimlib.ADMMProblem.dualPoint
#print axioms Optimlib.ADMMProblem.dualDR
#print axioms Optimlib.ADMMProblem.convex_dualF
#print axioms Optimlib.ADMMProblem.convex_dualG
#print axioms Optimlib.ADMMProblem.closed_dualF
#print axioms Optimlib.ADMMProblem.closed_dualG
#print axioms Optimlib.ADMMProblem.IsSaddle.dualF_subgradient
#print axioms Optimlib.ADMMProblem.IsSaddle.dualG_subgradient
#print axioms Optimlib.ADMMProblem.IsSaddle.proper_dualF
#print axioms Optimlib.ADMMProblem.IsSaddle.proper_dualG
#print axioms Optimlib.ADMMProblem.IsSaddle.dual_fixedPoint
#print axioms Optimlib.ADMMProblem.IsSaddle.dual_min
#print axioms Optimlib.ADMMProblem.Step.prox_dualG
#print axioms Optimlib.ADMMProblem.Step.prox_dualF
#print axioms Optimlib.ADMMProblem.Step.dualDR
#print axioms Optimlib.ADMMProblem.IsOrbit.dualPoint_eq_iterate
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_dual
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_images
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_x_of_injective
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_z_of_injective
#print axioms Optimlib.Examples.ADMMSplitting.square_convex
#print axioms Optimlib.Examples.ADMMSplitting.consensus
#print axioms Optimlib.Examples.ADMMSplitting.P₂
#print axioms Optimlib.Examples.ADMMSplitting.P₁
#print axioms Optimlib.Examples.ADMMSplitting.step_of_equations
#print axioms Optimlib.Examples.ADMMSplitting.consensus_saddle
#print axioms Optimlib.Examples.ADMMSplitting.first_two_steps
#print axioms Optimlib.Examples.ADMMSplitting.dr_half
#print axioms Optimlib.Examples.ADMMSplitting.consensus_convergence
#print axioms Optimlib.Examples.ADMMSplitting.unit_shadow_and_step
#print axioms Optimlib.Examples.ADMMSplitting.initial_failure
#print axioms Optimlib.Examples.ADMMSplitting.flat
#print axioms Optimlib.Examples.ADMMSplitting.oscillating_primal
