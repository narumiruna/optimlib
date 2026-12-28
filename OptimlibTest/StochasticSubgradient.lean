/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.Examples

/-- Two quadratics centered at opposite endpoints of the feasible interval. -/
noncomputable def sampleQuadratic (j : Bool) : ℝ → ℝ :=
  halfSquaredDist (if j then 1 else -1)

theorem sampleQuadratic_convex (j : Bool) :
    ConvexOn ℝ (Set.Icc (-1) 1) (sampleQuadratic j) := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  rw [show a = 1 - b by linarith] at h ⊢
  simp only [sampleQuadratic, halfSquaredDist, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  linarith only [h]

private theorem sampleQuadratic_diff (x : ℝ) (j : Bool) :
    DifferentiableAt ℝ (sampleQuadratic j) x :=
  (hasGradientAt_halfSquaredDist _ _).differentiableAt

private theorem sampleQuadratic_gradient (j : Bool) (x : ℝ) :
    gradient (sampleQuadratic j) x = x - (if j then 1 else -1) :=
  (hasGradientAt_halfSquaredDist _ _).gradient

theorem sampleQuadratic_mean (x : ℝ) :
    uniformObjective sampleQuadratic x = (x ^ 2 + 1) / 2 := by
  norm_num [uniformObjective, expect_eq_sum_div_card, Fintype.sum_bool,
    sampleQuadratic, halfSquaredDist, Real.norm_eq_abs, sq_abs]
  ring

theorem sampleQuadratic_moment (x : ℝ) :
    (𝔼 j, ‖gradient (sampleQuadratic j) x‖ ^ 2) = x ^ 2 + 1 := by
  norm_num [expect_eq_sum_div_card, Fintype.sum_bool, sampleQuadratic_gradient,
    Real.norm_eq_abs, sq_abs]
  ring

/-- After one draw the query depends on that draw. The next gradient has conditional
mean equal to the query, and conditional second moment exactly two. -/
theorem sampleQuadratic_conditional (ω : Fin 2 → Bool) :
    let X : (Fin 2 → Bool) → ℝ := fun η => if η 0 then 1 else -1
    let g := fun η => gradient (sampleQuadratic (η 1)) (X η)
    PrefixAdapted 1 X ∧ PrefixAdapted 2 g ∧
      resampleMean 1 g ω = X ω ∧ resampleMean 1 (fun η => ‖g η‖ ^ 2) ω = 2 := by
  intro X g
  have hx : PrefixAdapted (1 : Fin 2).val X := by
    intro η ξ he
    simp only [X, he 0 (by decide)]
  refine ⟨hx, hx.sample (fun j => gradient (sampleQuadratic j)), ?_, ?_⟩
  · dsimp only [g]
    rw [hx.resampleMean_gradient ω (sampleQuadratic_diff (X ω)),
      (hasGradientAt_uniformObjective (sampleQuadratic_diff (X ω))).gradient]
    norm_num [uniformMean_real, expect_eq_sum_div_card, Fintype.sum_bool, sampleQuadratic_gradient]
  · dsimp only [g]
    rw [hx.resampleMean_sample (fun j y => ‖gradient (sampleQuadratic j) y‖ ^ 2) ω,
      uniformMean_real, sampleQuadratic_moment]
    dsimp only [X]
    split <;> norm_num

theorem sampleQuadratic_minimizer :
    (0 : ℝ) ∈ minimizers (uniformObjective sampleQuadratic) (Set.Icc (-1) 1) := by
  rw [mem_minimizers_iff, isMinOn_iff]
  refine ⟨by norm_num, fun y _ => ?_⟩
  rw [sampleQuadratic_mean, sampleQuadratic_mean]
  linarith [sq_nonneg y]

/-- Projected sampling on the interval, with initial radius one and moment bound four. -/
theorem sampleQuadratic_expected_rate (N : ℕ) (hN : 0 < N) :
    ∃ x : ℕ → (Fin N → Bool) → ℝ,
      IsStochasticSubgradient (uniformObjective sampleQuadratic) (Set.Icc (-1) 1) 1
        (1 / (2 * Real.sqrt N)) 2 x
        (fun i ω => gradient (sampleQuadratic (ω i)) (x i.val ω)) ∧
      (𝔼 ω, (uniformObjective sampleQuadratic (iterateAverage (fun k => x k ω) N) -
        uniformObjective sampleQuadratic 0)) ≤ 2 / Real.sqrt N := by
  obtain ⟨x, hx⟩ := exists_uniformGradient N (1 / (2 * Real.sqrt N)) (G := 2)
    sampleQuadratic_convex isClosed_Icc (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    (fun y _ => sampleQuadratic_diff y) (fun y hy => by
      rw [sampleQuadratic_moment]
      nlinarith [hy.1, hy.2])
  refine ⟨x, hx, ?_⟩
  simpa only [one_mul] using hx.average_rate (convexOn_uniformObjective sampleQuadratic_convex)
    hN sampleQuadratic_minimizer (by norm_num) (by norm_num)

/-- The full discrete sigma algebra requires no prefix condition. -/
theorem finiteHistory_regular (μ : MeasureTheory.Measure (Fin 2 → Bool))
    [MeasureTheory.IsFiniteMeasure μ] (X : (Fin 2 → Bool) → ℝ) :
    MeasureTheory.StronglyMeasurable X ∧ MeasureTheory.Integrable X μ :=
  ⟨finiteSample_stronglyMeasurable X, finiteSample_integrable μ X⟩

/-- Full-space measurability does not make the second draw known after the first. -/
theorem finiteHistory_lookahead :
    ¬ PrefixAdapted 1 (fun ω : Fin 2 → Bool => ω 1) := by
  intro h
  have he := h (fun _ => false) (fun j => decide (j.val = 1)) (fun j hj => by
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)])
  simp at he

/-- The one-outcome model recovers the deterministic two-step absolute-value bound. -/
theorem stochasticSubgradient_zero_noise :
    let x : ℕ → ℝ := fun k => (-1) ^ k
    |iterateAverage x 2| - |(0 : ℝ)| ≤ (1 ^ 2 + 2 * (2 ^ 2 * 1 ^ 2)) / (2 * 2 * 2) := by
  intro x
  have hf : ConvexOn ℝ Set.univ (fun y : ℝ => |y|) := by
    simpa only [← Real.norm_eq_abs] using (convexOn_norm (E := ℝ) convex_univ)
  have hd (k : ℕ) (hk : k < 2) :
      x k ∈ convexSubdiff (fun y : ℝ => ↑|y|) (x k) := by
    rw [mem_convexSubdiff_coe_iff]
    intro y
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [Real.inner_apply, x] <;>
      linarith [le_abs_self y, neg_le_abs y]
  simpa only [Nat.cast_ofNat] using stochasticSubgradient_deterministic_le hf
    (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 2) (R := 1) (G := 1) (p := 0)
    (by norm_num [x]) hd (fun k _ => by simp [x]) (fun k _ => by
      simp only [x, pow_succ, smul_eq_mul]
      ring)

/-- Always sampling the component centered at one keeps every projected iterate there.
The moment bound holds, but the mean is biased and the claimed rate fails at 25 draws. -/
theorem sampleQuadratic_biased :
    let t : ℝ := 1 / (2 * Real.sqrt 25)
    let x : ℕ → (Fin 25 → Bool) → ℝ := fun _ _ => 1
    let g : Fin 25 → (Fin 25 → Bool) → ℝ :=
      fun i ω => gradient (sampleQuadratic true) (x i.val ω)
    (∀ i ω, x (i.val + 1) ω ∈ minimizers (halfSquaredDist (x i.val ω - t • g i ω))
      (Set.Icc (-1) 1)) ∧
    (∀ i ω, resampleMean i (fun η => ‖g i η‖ ^ 2) ω ≤ 2 ^ 2) ∧
    (∀ i ω, resampleMean i (g i) ω ≠ gradient (uniformObjective sampleQuadratic) (x i.val ω)) ∧
    ¬ IsStochasticSubgradient (uniformObjective sampleQuadratic) (Set.Icc (-1) 1) 1 t 2 x g ∧
    2 / Real.sqrt 25 < (𝔼 ω, (uniformObjective sampleQuadratic
      (iterateAverage (fun k => x k ω) 25) - uniformObjective sampleQuadratic 0)) := by
  intro t x g
  have hg (i : Fin 25) (ω : Fin 25 → Bool) : g i ω = 0 := by
    norm_num [g, x, sampleQuadratic_gradient]
  have hm (i : Fin 25) (ω : Fin 25 → Bool) : resampleMean i (g i) ω = 0 := by
    simp only [resampleMean, hg, uniformMean_const]
  refine ⟨fun i ω => ?_, fun i ω => ?_, fun i ω => ?_, fun h => ?_, ?_⟩
  · rw [hg i ω, mem_minimizers_halfSquaredDist_iff (convex_Icc _ _)]
    norm_num [x]
  · rw [resampleMean]
    simp only [hg, uniformMean_const]
    norm_num
  · rw [hm, (hasGradientAt_uniformObjective (sampleQuadratic_diff _)).gradient]
    norm_num [x, uniformMean_real, expect_eq_sum_div_card, Fintype.sum_bool,
      sampleQuadratic_gradient]
  · have hs := h.support 0 (fun _ => true) 0 (by norm_num)
    rw [hm] at hs
    norm_num [x, sampleQuadratic_mean] at hs
  · have hs : Real.sqrt 25 = 5 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    simp only [x, Fintype.expect_const, hs]
    norm_num [iterateAverage, sampleQuadratic_mean]

end Optimlib.Examples

#print axioms Optimlib.finiteSample_stronglyMeasurable
#print axioms Optimlib.finiteSample_integrable
#print axioms Optimlib.PrefixAdapted
#print axioms Optimlib.PrefixAdapted.update
#print axioms Optimlib.PrefixAdapted.sample
#print axioms Optimlib.uniformMean
#print axioms Optimlib.uniformMean_real
#print axioms Optimlib.uniformMean_const
#print axioms Optimlib.resampleMean
#print axioms Optimlib.resampleMean_real
#print axioms Optimlib.PrefixAdapted.resampleMean_adapted
#print axioms Optimlib.PrefixAdapted.resampleMean_sample
#print axioms Optimlib.uniformMean_resampleMean
#print axioms Optimlib.expect_resampleMean
#print axioms Optimlib.PrefixAdapted.uniformMean_smul_resampleMean
#print axioms Optimlib.uniformMean_inner
#print axioms Optimlib.expect_norm_sq_le
#print axioms Optimlib.uniformObjective
#print axioms Optimlib.convexOn_uniformObjective
#print axioms Optimlib.hasGradientAt_uniformObjective
#print axioms Optimlib.PrefixAdapted.resampleMean_gradient
#print axioms Optimlib.PrefixAdapted.resampleMean_gradient_sq_le
#print axioms Optimlib.projectedSubgradient_distance_le
#print axioms Optimlib.IsStochasticSubgradient
#print axioms Optimlib.IsStochasticSubgradient.mem
#print axioms Optimlib.IsStochasticSubgradient.average_mem
#print axioms Optimlib.IsStochasticSubgradient.conditional_step_le
#print axioms Optimlib.IsStochasticSubgradient.expected_step_le
#print axioms Optimlib.IsStochasticSubgradient.average_le
#print axioms Optimlib.IsStochasticSubgradient.average_nonneg
#print axioms Optimlib.IsStochasticSubgradient.average_rate
#print axioms Optimlib.exists_uniformGradient
#print axioms Optimlib.IsStochasticSubgradient.of_deterministic
#print axioms Optimlib.stochasticSubgradient_deterministic_le
#print axioms Optimlib.Examples.sampleQuadratic
#print axioms Optimlib.Examples.sampleQuadratic_convex
#print axioms Optimlib.Examples.sampleQuadratic_mean
#print axioms Optimlib.Examples.sampleQuadratic_moment
#print axioms Optimlib.Examples.sampleQuadratic_conditional
#print axioms Optimlib.Examples.sampleQuadratic_minimizer
#print axioms Optimlib.Examples.sampleQuadratic_expected_rate
#print axioms Optimlib.Examples.finiteHistory_regular
#print axioms Optimlib.Examples.finiteHistory_lookahead
#print axioms Optimlib.Examples.stochasticSubgradient_zero_noise
#print axioms Optimlib.Examples.sampleQuadratic_biased
