/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Signed multiplier updates and nonunique exact solves -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib.Examples.AugmentedLagrangian

local notation "cost" => halfSquaredDist (1 : ℝ)
local notation "row" => ContinuousLinearMap.id ℝ ℝ

/-- For `(x - 1)² / 2` subject to `x = 0`, the multiplier is `1`, not `-1`. -/
theorem scalar_kkt :
    ConvexOn ℝ univ cost ∧ Differentiable ℝ cost ∧ kktResidual row 0 cost (0, 1) = 0 ∧
      kktResidual row 0 cost (0, -1) ≠ 0 := by
  refine ⟨?_, fun x => (hasGradientAt_halfSquaredDist 1 x).differentiableAt, ?_⟩
  · have hc := (convexOn_dist (1 : ℝ) convex_univ).pow (fun _ _ => dist_nonneg) 2
    unfold halfSquaredDist
    simpa [dist_eq_norm, Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using
      hc.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  · norm_num [kktResidual, Prod.ext_iff, (hasGradientAt_halfSquaredDist (1 : ℝ) 0).gradient]

/-- Completing the square gives the exact global solve for any current multiplier. -/
theorem scalar_solve (y : ℝ) :
    IsMinOn (augmentedLagrangian cost row 0 1 y) univ ((1 - y) / 2) := by
  refine isMinOn_univ_iff.mpr fun v => ?_
  simp only [augmentedLagrangian, quadraticPenalty, halfSquaredDist, ContinuousLinearMap.id_apply,
    sub_zero, Real.norm_eq_abs, sq_abs, Real.inner_apply]
  linarith only [sq_nonneg (v - (1 - y) / 2)]

/-- At unit weight, the plus update halves the signed error and its norm. -/
theorem plus_update (y : ℝ) :
    let u := (1 - y) / 2
    let y' := y + u
    IsMinOn (augmentedLagrangian cost row 0 1 y) univ u ∧
      DifferentiableAt ℝ cost u ∧ gradient cost u + y' = 0 ∧
      y' - 1 = (y - 1) / 2 ∧ ‖y' - 1‖ = ‖y - 1‖ / 2 ∧
      ‖y' - 1‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖y - 1‖ ^ 2 := by
  intro u y'
  obtain ⟨hc, hd, hp, _⟩ := scalar_kkt
  have he : y' - 1 = (y - 1) / 2 := by unfold y' u; ring
  refine ⟨scalar_solve y, hd u, ?_, he, ?_, ?_⟩
  · simpa [y'] using augmentedLagrangian_stationarity (hd u) (scalar_solve y)
  · rw [he, norm_div, Real.norm_of_nonneg two_pos.le]
  · simpa only [ContinuousLinearMap.id_apply, sub_zero, one_pow, one_mul] using
      multiplier_descent one_pos hc hd hp (scalar_solve y) (y' := y') (by simp [y', u])

/-- The same exact solve with a minus update multiplies the error by `3/2`.
Away from the KKT multiplier, both stationarity and the descent inequality fail. -/
theorem minus_update_failure {y : ℝ} (hy : y ≠ 1) :
    let u := (1 - y) / 2
    let y' := y - u
    IsMinOn (augmentedLagrangian cost row 0 1 y) univ u ∧
      DifferentiableAt ℝ cost u ∧ gradient cost u + y' ≠ 0 ∧
      y' - 1 = 3 / 2 * (y - 1) ∧ ‖y' - 1‖ = 3 / 2 * ‖y - 1‖ ∧ ‖y - 1‖ < ‖y' - 1‖ ∧
      ¬ (‖y' - 1‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖y - 1‖ ^ 2) := by
  intro u y'
  have he : y' - 1 = 3 / 2 * (y - 1) := by unfold y' u; ring
  have hn : ‖y' - 1‖ = 3 / 2 * ‖y - 1‖ := by
    rw [he, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hg : ‖y - 1‖ < ‖y' - 1‖ := by
    rw [hn]
    linarith only [norm_pos_iff.mpr (sub_ne_zero.mpr hy)]
  refine ⟨scalar_solve y, scalar_kkt.2.1 u, ?_, he, hn, hg, fun h => ?_⟩
  · rw [(hasGradientAt_halfSquaredDist 1 u).gradient]
    unfold y'
    exact fun h => hy (by linarith only [h])
  · exact hg.not_ge (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h)
      (norm_nonneg _))

/-- From multiplier zero, the plus updates form a trajectory with vanishing residuals. -/
theorem plus_orbit :
    let y (n : ℕ) := 1 - (1 / 2 : ℝ) ^ n
    let u (n : ℕ) := (1 - y n) / 2
    (∀ n, IsMinOn (augmentedLagrangian cost row 0 1 (y n)) univ (u n)) ∧
      (∀ n, y (n + 1) = y n + u n) ∧ Tendsto u atTop (𝓝 0) := by
  intro y u
  obtain ⟨hc, hd, hp, _⟩ := scalar_kkt
  have hy (n : ℕ) : y (n + 1) = y n + u n := by simp only [u, y, pow_succ]; ring
  have hu (n : ℕ) : IsMinOn (augmentedLagrangian cost row 0 1 (y n)) univ (u n) :=
    scalar_solve (y n)
  refine ⟨hu, hy, ?_⟩
  simpa only [ContinuousLinearMap.id_apply, sub_zero] using
    multiplier_residual_tendsto one_pos hc hd hp hu (by simpa using hy)

/-- With the opposite sign and the same initial multiplier, every exact solve
has residual at least `1/2`. -/
theorem minus_orbit_failure :
    let y (n : ℕ) := 1 - (3 / 2 : ℝ) ^ n
    let u (n : ℕ) := (1 - y n) / 2
    (∀ n, IsMinOn (augmentedLagrangian cost row 0 1 (y n)) univ (u n)) ∧
      (∀ n, y (n + 1) = y n - u n) ∧ (∀ n, 1 / 2 ≤ u n) ∧ ¬ Tendsto u atTop (𝓝 0) := by
  intro y u
  refine ⟨fun n => scalar_solve (y n), ?_, ?_⟩
  · intro n
    simp only [u, y, pow_succ]
    ring
  · have hb (n : ℕ) : 1 / 2 ≤ u n := by
      unfold u y
      rw [sub_sub_cancel, div_le_div_iff_of_pos_right two_pos]
      exact one_le_pow₀ (by norm_num)
    exact ⟨hb, fun h => (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0) (ge_of_tendsto' h hb)⟩

/-- Even a surjective row can leave a whole line of distinct primal solutions
and augmented minimizers at the optimal multiplier. -/
theorem nonunique_primal :
    let A := WithLp.fstL 2 ℝ ℝ ℝ
    let f := fun _ : WithLp 2 (ℝ × ℝ) => (0 : ℝ)
    let x (t : ℝ) := WithLp.toLp 2 ((1 : ℝ), t)
    Function.Surjective A ∧ ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧ Function.Injective x ∧
      ∀ t, kktResidual A 1 f (x t, 0) = 0 ∧ x t ∈ minimizers f {v | A v = 1} ∧
        IsMinOn (augmentedLagrangian f A 1 1 0) univ (x t) := by
  intro A f x
  refine ⟨fun t => ⟨WithLp.toLp 2 (t, (0 : ℝ)), rfl⟩, convexOn_const _ convex_univ,
    differentiable_const _, fun _ _ h => congrArg WithLp.snd h, fun t => ?_⟩
  have ha : A (x t) = 1 := rfl
  refine ⟨?_, ⟨ha, isMinOn_iff.mpr fun _ _ => le_rfl⟩, isMinOn_univ_iff.mpr fun v => ?_⟩
  · simp [kktResidual, ha, f, (hasGradientAt_const (x t) (0 : ℝ)).gradient]
  · simp only [augmentedLagrangian, quadraticPenalty, f, ha, sub_self, norm_zero,
      inner_zero_left, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero]
    positivity

end Optimlib.Examples.AugmentedLagrangian

#print axioms Optimlib.augmentedLagrangian
#print axioms Optimlib.hasGradientAt_augmentedLagrangian
#print axioms Optimlib.augmentedLagrangian_stationarity
#print axioms Optimlib.multiplier_descent
#print axioms Optimlib.multiplier_residual_tendsto
#print axioms Optimlib.Examples.AugmentedLagrangian.scalar_kkt
#print axioms Optimlib.Examples.AugmentedLagrangian.scalar_solve
#print axioms Optimlib.Examples.AugmentedLagrangian.plus_update
#print axioms Optimlib.Examples.AugmentedLagrangian.minus_update_failure
#print axioms Optimlib.Examples.AugmentedLagrangian.plus_orbit
#print axioms Optimlib.Examples.AugmentedLagrangian.minus_orbit_failure
#print axioms Optimlib.Examples.AugmentedLagrangian.nonunique_primal
