/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Parameter limits versus iteration limits for a moving ray

The parameter can vary in the minimization theorem. In the VI iteration it stays fixed.
-/

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace Optimlib.Examples.IntegratedParametricVI

open LowerBoundQuadratic

variable (p : ℝ)

theorem parameter_limit {b ε u : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 p))
    (he : ∀ n, 0 ≤ ε n) (he' : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, b n ≤ u n ∧ (u n) ^ 2 ≤ max (b n) 0 ^ 2 + ε n) :
    Tendsto u atTop (𝓝 (max p 0)) ∧ argmin (cost p) = {max p 0} :=
  ⟨tendsto_of_approximate hb he he' hu, argmin_eq p⟩

theorem strong : IsStronglyMonotoneOn (Ici p) (fun x => 2 * x) 2 := by
  intro x _ y _
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
  linarith

theorem lip : LipschitzOnWith 2 (fun x => 2 * x) (Ici p) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    NNReal.coe_ofNat, Real.dist_eq]

theorem projection :
    viStep (nonempty_Ici (a := p)) isClosed_Ici (convex_Ici _) (fun x => 2 * x) (1 / 4) =
      fun x => max p (x / 2) := by
  funext x
  rw [viStep, smul_eq_mul, show x - 1 / 4 * (2 * x) = x / 2 by ring, metricProjection_eq_iff]
  refine ⟨mem_Ici.mpr (le_max_left _ _), fun y hy => ?_⟩
  rw [Real.inner_apply]
  rcases le_total p (x / 2) with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)

theorem factor : viFactor 2 2 (1 / 4) = 1 / 2 := by
  rw [viFactor, Real.sqrt_eq_iff_eq_sq] <;> norm_num

theorem contraction {x y : ℝ} (hx : p ≤ x) (hy : p ≤ y) :
    ‖max p (x / 2) - max p (y / 2)‖ ≤ 1 / 2 * ‖x - y‖ := by
  have h := viStep_sub_le nonempty_Ici isClosed_Ici (convex_Ici p) (strong p) (lip p)
    (by norm_num) (by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num) (x := x) (y := y) hx hy
  rwa [projection, NNReal.coe_ofNat, factor] at h

theorem solution : IsVISolution (Ici p) (fun x => 2 * x) (max p 0) := by
  refine ⟨mem_Ici.mpr (le_max_left _ _), fun y hy => ?_⟩
  rw [Real.inner_apply]
  rcases le_total p 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]
    exact mul_nonneg (mul_nonneg (by norm_num) h) (sub_nonneg.mpr hy)

theorem iteration_limit {x : ℝ} (hx : p ≤ x) :
    let T (z : ℝ) := max p (z / 2)
    minimizers (fun z : ℝ => z ^ 2) (Ici p) = {max p 0} ∧
    (∀ k : ℕ, ‖T^[k] x - max p 0‖ ≤ (1 / 2) ^ k * ‖x - max p 0‖) ∧
    Tendsto (fun k => T^[k] x) atTop (𝓝 (max p 0)) := by
  obtain ⟨y, _, hu, hi⟩ := exists_viStep_tendsto nonempty_Ici isClosed_Ici (convex_Ici p)
    (strong p) (lip p) (by norm_num) (by norm_num) (t := 1 / 4) (by norm_num) (by norm_num)
  rw [← hu _ (solution p), projection, NNReal.coe_ofNat, factor] at hi
  exact ⟨solutions p, hi x hx⟩

theorem corner :
    LipschitzWith 1 (fun p : ℝ => max p 0) ∧
      ¬ DifferentiableAt ℝ (fun p : ℝ => max p 0) 0 :=
  ⟨lipschitz_solution, not_differentiableAt_solution⟩

end Optimlib.Examples.IntegratedParametricVI

#print axioms Optimlib.Examples.IntegratedParametricVI.parameter_limit
#print axioms Optimlib.Examples.IntegratedParametricVI.strong
#print axioms Optimlib.Examples.IntegratedParametricVI.lip
#print axioms Optimlib.Examples.IntegratedParametricVI.projection
#print axioms Optimlib.Examples.IntegratedParametricVI.factor
#print axioms Optimlib.Examples.IntegratedParametricVI.contraction
#print axioms Optimlib.Examples.IntegratedParametricVI.solution
#print axioms Optimlib.Examples.IntegratedParametricVI.iteration_limit
#print axioms Optimlib.Examples.IntegratedParametricVI.corner
