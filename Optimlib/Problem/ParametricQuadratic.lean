/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.EpiMinimizers
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# A quadratic objective with a moving lower bound

The feasible ray can change at every index. A recovery point above the new
bound and a common sublevel bound suffice for convergence of approximate solutions.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Optimlib.LowerBoundQuadratic

/-- Squared distance to zero, extended by infinity below the lower bound. -/
noncomputable def cost (p x : ℝ) : EReal :=
  ((x ^ 2 : ℝ) : EReal) + convexIndicator (Ici p) x

theorem cost_le_iff {p x r : ℝ} : cost p x ≤ (r : EReal) ↔ p ≤ x ∧ x ^ 2 ≤ r := by
  by_cases h : p ≤ x
  · simp [cost, convexIndicator, h, -EReal.coe_pow]
  · simp [cost, convexIndicator, h, -EReal.coe_pow]

theorem proper (p : ℝ) : IsProperFunction (cost p) := by
  constructor
  · intro x
    by_cases h : p ≤ x <;> simp [cost, convexIndicator, h, -EReal.coe_pow]
  · exact ⟨p, mem_effectiveDomain_iff_exists_mem_realEpigraph.mpr
      ⟨p ^ 2, cost_le_iff.mpr ⟨le_rfl, le_rfl⟩⟩⟩

theorem solutions (p : ℝ) :
    minimizers (fun x : ℝ => x ^ 2) (Ici p) = {max p 0} := by
  have hmin : max p 0 ∈ minimizers (fun x : ℝ => x ^ 2) (Ici p) := by
    refine ⟨le_max_left _ _, fun y hy => ?_⟩
    change p ≤ y at hy
    rcases le_total p 0 with hp | hp
    · simpa [max_eq_right hp] using sq_nonneg y
    · rw [max_eq_left hp]
      exact pow_le_pow_left₀ hp hy 2
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hmin, ?_⟩
  intro x hx
  have h : p ≤ x := hx.1
  have he : x ^ 2 = max p 0 ^ 2 := eq_of_mem_minimizers hx hmin
  rcases le_total p 0 with hp | hp
  · rw [max_eq_right hp] at he ⊢
    nlinarith
  · rw [max_eq_left hp] at he ⊢
    nlinarith

theorem argmin_eq (p : ℝ) : argmin (cost p) = {max p 0} :=
  (argmin_add_convexIndicator (fun x : ℝ => x ^ 2) (Ici p)).trans (solutions p)

theorem value (p : ℝ) : (⨅ x, cost p x) = ((max p 0 ^ 2 : ℝ) : EReal) := by
  rw [show (⨅ x, cost p x) = optimalValue (fun x : ℝ => x ^ 2) (Ici p) from
    iInf_add_convexIndicator _ _]
  exact (mem_minimizers_iff_optimalValue.mp (by rw [solutions]; exact mem_singleton_self _)).2

/-- Recover `x` by projecting it onto the moving feasible ray. -/
theorem epiConverges {p : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 b)) :
    EpiConverges (fun n => cost (p n)) (cost b) := by
  constructor
  · rintro ⟨x, r⟩ ⟨φ, hφ, u, hu, h⟩
    have hle (n) := cost_le_iff.mp (hu n)
    exact cost_le_iff.mpr ⟨le_of_tendsto_of_tendsto' (hp.comp hφ.tendsto_atTop) h.fst_nhds
      (fun n => (hle n).1), le_of_tendsto_of_tendsto' (h.fst_nhds.pow 2) h.snd_nhds (fun n => (hle n).2)⟩
  · rintro ⟨x, r⟩ hx
    obtain ⟨hx, hr⟩ : b ≤ x ∧ x ^ 2 ≤ r := cost_le_iff.mp hx
    let u (n : ℕ) := max x (p n)
    have hu : Tendsto u atTop (𝓝 x) := by
      simpa [u, max_eq_left hx] using (tendsto_const_nhds (x := x)).max hp
    refine ⟨fun n => (u n, (u n) ^ 2 + (r - x ^ 2)), Eventually.of_forall fun n =>
      cost_le_iff.mpr ⟨le_max_right _ _, le_add_of_nonneg_right (sub_nonneg.mpr hr)⟩,
      hu.prodMk_nhds ?_⟩
    have ht := (hu.pow 2).add (tendsto_const_nhds (x := r - x ^ 2))
    rwa [add_sub_cancel] at ht

theorem lsc (p : ℝ) : LowerSemicontinuous (cost p) :=
  (epiConverges (p := fun _ => p) tendsto_const_nhds).lowerSemicontinuous

theorem levelBounded (p : ℕ → ℝ) : EventuallyLevelBounded (fun n => cost (p n)) := by
  intro r
  refine ⟨Icc (-(r + 1)) (r + 1), isCompact_Icc.isBounded, Eventually.of_forall ?_⟩
  intro n x hx
  have he : x ^ 2 ≤ r := (cost_le_iff.mp hx).2
  exact ⟨by nlinarith [sq_nonneg (x + 1 / 2)], by nlinarith [sq_nonneg (x - 1 / 2)]⟩

/-- The tolerances and the perturbation of the constraint can decay at different rates. -/
theorem tendsto_of_approximate {p ε u : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 b))
    (he : ∀ n, 0 ≤ ε n) (he' : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, p n ≤ u n ∧ (u n) ^ 2 ≤ max (p n) 0 ^ 2 + ε n) :
    Tendsto u atTop (𝓝 (max b 0)) := by
  refine ((epiConverges hp).approximateMinimizers (fun _ => proper _) (fun _ => lsc _)
    (proper b) (lsc b) (levelBounded p) (u := u) he he' ?_).2.2 _ (argmin_eq b)
  filter_upwards [hu] with n hn
  rw [value, ← EReal.coe_add]
  exact cost_le_iff.mpr hn

theorem lipschitz_solution : LipschitzWith 1 (fun p : ℝ => max p 0) := by
  simpa using (LipschitzWith.id (X := ℝ)).max (LipschitzWith.const (0 : ℝ))

theorem solution_slopes :
    HasDerivWithinAt (fun p : ℝ => max p 0) 0 (Iic 0) 0 ∧
      HasDerivWithinAt (fun p : ℝ => max p 0) 1 (Ici 0) 0 :=
  ⟨(hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ h => max_eq_right h) (max_self _),
    (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr (fun _ h => max_eq_left h) (max_self _)⟩

theorem not_differentiableAt_solution :
    ¬ DifferentiableAt ℝ (fun p : ℝ => max p 0) 0 := by
  intro h
  have hr := (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (solution_slopes.2.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hl := (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (solution_slopes.1.derivWithin (uniqueDiffWithinAt_Iic 0))
  exact one_ne_zero (hr.symm.trans hl)

end Optimlib.LowerBoundQuadratic
