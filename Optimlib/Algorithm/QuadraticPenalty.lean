/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Real.Sqrt

/-!
# Quadratic penalties for equality constraints

We compare exact global minima at different weights. Increasing weights control
violation monotonically; divergence alone suffices for the limit argument.
Neither existence of the subproblem minima nor a cluster point is automatic.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

variable {X F : Type*} [NormedAddCommGroup F]

/-- Quadratic penalty for `h x = 0` with weight `ρ`. -/
noncomputable def quadraticPenalty (f : X → ℝ) (h : X → F) (ρ : ℝ) (x : X) : ℝ :=
  f x + ρ / 2 * ‖h x‖ ^ 2

variable {f : X → ℝ} {h : X → F} {u v z : X} {b ρ σ : ℝ}

/-- Comparing the two exact solves in both directions cancels the objective values. -/
theorem penalty_violation_le (hρσ : ρ < σ)
    (hu : IsMinOn (quadraticPenalty f h ρ) univ u)
    (hv : IsMinOn (quadraticPenalty f h σ) univ v) : ‖h v‖ ≤ ‖h u‖ := by
  have huv := isMinOn_univ_iff.mp hu v
  have hvu := isMinOn_univ_iff.mp hv u
  unfold quadraticPenalty at huv hvu
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hρσ)
  linarith only [huv, hvu]

/-- Every feasible point supplies an upper bound on the penalized minimum. -/
theorem quadraticPenalty_le_of_feasible (hz : h z = 0)
    (hu : IsMinOn (quadraticPenalty f h ρ) univ u) : quadraticPenalty f h ρ u ≤ f z := by
  simpa [quadraticPenalty, hz] using isMinOn_univ_iff.mp hu z

/-- A lower bound on `f` converts the feasible comparison into a squared residual bound. -/
theorem penalty_violation_sq_le (hb : ∀ x, b ≤ f x) (hz : h z = 0) (hρ : 0 < ρ)
    (hu : IsMinOn (quadraticPenalty f h ρ) univ u) : ‖h u‖ ^ 2 ≤ 2 * (f z - b) / ρ := by
  have hle := quadraticPenalty_le_of_feasible hz hu
  unfold quadraticPenalty at hle
  apply (le_div_iff₀' hρ).mpr
  linarith only [hle, hb u]

variable {w : ℕ → ℝ} {x : ℕ → X}

/-- Any selection of global minimizers has nonincreasing violation for strictly
increasing weights. No uniqueness assumption is needed. -/
theorem penalty_violation_antitone (hw : StrictMono w)
    (hx : ∀ n, IsMinOn (quadraticPenalty f h (w n)) univ (x n)) :
    Antitone fun n => ‖h (x n)‖ :=
  antitone_nat_of_succ_le fun n => penalty_violation_le (hw (Nat.lt_succ_self n)) (hx n) (hx _)

/-- Diverging positive weights force the residual itself to tend to zero. -/
theorem penalty_residual_tendsto (hb : ∀ y, b ≤ f y) (hz : h z = 0)
    (hw : ∀ n, 0 < w n) (ht : Tendsto w atTop atTop)
    (hx : ∀ n, IsMinOn (quadraticPenalty f h (w n)) univ (x n)) :
    Tendsto (fun n => h (x n)) atTop (𝓝 0) := by
  have hs := squeeze_zero (fun n => sq_nonneg ‖h (x n)‖)
    (fun n => penalty_violation_sq_le hb hz (hw n) (hx n)) (ht.const_div_atTop _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- Each convergent subsequence of exact solves limits to a feasible global minimizer. -/
theorem penalty_cluster_minimizer [TopologicalSpace X] (hf : Continuous f) (hh : Continuous h)
    (hb : ∀ y, b ≤ f y) (hz : h z = 0) (hw : ∀ n, 0 < w n) (ht : Tendsto w atTop atTop)
    (hx : ∀ n, IsMinOn (quadraticPenalty f h (w n)) univ (x n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p : X} (hp : Tendsto (x ∘ φ) atTop (𝓝 p)) :
    p ∈ minimizers f {y | h y = 0} := by
  have hr := penalty_residual_tendsto hb hz hw ht hx
  refine ⟨tendsto_nhds_unique ((hh.tendsto p).comp hp) (hr.comp hφ.tendsto_atTop), ?_⟩
  intro y hy
  apply le_of_tendsto' ((hf.tendsto p).comp hp)
  intro n
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos (hw (φ n))).le (sq_nonneg _))).trans
    (quadraticPenalty_le_of_feasible hy (hx (φ n)))

end Optimlib
