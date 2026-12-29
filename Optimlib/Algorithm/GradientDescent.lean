/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Convergence
public import Optimlib.Analysis.Descent
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Gradient descent in a real Hilbert space

The orbit starts at index `0`. The estimates apply to any sequence satisfying the
update with step `1 / L`. A lower bound on the objective suffices for convergence of
the gradients to zero, not for optimality. Strong convexity gives a geometric gap
bound and convergence of the iterates to a given minimizer.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient descent from `x₀` with constant real step `t`. The estimates below
require differentiability, so that `gradient f` represents the derivative. -/
noncomputable def gradientDescent (f : H → ℝ) (t : ℝ) (x₀ : H) (k : ℕ) : H :=
  (fun y => y - t • gradient f y)^[k] x₀

@[simp] theorem gradientDescent_zero (f : H → ℝ) (t : ℝ) (x₀ : H) :
    gradientDescent f t x₀ 0 = x₀ := rfl

theorem gradientDescent_succ (f : H → ℝ) (t : ℝ) (x₀ : H) (k : ℕ) :
    gradientDescent f t x₀ (k + 1) =
      gradientDescent f t x₀ k - t • gradient f (gradientDescent f t x₀ k) :=
  Function.iterate_succ_apply' _ _ _

variable {f : H → ℝ} {x : ℕ → H} {L : ℝ≥0} {m b ε : ℝ} {k : ℕ}

/-- The initial point and the update determine all iterates. -/
theorem eq_gradientDescent_of_step {t : ℝ}
    (hstep : ∀ i, x (i + 1) = x i - t • gradient f (x i)) :
    x = gradientDescent f t (x 0) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [hstep, gradientDescent_succ, ih]

/-- The strong convexity lower model bounds the objective gap by a multiple of
the squared gradient norm. The comparison point `p` need not minimize `f`. -/
theorem mul_gap_le_norm_gradient_sq_of_strongConvexOn (hm : 0 < m)
    (hc : StrongConvexOn univ m f) {y : H} (hd : DifferentiableAt ℝ f y) (p : H) :
    2 * m * (f y - f p) ≤ ‖gradient f y‖ ^ 2 := by
  have h := add_inner_gradient_add_sq_le_of_strongConvexOn hc (mem_univ y) (mem_univ p) hd
  have hs := sq_nonneg ‖gradient f y + m • (p - y)‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hm.le] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left h hm.le]

variable (hd : Differentiable ℝ f) (hL : LipschitzWith L (gradient f)) (hpos : 0 < L)
  (hstep : ∀ i, x (i + 1) = x i - (L : ℝ)⁻¹ • gradient f (x i))

include hd hL hpos hstep

/-- The squared gradient norm is bounded by the decrease of the potential `2 L f`. -/
theorem gradientDescent_norm_gradient_sq_le (i : ℕ) :
    ‖gradient f (x i)‖ ^ 2 ≤ 2 * (L : ℝ) * f (x i) - 2 * (L : ℝ) * f (x (i + 1)) := by
  have h := gradient_step_le (x := x i) (t := (L : ℝ)⁻¹)
    (fun z _ => hd z) hL.lipschitzOnWith
  have hL' := NNReal.coe_pos.mpr hpos
  rw [mul_inv_cancel₀ hL'.ne'] at h
  rw [hstep, ← mul_sub, ← div_le_iff₀' (by positivity)]
  convert le_sub_comm.mp h using 1
  ring

/-! ## Lower-bounded objectives without convexity -/

section BoundedBelow

variable (hb : ∀ y, b ≤ f y)
include hb

/-- The smallest squared gradient norm among indices `0, …, k - 1` is at most
`2 L (f(x₀) - b) / k`. The lower bound `b` need not be attained. -/
theorem gradientDescent_min_norm_gradient_sq_le (hk : 0 < k) :
    (Finset.range k).inf' (Finset.nonempty_range_iff.mpr hk.ne')
      (fun i => ‖gradient f (x i)‖ ^ 2) ≤ 2 * (L : ℝ) * (f (x 0) - b) / k := by
  rw [Finset.inf'_le_iff, mul_sub]
  simpa only [Finset.mem_range] using exists_le_div_of_telescope
    (v := fun i => 2 * (L : ℝ) * f (x i)) (e := fun i => ‖gradient f (x i)‖ ^ 2)
    hk (mul_le_mul_of_nonneg_left (hb (x k)) (by positivity))
    (fun i _ => gradientDescent_norm_gradient_sq_le hd hL hpos hstep i)

/-- A sufficient number of steps to find a gradient of norm at most `ε`. -/
theorem gradientDescent_exists_norm_gradient_le (hk : 0 < k) (hε : 0 < ε)
    (hcount : 2 * (L : ℝ) * (f (x 0) - b) / ε ^ 2 ≤ k) :
    ∃ i < k, ‖gradient f (x i)‖ ≤ ε := by
  have h := le_epsilon_of_le_div hk (sq_pos_of_pos hε)
    (gradientDescent_min_norm_gradient_sq_le hd hL hpos hstep hb hk) hcount
  obtain ⟨i, hi, hi'⟩ := (Finset.inf'_le_iff _).mp h
  exact ⟨i, Finset.mem_range.mp hi, le_of_sq_le_sq hi' hε.le⟩

/-- All gradients tend to zero, not just a subsequence of best residuals.
This makes no assertion about convergence of the iterates or optimality. -/
theorem gradientDescent_tendsto_gradient :
    Tendsto (fun i => gradient f (x i)) atTop (𝓝 0) := by
  have h := tendsto_zero_of_telescope (v := fun i => 2 * (L : ℝ) * f (x i))
    (b := 2 * (L : ℝ) * b) (e := fun i => ‖gradient f (x i)‖ ^ 2)
    (fun i => mul_le_mul_of_nonneg_left (hb (x i)) (by positivity)) (fun _ => sq_nonneg _)
    (gradientDescent_norm_gradient_sq_le hd hL hpos hstep)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

end BoundedBelow

/-! ## Strongly convex objectives -/

variable (hm : 0 < m) (hc : StrongConvexOn univ m f)
include hm hc

/-- The geometric comparison bound holds from index zero. At `m = L` the
right-hand side vanishes after one step. -/
theorem gradientDescent_gap_le_geometric (hmL : m ≤ (L : ℝ)) (p : H) (k : ℕ) :
    f (x k) - f p ≤ (1 - m / (L : ℝ)) ^ k * (f (x 0) - f p) := by
  have hL' := NNReal.coe_pos.mpr hpos
  refine le_geom (u := fun i => f (x i) - f p)
    (sub_nonneg.mpr ((div_le_one hL').mpr hmL)) k fun i _ => ?_
  have h := (mul_gap_le_norm_gradient_sq_of_strongConvexOn hm hc (hd (x i)) p).trans
    (gradientDescent_norm_gradient_sq_le hd hL hpos hstep i)
  field_simp
  linarith only [h]

/-- A logarithmic step count for a positive initial gap and `0 < m < L`.
For a zero initial gap or `m = L`, use `gradientDescent_gap_le_geometric` directly. -/
theorem gradientDescent_gap_le_epsilon (hmL : m < (L : ℝ)) {p : H}
    (hgap : 0 < f (x 0) - f p) (hε : 0 < ε)
    (hcount : Real.log (ε / (f (x 0) - f p)) / Real.log (1 - m / (L : ℝ)) ≤ k) :
    f (x k) - f p ≤ ε := by
  have hL' := NNReal.coe_pos.mpr hpos
  exact le_epsilon_of_le_geometric (sub_pos.mpr ((div_lt_one hL').mpr hmL))
    (sub_lt_self _ (div_pos hm hL')) hgap hε
    (gradientDescent_gap_le_geometric hd hL hpos hstep hm hc hmL.le p k) hcount

variable (hmL : m ≤ (L : ℝ)) {p : H} (hp : IsMinOn f univ p)
include hmL hp

/-- At a minimizer the comparison gaps are nonnegative and tend to zero. -/
theorem gradientDescent_tendsto_gap : Tendsto (fun i => f (x i) - f p) atTop (𝓝 0) := by
  have hL' := NNReal.coe_pos.mpr hpos
  exact tendsto_zero_of_le_geometric (sub_nonneg.mpr ((div_le_one hL').mpr hmL))
    (sub_lt_self _ (div_pos hm hL')) (fun i => sub_nonneg.mpr (isMinOn_iff.mp hp _ (mem_univ _)))
    (gradientDescent_gap_le_geometric hd hL hpos hstep hm hc hmL p)

/-- Strong convexity converts convergence of the gaps into norm convergence of the iterates. -/
theorem gradientDescent_tendsto_of_strongConvexOn : Tendsto x atTop (𝓝 p) := by
  have hg := gradientDescent_tendsto_gap hd hL hpos hstep hm hc hmL hp
  have hzero : gradient f p = 0 := by
    rw [gradient, (hp.isLocalMin univ_mem).fderiv_eq_zero, map_zero]
  have hbound (i : ℕ) : ‖x i - p‖ ^ 2 ≤ (f (x i) - f p) / (m / 2) := by
    have h := add_inner_gradient_add_sq_le_of_strongConvexOn hc (mem_univ p)
      (mem_univ (x i)) (hd p)
    rw [hzero, inner_zero_left, add_zero] at h
    rw [le_div_iff₀' (by positivity)]
    exact le_sub_iff_add_le'.mpr h
  have h := squeeze_zero (fun i => sq_nonneg ‖x i - p‖) hbound
    (by simpa only [zero_div] using hg.div_const (m / 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

end Optimlib
