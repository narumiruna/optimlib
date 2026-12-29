/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Convergence
public import Optimlib.Analysis.Descent
public import Optimlib.Problem.NearestPoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Projected gradient descent

Each update minimizes half the squared distance to the unconstrained gradient step.
Closedness ensures that the updates exist. Given a sequence of updates, convexity
and smoothness on the feasible set suffice for the last-iterate bound.
-/

public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {S : Set H} {f : H → ℝ} {a b p : H} {x : ℕ → H} {t : ℝ} {L : ℝ≥0}

/-- A feasible initial point and a closed convex set give a sequence of projected steps
for any fixed step size. -/
theorem exists_projectedGradient (f : H → ℝ) (t : ℝ) (hcl : IsClosed S) (hc : Convex ℝ S)
    (ha : a ∈ S) : ∃ x : ℕ → H, x 0 = a ∧ ∀ i,
      x (i + 1) ∈ minimizers (halfSquaredDist (x i - t • gradient f (x i))) S := by
  choose step hstep using fun y =>
    (existsUnique_nearestPoint ⟨a, ha⟩ hcl hc (y - t • gradient f y)).exists
  refine ⟨fun i => step^[i] a, rfl, fun i => ?_⟩
  simpa only [Nat.add_one, Function.iterate_succ_apply'] using hstep (step^[i] a)

/-- Every projected iterate is feasible, including the given initial point. -/
theorem projectedGradient_mem (hx : x 0 ∈ S)
    (hstep : ∀ i, x (i + 1) ∈ minimizers (halfSquaredDist (x i - t • gradient f (x i))) S) :
    ∀ i, x i ∈ S
  | 0 => hx
  | i + 1 => (hstep i).1

/-- A projected gradient step of size `1 / L` bounds the new objective gap to any
feasible point by the decrease in a squared-distance potential. -/
theorem projectedGradient_step_le (hc : ConvexOn ℝ S f)
    (hd : ∀ y ∈ S, DifferentiableAt ℝ f y) (hlip : LipschitzOnWith L (gradient f) S)
    (hL : 0 < L) (ha : a ∈ S) (hp : p ∈ S)
    (hstep : b ∈ minimizers (halfSquaredDist (a - (L : ℝ)⁻¹ • gradient f a)) S) :
    f b - f p ≤ (L : ℝ) / 2 * ‖a - p‖ ^ 2 - (L : ℝ) / 2 * ‖b - p‖ ^ 2 := by
  obtain ⟨hb, hvi⟩ := (mem_minimizers_halfSquaredDist_iff hc.1 _ _).mp hstep
  have hs := hc.1.segment_subset ha hb
  have hu := descent_lemma (fun y hy => hd y (hs hy)) (hlip.mono hs)
  have hl := add_inner_gradient_le_of_convexOn hc ha hp (hd a ha)
  have h := mul_nonneg (NNReal.coe_pos.mpr hL).le (hvi p hp)
  rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left, real_inner_smul_left,
    mul_add, ← mul_assoc, mul_inv_cancel₀ (NNReal.coe_pos.mpr hL).ne', one_mul] at h
  rw [norm_sub_rev a p, norm_sub_rev b p, ← sub_add_sub_cancel p b a,
    add_comm (p - b), norm_add_sq_real]
  simp only [inner_sub_right] at h hu hl ⊢
  linarith only [h, hu, hl]

/-- From a feasible start, the objective gap after `k > 0` projected steps is at most
`L ‖x₀ - p‖² / (2k)` for any minimizer `p`. -/
theorem projectedGradient_gap_le (hc : ConvexOn ℝ S f)
    (hd : ∀ y ∈ S, DifferentiableAt ℝ f y) (hlip : LipschitzOnWith L (gradient f) S)
    (hL : 0 < L) (hp : p ∈ minimizers f S) (hx : x 0 ∈ S)
    (hstep : ∀ i, x (i + 1) ∈ minimizers
      (halfSquaredDist (x i - (L : ℝ)⁻¹ • gradient f (x i))) S) {k : ℕ} (hk : 0 < k) :
    f (x k) - f p ≤ (L : ℝ) * ‖x 0 - p‖ ^ 2 / (2 * k) := by
  have hmem := projectedGradient_mem hx hstep
  have hanti : Antitone fun i => f (x i) - f p := by
    apply antitone_nat_of_succ_le
    intro i
    have h := projectedGradient_step_le hc hd hlip hL (hmem i) (hmem i) (hstep i)
    rw [sub_self, norm_zero] at h
    linarith only [h, show 0 ≤ (L : ℝ) / 2 * ‖x (i + 1) - x i‖ ^ 2 by positivity]
  refine (le_div_of_telescope_of_antitone (v := fun i => (L : ℝ) / 2 * ‖x i - p‖ ^ 2)
    (b := 0) hk (by positivity) hanti (fun i _ =>
      projectedGradient_step_le hc hd hlip hL (hmem i) hp.1 (hstep i))).trans_eq ?_
  ring

/-- Unconstrained gradient descent is projected gradient descent on the whole space. -/
theorem gradientDescent_gap_le (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hL : 0 < L) (hp : p ∈ minimizers f Set.univ)
    (hstep : ∀ i, x (i + 1) = x i - (L : ℝ)⁻¹ • gradient f (x i)) {k : ℕ} (hk : 0 < k) :
    f (x k) - f p ≤ (L : ℝ) * ‖x 0 - p‖ ^ 2 / (2 * k) := by
  refine projectedGradient_gap_le hc (fun y _ => hd y) hlip.lipschitzOnWith hL hp
    (Set.mem_univ _) (fun i => ?_) hk
  rw [hstep, mem_minimizers_halfSquaredDist_iff hc.1]
  simp

/-- The gradient of the nearest-point objective is the displacement from the target. -/
theorem hasGradientAt_halfSquaredDist (z a : H) :
    HasGradientAt (halfSquaredDist z) (a - z) a := by
  rw [hasGradientAt_iff_hasFDerivAt]
  unfold halfSquaredDist
  simp only [div_eq_mul_inv]
  refine (((hasFDerivAt_id (𝕜 := ℝ) a).sub_const z).norm_sq.mul_const _).congr_fderiv ?_
  ext y
  simp [two_smul]
  ring

/-- For the nearest-point problem a single unit step projects the target `z`,
independently of the starting point `a`. -/
theorem projectedGradient_halfSquaredDist_iff (z a b : H) :
    b ∈ minimizers (halfSquaredDist (a - (1 : ℝ) • gradient (halfSquaredDist z) a)) S ↔
      b ∈ minimizers (halfSquaredDist z) S := by
  rw [(hasGradientAt_halfSquaredDist z a).gradient, one_smul, sub_sub_cancel]

end Optimlib
