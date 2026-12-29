/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.SpectralSemismoothGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Module

/-!
# Linearization error for SOC spectral maps

For a differentiability point `y`, use its derivative on the displacement
from a fixed `x`. On the axis the error consists exactly of scalar errors.
Off the axis the moving frames add a uniformly quadratic error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Metric NormedSpace Set
open scoped ENat NNReal Topology

namespace Optimlib

private def backwardError {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (x y : X) : Y :=
  g y - g x - fderiv ℝ g y (y - x)

section Smooth

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y} {x : X}
  {φ : X → ℝ} {f : ℝ → ℝ}

private theorem quadratic_error (hg : ContDiffAt ℝ 2 g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖backwardError g x y‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  obtain ⟨C, s, hs, hl⟩ := hd.exists_lipschitzOnWith
  have he : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem hs he)
  refine ⟨C, C.coe_nonneg, ?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hseg := (convex_ball x r).segment_subset hy (mem_ball_self hr)
  have hb (z : X) (hz : z ∈ segment ℝ y x) :
      ‖fderiv ℝ g z - fderiv ℝ g y‖ ≤ (C : ℝ) * ‖x - y‖ :=
    (hl.norm_sub_le (h (hseg hz)).1 (h hy).1).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) C.coe_nonneg)
  have hm := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (h (hseg hz)).2) hb (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [norm_sub_rev x, mul_assoc, ← sq, ← norm_neg (g x - g y - _),
    ← neg_sub y x, map_neg] at hm
  convert hm using 2
  unfold backwardError
  abel

-- At the displaced value use the tangent affine function to f. Its two
-- coefficients multiply the smooth maps φ • g and g.
private theorem backwardError_weighted {y : X} (hf : DifferentiableAt ℝ f (φ y))
    (hφ : DifferentiableAt ℝ φ y) (hg : DifferentiableAt ℝ g y) :
    backwardError ((f ∘ φ) • g) x y - backwardError f (φ x) (φ y) • g x =
      deriv f (φ y) • backwardError (φ • g) x y +
      (f (φ y) - deriv f (φ y) * φ y) • backwardError g x y := by
  unfold backwardError
  rw [fderiv_smul (hf.comp y hφ) hg, fderiv_smul hφ hg, fderiv_comp y hf hφ]
  simp [fderiv_eq_smul_deriv]
  module

private theorem weighted_quadratic_error (hφ : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 g x)
    {K : ℝ≥0} {s : Set ℝ} (hl : LipschitzOnWith K f s) (hs : s ∈ 𝓝 (φ x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (φ y) →
      DifferentiableAt ℝ ((f ∘ φ) • g) y ∧
      ‖backwardError ((f ∘ φ) • g) x y - backwardError f (φ x) (φ y) • g x‖ ≤
        C * ‖y - x‖ ^ 2 := by
  obtain ⟨A, hA, ha⟩ := quadratic_error (hφ.smul hg)
  obtain ⟨B, hB, hb⟩ := quadratic_error hg
  let M := ‖f (φ x)‖ + (K : ℝ) * ‖φ x‖ + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hc : ContinuousAt (fun y => ‖f (φ y)‖ + (K : ℝ) * ‖φ y‖) x :=
    ((hl.continuousOn.continuousAt hs).comp hφ.continuousAt).norm.add
      (continuousAt_const.mul hφ.continuousAt.norm)
  have hd : ∀ᶠ y in 𝓝 x, s ∈ 𝓝 (φ y) :=
    hφ.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr hs)
  refine ⟨K * A + M * B, by positivity, ?_⟩
  filter_upwards [ha, hb, hd, hc.eventually_lt continuousAt_const (lt_add_one _),
    hφ.eventually (by simp), hg.eventually (by simp)] with y hy hz hs' hm hp hq hf
  have hp' := hp.differentiableAt (by norm_num)
  have hq' := hq.differentiableAt (by norm_num)
  refine ⟨(hf.comp y hp').smul hq', ?_⟩
  have hK := norm_deriv_le_of_lipschitzOn hs' hl
  have ht : ‖f (φ y) - deriv f (φ y) * φ y‖ ≤ M := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK (norm_nonneg _))).trans hm.le
  rw [backwardError_weighted hf hp' hq', add_mul, mul_assoc, mul_assoc M]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul hK hy (norm_nonneg _) K.coe_nonneg
  · rw [norm_smul]
    exact mul_le_mul ht hz (norm_nonneg _) hM

end Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

variable {f : ℝ → ℝ} {x y : WithLp 2 (ℝ × E)}

private theorem axis_error (hx : x.snd = 0) (hy : DifferentiableAt ℝ (socSpectralMap f) y) :
    backwardError (socSpectralMap f) x y =
      backwardError f (socLambdaMin x) (socLambdaMin y) • socFrameMin (normalize y.snd) +
      backwardError f (socLambdaMax x) (socLambdaMax y) • socFrameMax (normalize y.snd) := by
  have h₁ := (differentiableAt_of_socSpectralMap hy (.inl rfl)).hasFDerivAt.hasLineDerivAt
    (socLambdaMin y - socLambdaMin x)
  have h₂ := (differentiableAt_of_socSpectralMap hy (.inr rfl)).hasFDerivAt.hasLineDerivAt
    (socLambdaMax y - socLambdaMax x)
  have h := hy.hasFDerivAt.hasLineDerivAt (y - x)
  unfold HasLineDerivAt at h₁ h₂ h
  have he := (h₁.smul_const (socFrameMin (normalize y.snd))).add
    (h₂.smul_const (socFrameMax (normalize y.snd)))
  have hd : fderiv ℝ (socSpectralMap f) y (y - x) =
      fderiv ℝ f (socLambdaMin y) (socLambdaMin y - socLambdaMin x) •
        socFrameMin (normalize y.snd) +
      fderiv ℝ f (socLambdaMax y) (socLambdaMax y - socLambdaMax x) •
        socFrameMax (normalize y.snd) := by
    apply h.unique (he.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have hpos : 0 < 1 + t := by linarith
    rw [show y + t • (y - x) = x + (1 + t) • (y - x) by module,
      socSpectralMap_axis_add_smul _ hx _ hpos]
    simp only [Pi.add_apply, WithLp.sub_snd, hx, sub_zero, socLambdaMin, socLambdaMax,
      WithLp.sub_fst, norm_zero, add_zero, smul_eq_mul]
    congr 3 <;> ring
  have heq : socSpectralMap f x = f (socLambdaMin x) • socFrameMin (normalize y.snd) +
      f (socLambdaMax x) • socFrameMax (normalize y.snd) := by
    simp [socSpectralMap, socLambdaMin, socLambdaMax, hx, socFrame_eq_weights]
  unfold backwardError
  rw [heq, hd, socSpectralMap]
  module

/-- At differentiability points, the linearization error of a spectral map
is bounded by the sum of the scalar errors and a quadratic term. The bound
does not require differentiability throughout a neighborhood. -/
theorem socSpectralMap_fderiv_remainder {K L : ℝ≥0} {s t : Set ℝ}
    (hmin : LipschitzOnWith K f s) (hs : s ∈ 𝓝 (socLambdaMin x))
    (hmax : LipschitzOnWith L f t) (ht : t ∈ 𝓝 (socLambdaMax x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (socSpectralMap f) y →
      ‖socSpectralMap f y - socSpectralMap f x - fderiv ℝ (socSpectralMap f) y (y - x)‖ ≤
        ‖f (socLambdaMin y) - f (socLambdaMin x) -
          fderiv ℝ f (socLambdaMin y) (socLambdaMin y - socLambdaMin x)‖ +
        ‖f (socLambdaMax y) - f (socLambdaMax x) -
          fderiv ℝ f (socLambdaMax y) (socLambdaMax y - socLambdaMax x)‖ +
        C * ‖y - x‖ ^ 2 := by
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (socSpectralMap f) y →
    ‖backwardError (socSpectralMap f) x y‖ ≤
    ‖backwardError f (socLambdaMin x) (socLambdaMin y)‖ +
    ‖backwardError f (socLambdaMax x) (socLambdaMax y)‖ + C * ‖y - x‖ ^ 2
  by_cases hx : x.snd = 0
  · refine ⟨0, le_rfl, .of_forall fun y hy => ?_⟩
    rw [axis_error hx hy, zero_mul, add_zero]
    exact norm_socFrame_combination_le _ _ _
  obtain ⟨h₁, h₂, hg₁, hg₂⟩ := contDiffAt_socSpectralData hx (n := 2)
  obtain ⟨A, hA, ha⟩ := weighted_quadratic_error h₁ hg₁ hmin hs
  obtain ⟨B, hB, hb⟩ := weighted_quadratic_error h₂ hg₂ hmax ht
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [ha, hb] with y hy hz hd
  obtain ⟨hd₁, ha'⟩ := hy (differentiableAt_of_socSpectralMap hd (.inl rfl))
  obtain ⟨hd₂, hb'⟩ := hz (differentiableAt_of_socSpectralMap hd (.inr rfl))
  let F₁ := (f ∘ socLambdaMin (E := E)) • fun z : V => socFrameMin (normalize z.snd)
  let F₂ := (f ∘ socLambdaMax (E := E)) • fun z : V => socFrameMax (normalize z.snd)
  have he : backwardError (socSpectralMap f) x y =
      backwardError F₁ x y + backwardError F₂ x y := by
    change backwardError (F₁ + F₂) x y = _
    unfold backwardError
    rw [fderiv_add hd₁ hd₂]
    simp only [Pi.add_apply]
    change _ - (fderiv ℝ F₁ y (y - x) + fderiv ℝ F₂ y (y - x)) = _
    abel
  let r₁ := backwardError f (socLambdaMin x) (socLambdaMin y)
  let r₂ := backwardError f (socLambdaMax x) (socLambdaMax y)
  let p := r₁ • socFrameMin (normalize x.snd) + r₂ • socFrameMax (normalize x.snd)
  have hr : ‖backwardError (socSpectralMap f) x y - p‖ ≤ (A + B) * ‖y - x‖ ^ 2 := by
    rw [he]
    unfold p
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ha' hb')
  exact (norm_le_norm_sub_add _ p).trans (by
    rw [add_comm]
    exact add_le_add (norm_socFrame_combination_le _ _ _) hr)

end Optimlib
