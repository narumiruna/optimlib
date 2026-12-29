/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv

/-!
# Scalar smoothing of the negative part

`IsNegSmoothing` states Assumption 2.1(a) of Nguyen, Alcantara, Hao and Chen (2025, p. 42).
Part (b) as printed asks for a decreasing derivative. Even a nonincreasing derivative
is incompatible with (a). The square-root example instead has nonincreasing function
values, as used in the paper's argument.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

/-- A positive, jointly continuously differentiable smoothing of the negative part. -/
structure IsNegSmoothing (φ : ℝ → ℝ → ℝ) : Prop where
  positive : ∀ μ, 0 < μ → ∀ t, 0 < φ μ t
  smooth : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 1 (fun q : ℝ × ℝ => φ q.1 q.2) p
  tendsto : ∀ t, Tendsto (fun μ => φ μ t) (𝓝[>] 0) (𝓝 (max (-t) 0))

/-- An antitone derivative would give concavity for every positive parameter.
The midpoint inequality at `-1` and `1` fails in the limit. -/
theorem IsNegSmoothing.not_antitone_deriv {φ : ℝ → ℝ → ℝ} (h : IsNegSmoothing φ) :
    ¬ ∀ μ, 0 < μ → Antitone (deriv (φ μ)) := by
  intro ha
  have hmid : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (φ μ (-1) + φ μ 1) / 2 ≤ φ μ 0 := by
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hd : Differentiable ℝ (φ μ) := fun t =>
      ((h.smooth (μ, t) hμ).differentiableAt one_ne_zero).comp t
        ((differentiableAt_const μ).prodMk differentiableAt_id)
    have hc := ((ha μ hμ).antitoneOn _).concaveOn_of_deriv convex_univ
      hd.continuous.continuousOn hd.differentiableOn
    have hm := hc.2 (Set.mem_univ (-1)) (Set.mem_univ 1)
      one_half_pos.le one_half_pos.le (add_halves 1)
    norm_num [smul_eq_mul] at hm
    linarith only [hm]
  have hle := le_of_tendsto_of_tendsto (((h.tendsto (-1)).add (h.tendsto 1)).div_const 2)
    (h.tendsto 0) hmid
  norm_num at hle

/-- Square-root smoothing of the negative part. -/
def sqrtNegSmoothing (μ t : ℝ) : ℝ :=
  (Real.sqrt (t ^ 2 + 4 * μ ^ 2) - t) / 2

/-- At the kink the smoothing error equals the parameter. -/
theorem sqrtNegSmoothing_zero (μ : ℝ) (hμ : 0 < μ) : sqrtNegSmoothing μ 0 = μ := by
  simp [sqrtNegSmoothing, show 4 * μ ^ 2 = (2 * μ) ^ 2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ 2 * μ)]

/-- The approximation lies above the negative part with uniform error at most `μ`. -/
theorem sqrtNegSmoothing_bounds (μ : ℝ) (hμ : 0 < μ) (t : ℝ) :
    max (-t) 0 ≤ sqrtNegSmoothing μ t ∧ sqrtNegSmoothing μ t ≤ max (-t) 0 + μ := by
  have hlo : |t| ≤ Real.sqrt (t ^ 2 + 4 * μ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hhi : Real.sqrt (t ^ 2 + 4 * μ ^ 2) ≤ |t| + 2 * μ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [sq_abs t, mul_nonneg (abs_nonneg t) hμ.le]⟩
  have heq : |t| - t = 2 * max (-t) 0 := by
    rw [abs_sub_eq_two_nsmul_negPart, two_nsmul, negPart_def, two_mul]
  unfold sqrtNegSmoothing
  constructor <;> linarith only [hlo, hhi, heq]

/-- Square-root smoothing satisfies positivity, joint smoothness and the right limit. -/
theorem isNegSmoothing_sqrtNegSmoothing : IsNegSmoothing sqrtNegSmoothing where
  positive μ hμ t := by
    refine div_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt ?_)) two_pos
    exact lt_add_of_pos_right _ (by positivity)
  smooth p hp := by
    unfold sqrtNegSmoothing
    fun_prop (disch := positivity)
  tendsto t := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := hid.const_add (max (-t) 0)
    rw [add_zero] at ht
    have hpos : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
    obtain ⟨hlo, hhi⟩ := eventually_and.mp (hpos.mono fun μ hμ => sqrtNegSmoothing_bounds μ hμ t)
    exact tendsto_const_nhds.squeeze' ht hlo hhi

/-- For each positive parameter the function values are antitone in the scalar argument. -/
theorem antitone_sqrtNegSmoothing (μ : ℝ) (hμ : 0 < μ) : Antitone (sqrtNegSmoothing μ) := by
  intro x y hxy
  have hx := isNegSmoothing_sqrtNegSmoothing.positive μ hμ x
  unfold sqrtNegSmoothing at hx ⊢
  have h : Real.sqrt (y ^ 2 + 4 * μ ^ 2) ≤ Real.sqrt (x ^ 2 + 4 * μ ^ 2) + (y - x) := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hxy), ?_⟩
    have hs : x ≤ Real.sqrt (x ^ 2 + 4 * μ ^ 2) := by linarith only [hx]
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 4 * μ ^ 2),
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy)]
  linarith only [h]

end Optimlib
