/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples

section PowerPenalty

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)
local notation "Ray" => EuclideanSpace ℝ (Fin 0)

/-- The scalar ray has no unit vector in the second coordinate. -/
theorem powerPenalty_fin_zero (μ σ : ℝ) (z : WithLp 2 (ℝ × Ray)) :
    socPowerPenalty sqrtNegSmoothing μ σ z =
      WithLp.toLp 2 (sqrtNegSmoothing μ z.fst ^ σ, 0) :=
  socPowerPenalty_of_snd_eq_zero _ _ _ _ (Subsingleton.elim _ _)

/-- At power one a positive scalar input has strictly positive pairing. -/
theorem powerPenalty_positive :
    ⟪vec (3, 0), socPowerPenalty sqrtNegSmoothing 2 1 (vec (3, 0))⟫ = 3 := by
  rw [inner_socPowerPenalty]
  norm_num [socLambdaMin, socLambdaMax, sqrtNegSmoothing, Real.sqrt_eq_rpow]

/-- The two smoothed values are `4` and `1`, so their square roots are `2` and `1`. -/
theorem powerPenalty_fractional :
    let x := vec (0, 3)
    let p := socPowerPenalty sqrtNegSmoothing 2 (1 / 2) x
    p ∈ secondOrderCone ℝ ∧ ⟪x, p⟫ = -3 / 2 ∧ ‖p‖ ^ 2 = 5 / 2 := by
  refine ⟨socPowerPenalty_mem isNegSmoothing_sqrtNegSmoothing two_pos _ _, ?_, ?_⟩
  · rw [inner_socPowerPenalty]
    norm_num [socLambdaMin, socLambdaMax, Real.norm_eq_abs, sqrtNegSmoothing, Real.sqrt_eq_rpow]
  · rw [norm_socPowerPenalty_sq]
    norm_num [socLambdaMin, socLambdaMax, Real.norm_eq_abs, sqrtNegSmoothing, Real.sqrt_eq_rpow]

/-- The negative pairing can violate an absolute-value version of the bound.
The penalty need not be a scalar multiple of the input. -/
theorem powerPenalty_negative_not_aligned :
    let x := vec (0, 8)
    let p := socPowerPenalty sqrtNegSmoothing 2 1 x
    ⟪x, p⟫ = -32 ∧ ‖x‖ * sqrtNegSmoothing 2 0 < |⟪x, p⟫| ∧ ¬ ∃ c : ℝ, p = c • x := by
  intro x p
  have hp : ⟪x, p⟫ = -32 := by
    unfold p
    rw [inner_socPowerPenalty]
    norm_num [x, socLambdaMin, socLambdaMax, Real.norm_eq_abs, sqrtNegSmoothing]
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [hp, sqrtNegSmoothing_zero 2 two_pos]
    have hx : ‖x‖ = 8 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)).mp
      norm_num [x, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    norm_num [hx]
  · rintro ⟨c, hc⟩
    have h := congrArg WithLp.fst hc
    simp only [p, socPowerPenalty, socSpectralMap, socFrame_linear_combination, WithLp.toLp_fst,
      WithLp.smul_fst, x, smul_zero, Real.rpow_one] at h
    have hpos := isNegSmoothing_sqrtNegSmoothing.positive 2 two_pos
    exact (half_pos (add_pos (hpos _) (hpos _))).ne' h

/-- The same parameter controls the pairing and the smaller spectral value. -/
theorem powerPenalty_sqrt_bounds (μ : ℝ) (hμ : 0 < μ) (x : V) :
    let p := socPowerPenalty sqrtNegSmoothing μ 1 x
    ⟪x, p⟫ ≤ ‖x‖ * μ ∧ sqrtNegSmoothing μ (socLambdaMin x) ≤ 2 * ‖p‖ := by
  constructor
  · simpa only [sqrtNegSmoothing_zero μ hμ, Real.rpow_one] using
      inner_socPowerPenalty_le isNegSmoothing_sqrtNegSmoothing (antitone_sqrtNegSmoothing μ hμ)
        hμ one_pos x
  · simpa only [Real.rpow_one] using
      socPowerPenalty_min_le isNegSmoothing_sqrtNegSmoothing hμ 1 x

/-- The negative scalar coordinate is reflected, not kept negative. -/
theorem powerPenalty_negative_limit :
    Tendsto (fun μ => socPowerPenalty sqrtNegSmoothing μ 1 (vec (-3, 0))) (𝓝[>] 0)
      (𝓝 (vec (3, 0))) := by
  have h := tendsto_socPowerPenalty isNegSmoothing_sqrtNegSmoothing one_pos (vec (-3, 0))
  rw [socSpectralMap_of_snd_eq_zero _ _ rfl] at h
  norm_num at h
  exact h

end PowerPenalty

end Optimlib.Examples

#print axioms Optimlib.socPowerPenalty
#print axioms Optimlib.socPowerPenalty_of_snd_eq_zero
#print axioms Optimlib.tendsto_socPowerPenalty
#print axioms Optimlib.socPowerPenalty_mem
#print axioms Optimlib.norm_socPowerPenalty_sq
#print axioms Optimlib.socPowerPenalty_min_le
#print axioms Optimlib.inner_socPowerPenalty
#print axioms Optimlib.inner_socPowerPenalty_le
#print axioms Optimlib.Examples.powerPenalty_fin_zero
#print axioms Optimlib.Examples.powerPenalty_positive
#print axioms Optimlib.Examples.powerPenalty_fractional
#print axioms Optimlib.Examples.powerPenalty_negative_not_aligned
#print axioms Optimlib.Examples.powerPenalty_sqrt_bounds
#print axioms Optimlib.Examples.powerPenalty_negative_limit
