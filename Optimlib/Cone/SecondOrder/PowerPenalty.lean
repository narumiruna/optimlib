/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Smoothing
public import Optimlib.Cone.SecondOrder.Spectral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Spectral power penalty on one second-order cone

We prove the pointwise limit and cone membership for (9) of Nguyen, Alcantara,
Hao and Chen (2025, p. 43). The pairing bound uses antitone *values* of the
smoothing, as in the argument on p. 46, not an antitone derivative.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {φ : ℝ → ℝ → ℝ} {μ σ : ℝ}

local notation "V" => WithLp 2 (ℝ × E)

/-- Apply the real power of a smoothed negative part to both spectral values. -/
def socPowerPenalty (φ : ℝ → ℝ → ℝ) (μ σ : ℝ) (x : V) : V :=
  socSpectralMap (fun t => φ μ t ^ σ) x

/-- On the scalar axis no choice of unit vector in `E` is needed. -/
theorem socPowerPenalty_of_snd_eq_zero (φ : ℝ → ℝ → ℝ) (μ σ : ℝ) (x : V)
    (hx : x.snd = 0) :
    socPowerPenalty φ μ σ x = WithLp.toLp 2 (φ μ x.fst ^ σ, (0 : E)) :=
  socSpectralMap_of_snd_eq_zero (fun t => φ μ t ^ σ) x hx

/-- Pointwise convergence to the spectral power of the negative part. -/
theorem tendsto_socPowerPenalty (hφ : IsNegSmoothing φ) (hσ : 0 < σ) (x : V) :
    Tendsto (fun μ => socPowerPenalty φ μ σ x) (𝓝[>] 0)
      (𝓝 (socSpectralMap (fun t => max (-t) 0 ^ σ) x)) := by
  have h (t : ℝ) := (hφ.tendsto t).rpow_const (.inr hσ.le)
  exact ((h (socLambdaMin x)).smul_const (socFrameMin (NormedSpace.normalize x.snd))).add
    ((h (socLambdaMax x)).smul_const (socFrameMax (NormedSpace.normalize x.snd)))

/-- Positivity of the smoothing gives cone membership for any real exponent. -/
theorem socPowerPenalty_mem (hφ : IsNegSmoothing φ) (hμ : 0 < μ) (σ : ℝ) (x : V) :
    socPowerPenalty φ μ σ x ∈ secondOrderCone E :=
  socSpectralMap_mem_secondOrderCone (fun t => φ μ t ^ σ) x
    (Real.rpow_nonneg (hφ.positive μ hμ _).le σ) (Real.rpow_nonneg (hφ.positive μ hμ _).le σ)

/-- The squared norm is the mean square of the two powered values. -/
theorem norm_socPowerPenalty_sq (φ : ℝ → ℝ → ℝ) (μ σ : ℝ) (x : V) :
    ‖socPowerPenalty φ μ σ x‖ ^ 2 =
      ((φ μ (socLambdaMin x) ^ σ) ^ 2 + (φ μ (socLambdaMax x) ^ σ) ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, ← socJordanProduct_fst]
  change (socSquare (socPowerPenalty φ μ σ x)).fst = _
  rw [← socSpectralMap_sq, socPowerPenalty, socSpectralMap_comp, socSpectralMap,
    socFrame_linear_combination]
  rfl

/-- The first coordinate controls the weight of the smaller spectral value. -/
theorem socPowerPenalty_min_le (hφ : IsNegSmoothing φ) (hμ : 0 < μ) (σ : ℝ) (x : V) :
    φ μ (socLambdaMin x) ^ σ ≤ 2 * ‖socPowerPenalty φ μ σ x‖ := by
  have h : (socPowerPenalty φ μ σ x).fst ≤ ‖socPowerPenalty φ μ σ x‖ :=
    (le_abs_self _).trans (WithLp.norm_fst_le ℝ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h two_pos.le)
  rw [socPowerPenalty, socSpectralMap, socFrame_linear_combination, WithLp.toLp_fst,
    mul_div_cancel₀ _ two_ne_zero]
  exact le_add_of_nonneg_right (Real.rpow_nonneg (hφ.positive μ hμ _).le σ)

/-- The pairing with the input is the mean of the two scalar pairings. -/
theorem inner_socPowerPenalty (φ : ℝ → ℝ → ℝ) (μ σ : ℝ) (x : V) :
    ⟪x, socPowerPenalty φ μ σ x⟫ =
      (socLambdaMin x * φ μ (socLambdaMin x) ^ σ +
       socLambdaMax x * φ μ (socLambdaMax x) ^ σ) / 2 := by
  have hn : ⟪x.snd, NormedSpace.normalize x.snd⟫ = ‖x.snd‖ := by
    rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_mul_norm]
    by_cases h : ‖x.snd‖ = 0
    · simp [h]
    · exact inv_mul_cancel_left₀ h _
  rw [socPowerPenalty, socSpectralMap, socFrame_linear_combination, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, Real.inner_apply, real_inner_smul_right, hn,
    socLambdaMin, socLambdaMax]
  ring

omit [InnerProductSpace ℝ E] in
private theorem mean_abs_socLambda_le_norm (x : V) :
    (|socLambdaMin x| + |socLambdaMax x|) / 2 ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, socLambdaMin, socLambdaMax]
  nlinarith only [sq_nonneg (|x.fst - ‖x.snd‖| - |x.fst + ‖x.snd‖|),
    sq_abs (x.fst - ‖x.snd‖), sq_abs (x.fst + ‖x.snd‖)]

/-- Antitone values bound the positive contributions. Negative spectral values
contribute nonpositive terms, irrespective of the size of the smoothing there. -/
theorem inner_socPowerPenalty_le (hφ : IsNegSmoothing φ) (ha : Antitone (φ μ))
    (hμ : 0 < μ) (hσ : 0 < σ) (x : V) :
    ⟪x, socPowerPenalty φ μ σ x⟫ ≤ ‖x‖ * (φ μ 0 ^ σ) := by
  have h0 := Real.rpow_nonneg (hφ.positive μ hμ 0).le σ
  have h (t : ℝ) : t * φ μ t ^ σ ≤ |t| * φ μ 0 ^ σ := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hφ.positive μ hμ t).le (ha ht) hσ.le) ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht.le
        (Real.rpow_nonneg (hφ.positive μ hμ t).le σ)).trans (mul_nonneg (abs_nonneg _) h0)
  rw [inner_socPowerPenalty]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mean_abs_socLambda_le_norm x) h0)
  rw [div_mul_eq_mul_div, add_mul]
  exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) two_pos.le

end Optimlib
