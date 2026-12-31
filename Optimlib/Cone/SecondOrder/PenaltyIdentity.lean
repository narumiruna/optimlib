module

public import Optimlib.Cone.SecondOrder.PowerPenalty
public import Optimlib.Cone.SecondOrder.Projection
public import Optimlib.Cone.SecondOrder.Complementarity

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {μ α : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "V" => WithLp 2 (ℝ × H)

theorem sqrtNegSmoothing_mul_add_sq (μ t : ℝ) :
    t * sqrtNegSmoothing μ t + (sqrtNegSmoothing μ t) ^ 2 = μ ^ 2 := by
  unfold sqrtNegSmoothing
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 4 * μ ^ 2)]

theorem inner_sqrtPenalty_add_norm_sq (μ : ℝ) (x : V) :
    ⟪x, socPowerPenalty sqrtNegSmoothing μ 1 x⟫ +
      ‖socPowerPenalty sqrtNegSmoothing μ 1 x‖ ^ 2 = μ ^ 2 := by
  rw [inner_socPowerPenalty, norm_socPowerPenalty_sq, Real.rpow_one, Real.rpow_one]
  linarith only [sqrtNegSmoothing_mul_add_sq μ (socLambdaMin x),
    sqrtNegSmoothing_mul_add_sq μ (socLambdaMax x)]

theorem add_sqrtPenalty_mem (hμ : 0 < μ) (x : V) :
    x + socPowerPenalty sqrtNegSmoothing μ 1 x ∈ secondOrderCone H := by
  have hn (t : ℝ) : 0 ≤ t + sqrtNegSmoothing μ t :=
    neg_le_iff_add_nonneg'.mp ((le_max_left _ _).trans (sqrtNegSmoothing_bounds μ hμ t).1)
  have he : x + socPowerPenalty sqrtNegSmoothing μ 1 x =
      socSpectralMap (fun t => t + sqrtNegSmoothing μ t) x := by
    unfold socPowerPenalty
    conv_lhs => lhs; rw [soc_spectral_decomposition x]
    simp only [socSpectralMap, Real.rpow_one, add_smul, add_add_add_comm]
  rw [he]
  exact socSpectralMap_mem _ hn x

theorem socComplementarity_sqrtPenalty_le (hμ : 0 < μ) (hα : 0 < α) {p b : V}
    (hp : (p, b) ∈ socComplementaritySet H) (x : V) :
    ⟪p - x, b - α • socPowerPenalty sqrtNegSmoothing μ 1 x⟫ ≤ α * μ ^ 2 + ‖b‖ ^ 2 / (4 * α) := by
  have ha := (mem_secondOrderCone_iff_inner_nonneg H p).mp hp.1 _
    (socPowerPenalty_mem isNegSmoothing_sqrtNegSmoothing hμ 1 x)
  have hb := (mem_secondOrderCone_iff_inner_nonneg H _).mp (add_sqrtPenalty_mem hμ x) b hp.2.1
  have hc : ⟪p, b⟫ = 0 := hp.2.2
  change 0 ≤ ⟪p, socPowerPenalty sqrtNegSmoothing μ 1 x⟫ at ha
  rw [inner_add_left] at hb
  let r := ‖socPowerPenalty sqrtNegSmoothing μ 1 x‖
  have hy : r * ‖b‖ - α * r ^ 2 ≤ ‖b‖ ^ 2 / (4 * α) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * α)).mpr
    nlinarith only [sq_nonneg (2 * α * r - ‖b‖)]
  dsimp only [r] at hy
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hc, real_inner_smul_right,
    real_inner_smul_right]
  linarith only [hy, mul_nonneg hα.le ha, hb, real_inner_le_norm (socPowerPenalty sqrtNegSmoothing μ 1 x) b,
    congrArg (fun t : ℝ => α * t) (inner_sqrtPenalty_add_norm_sq μ x)]

end Optimlib
