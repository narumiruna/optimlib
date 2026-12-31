module

public import Optimlib.Analysis.Averaged
public import Optimlib.Cone.SecondOrder.PowerPenalty
import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

set_option autoImplicit false

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

theorem norm_socSpectralMap_sq (f : ℝ → ℝ) (x : V) :
    ‖socSpectralMap f x‖ ^ 2 = (f (socLambdaMin x) ^ 2 + f (socLambdaMax x) ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, ← socJordanProduct_fst]
  change (socSquare (socSpectralMap f x)).fst = _
  rw [← socSpectralMap_sq, socSpectralMap_comp, socSpectralMap, socFrame_linear_combination]
  rfl

theorem norm_socSpectralMap_sub_sq (f : ℝ → ℝ) (x y : V) :
    ‖socSpectralMap f x - socSpectralMap f y‖ ^ 2 =
      let c := ⟪normalize x.snd, normalize y.snd⟫
      ((1 + c) * ((f (socLambdaMin x) - f (socLambdaMin y)) ^ 2 +
                  (f (socLambdaMax x) - f (socLambdaMax y)) ^ 2) +
       (1 - c) * ((f (socLambdaMin x) - f (socLambdaMax y)) ^ 2 +
                  (f (socLambdaMax x) - f (socLambdaMin y)) ^ 2)) / 4 := by
  rw [norm_sub_sq_real, norm_socSpectralMap_sq, norm_socSpectralMap_sq]
  simp only [socSpectralMap, socFrame_linear_combination, WithLp.prod_inner_apply,
    Real.inner_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem norm_normalize_le_one (u : E) : ‖normalize u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (norm_normalize hu).le

theorem lipschitzWith_one_socSpectralMap {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (socSpectralMap f : V → V) := by
  have h (a b : ℝ) : (f a - f b) ^ 2 ≤ (a - b) ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) (hf.norm_sub_le a b) 2
    simpa only [Real.norm_eq_abs, sq_abs, NNReal.coe_one, one_mul] using h'
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hc : |⟪normalize x.snd, normalize y.snd⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans <| by
      simpa only [one_mul] using mul_le_mul (norm_normalize_le_one x.snd)
        (norm_normalize_le_one y.snd) (norm_nonneg _) zero_le_one
  conv_rhs => rw [← socSpectralMap_id x, ← socSpectralMap_id y]
  rw [norm_socSpectralMap_sub_sq, norm_socSpectralMap_sub_sq]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (h _ _) (h _ _))
      (neg_le_iff_add_nonneg'.mp (abs_le.mp hc).1))
    (mul_le_mul_of_nonneg_left (add_le_add (h _ _) (h _ _))
      (sub_nonneg.mpr (abs_le.mp hc).2))) (by norm_num)

private theorem lipschitzWith_neg_sqrt_sq_add (μ : ℝ) :
    LipschitzWith 1 (fun t : ℝ => -Real.sqrt (t ^ 2 + 4 * μ ^ 2)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx : 0 ≤ x ^ 2 + 4 * μ ^ 2 := by positivity
  have hy : 0 ≤ y ^ 2 + 4 * μ ^ 2 := by positivity
  have h : x * y + 4 * μ ^ 2 ≤ Real.sqrt (x ^ 2 + 4 * μ ^ 2) * Real.sqrt (y ^ 2 + 4 * μ ^ 2) := by
    rw [← Real.sqrt_mul hx]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_nonneg (2 * μ * (x - y))]
  rw [dist_neg_neg, NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  nlinarith only [h, Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem isFirmlyNonexpansive_neg_socPowerPenalty_sqrtNegSmoothing (μ : ℝ) :
    IsFirmlyNonexpansive (fun x : V => -socPowerPenalty sqrtNegSmoothing μ 1 x) := by
  rw [isFirmlyNonexpansive_iff_reflection]
  convert lipschitzWith_one_socSpectralMap (E := E) (lipschitzWith_neg_sqrt_sq_add μ) using 1
  funext x
  conv_lhs => rhs; rw [soc_spectral_decomposition x]
  simp only [socPowerPenalty, socSpectralMap, Real.rpow_one, sqrtNegSmoothing]
  module

theorem lipschitzWith_neg_socPowerPenalty_sqrtNegSmoothing (μ : ℝ) :
    LipschitzWith 1 (fun x : V => -socPowerPenalty sqrtNegSmoothing μ 1 x) :=
  (isFirmlyNonexpansive_neg_socPowerPenalty_sqrtNegSmoothing μ).lipschitz

theorem inner_neg_socPowerPenalty_sub_nonneg (μ : ℝ) (x y : V) :
    0 ≤ ⟪-socPowerPenalty sqrtNegSmoothing μ 1 x - -socPowerPenalty sqrtNegSmoothing μ 1 y,
      x - y⟫ :=
  (sq_nonneg _).trans (isFirmlyNonexpansive_neg_socPowerPenalty_sqrtNegSmoothing μ x y)

end Optimlib
