/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.LorentzBarrier
public import Optimlib.Cone.Symmetric.JordanSOC
import Mathlib.Tactic.Module

/-!
# Jordan formulas for the Lorentz barrier

The degree-two Lorentz barrier uses the canonical determinant in rank two
and its square in rank one. The gradient and Hessian have the same factor
of two in both cases with the ambient inner product.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open NormedSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
local notation "J" => socJordanProduct_isJordanProduct E

/-- The quadratic representation is a rank-one term minus a multiple of reflection. -/
theorem soc_quadraticRepresentation (x u : V) :
    (J).quadraticRepresentation x u = (2 * ⟪x, u⟫) • x - socDet x • socReflect u := by
  rw [(J).quadraticRepresentation_eq]
  change (2 : ℝ) • socJordanProduct x (socJordanProduct x u) -
    socJordanProduct (socSquare x) u = _
  rw [WithLp.ext_iff, Prod.ext_iff]
  constructor
  · simp only [WithLp.ofLp_fst, WithLp.sub_fst, WithLp.smul_fst, smul_eq_mul,
      socJordanProduct_fst, ← socJordanProduct_inner, socReflect, WithLp.toLp_fst]
    change 2 * ⟪socSquare x, u⟫ - ⟪socSquare x, u⟫ = _
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, Real.inner_apply,
      socSquare_fst, socSquare_snd, real_inner_smul_left, socDet]
    ring
  · simp only [WithLp.ofLp_snd, WithLp.sub_snd, WithLp.smul_snd, socJordanProduct_snd,
      socJordanProduct_fst, socSquare_fst, socSquare_snd, socReflect, WithLp.toLp_snd, socDet]
    module

/-- Positivity of the Lorentz determinant alone does not select the positive sheet. -/
theorem socDet_neg_socUnit : socDet (-socUnit E) = 1 ∧ -socUnit E ∉ interior K := by
  norm_num [socDet, socUnit, mem_interior_secondOrderCone]

variable [FiniteDimensional ℝ E]

/-- In rank two the canonical determinant is the Lorentz determinant. -/
theorem soc_jordanDet_eq_socDet [Nontrivial E] (x : V) : (J).jordanDet x = socDet x := by
  rw [soc_jordanDet, socLambdaMin, socLambdaMax, socDet, sq_sub_sq, mul_comm]

/-- In rank one the Lorentz determinant squares the single spectral coefficient. -/
theorem socDet_eq_jordanDet_sq [Subsingleton E] (x : V) : socDet x = (J).jordanDet x ^ 2 := by
  simp [soc_jordanDet_scalar, socDet, Subsingleton.elim x.snd 0]

variable {x : WithLp 2 (ℝ × E)}

/-- The spectral inverse is reflection divided by the positive Lorentz determinant. -/
theorem soc_spectralMap_inv (hx : x ∈ interior K) :
    (J).spectralMap (·⁻¹) x = (socDet x)⁻¹ • socReflect x := by
  have hd : socDet x = socLambdaMax x * socLambdaMin x := sq_sub_sq _ _
  have hp := (socDet_pos hx).ne'
  rw [hd, mul_ne_zero_iff] at hp
  have hm : (socLambdaMin x)⁻¹ = (socDet x)⁻¹ * socLambdaMax x := by
    rw [hd, mul_inv_rev, inv_mul_cancel_right₀ hp.1]
  have hM : (socLambdaMax x)⁻¹ = (socDet x)⁻¹ * socLambdaMin x := by
    rw [hd, mul_inv, inv_mul_cancel_right₀ hp.2]
  rw [soc_spectralMap_eq, socSpectralMap, hm, hM, mul_smul, mul_smul, ← smul_add, add_comm]
  congr 1
  simpa only [socReflect, socLambdaMin, socLambdaMax, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_neg, normalize_neg, socFrameMin_neg, socFrameMax_neg] using
    (soc_spectral_decomposition (socReflect x)).symm

/-- The rank-two barrier is minus the logarithm of the canonical determinant. -/
theorem socLogBarrier_eq_neg_log_jordanDet [Nontrivial E] (_hx : x ∈ interior K) :
    socLogBarrier x = -Real.log ((J).jordanDet x) := by
  rw [socLogBarrier, soc_jordanDet_eq_socDet]

/-- On the scalar ray the barrier is twice the canonical negative logarithm. -/
theorem socLogBarrier_eq_neg_two_log_jordanDet [Subsingleton E] (hx : x ∈ interior K) :
    socLogBarrier x = -2 * Real.log ((J).jordanDet x) := by
  have hp : 0 < (J).jordanDet x := by
    rw [soc_jordanDet_scalar]
    exact (norm_nonneg x.snd).trans_lt ((mem_interior_secondOrderCone x).mp hx)
  rw [socLogBarrier, socDet_eq_jordanDet_sq, sq, Real.log_mul hp.ne' hp.ne']
  ring

/-- The ambient gradient is minus twice the spectral inverse in either dimension. -/
theorem gradient_socLogBarrier_eq_spectralMap (hx : x ∈ interior K) :
    gradient socLogBarrier x = (-2 : ℝ) • (J).spectralMap (·⁻¹) x := by
  rw [gradient_socLogBarrier hx, socLogBarrierGradient, soc_spectralMap_inv hx, smul_smul,
    div_eq_mul_inv, neg_mul]

/-- The Hessian acts by twice the quadratic representation of the spectral inverse. -/
theorem socLogBarrierHessian_eq_quadraticRepresentation (hx : x ∈ interior K) (u : V) :
    socLogBarrierHessian x u =
      (2 : ℝ) • (J).quadraticRepresentation ((J).spectralMap (·⁻¹) x) u := by
  have hd : socDet (socReflect x) = socDet x := by simp [socDet, socReflect]
  have hi : (socDet x)⁻¹ ^ 2 * socDet x = (socDet x)⁻¹ := by
    rw [sq, inv_mul_cancel_right₀ (socDet_pos hx).ne']
  rw [socLogBarrierHessian_apply, soc_spectralMap_inv hx, (J).quadraticRepresentation_smul,
    LinearMap.smul_apply, soc_quadraticRepresentation, hd, smul_sub, smul_smul, smul_smul, hi]
  simp only [div_eq_mul_inv, ← inv_pow]
  module

/-- The degree is two, including on the rank-one scalar ray. -/
theorem socLogBarrier_degree (hx : x ∈ interior K) : -⟪gradient socLogBarrier x, x⟫ = 2 :=
  (socLogBarrier_conicBarrier E).degree x hx

end Optimlib
