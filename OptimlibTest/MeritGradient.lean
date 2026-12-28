/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples

section MeritGradient

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- A nonzero singular root need not give a zero gradient. -/
theorem fbGrad_limit_singular :
    let x := vec (-1, -1)
    socLambdaMin (socFBRoot x 0) = 0 ∧
      Tendsto (fun p : V × V => (socFBGradX p.1 p.2, socFBGradY p.1 p.2)) (𝓝 (x, 0))
        (𝓝 (vec (-4, -4), vec (-2, -2))) := by
  intro x
  have hz : socFBRoot x 0 = vec (1, 1) := by
    apply socJordanSqrt_unique (by norm_num)
    apply WithLp.ofLp_injective
    norm_num [x, socSquare, socJordanProduct, Real.inner_apply]
  have he : socJordanProduct (socFBRoot x 0) (vec (2, 0)) = socFischerBurmeister x 0 := by
    rw [socFischerBurmeister_eq, hz]
    apply WithLp.ofLp_injective
    norm_num [x, socJordanProduct, Real.inner_apply]
  obtain ⟨hx, hy⟩ := socFBRoot_mul_unique (socFBAux_spec x 0).1 he
  have hg : (socFBGradX x 0, socFBGradY x 0) = (vec (-4, -4), vec (-2, -2)) := by
    rw [socFBGradX, socFBGradY, hx, hy, socFischerBurmeister_eq, hz]
    apply Prod.ext <;> apply WithLp.ofLp_injective <;>
      norm_num [x, socJordanProduct, Real.inner_apply]
  refine ⟨by norm_num [hz, socLambdaMin], ?_⟩
  rw [← hg]
  exact (continuous_socFBGradX.prodMk continuous_socFBGradY).tendsto _

theorem fbGrad_limit_origin :
    Tendsto (fun p : V × V => (socFBGradX p.1 p.2, socFBGradY p.1 p.2)) (𝓝 0) (𝓝 0) := by
  have hφ : socFischerBurmeister (0 : V) 0 = 0 := by simp [socFischerBurmeister_eq_zero_iff]
  simpa [socFBGradX, socFBGradY, hφ, socJordanProduct] using!
    (continuous_socFBGradX.prodMk continuous_socFBGradY).tendsto (0 : V × V)

theorem fbMerit_contDiffAt_origin :
    ContDiffAt ℝ 1 (fun p : V × V => socFBMerit p.1 p.2) 0 :=
  contDiff_socFBMerit.contDiffAt

/-- The choice of auxiliary vector cannot be continuous at the origin. -/
theorem fbAux_not_continuousAt_origin :
    ¬ ContinuousAt (fun p : V × V => socFBAux p.1 p.2) 0 := by
  intro hc
  have hray (v : V) (hv : socSquare v = socUnit ℝ) : socFBAux 0 0 = socUnit ℝ - v := by
    have hl : Tendsto (fun t : ℝ => (t • v, (0 : V))) (𝓝[>] 0) (𝓝 0) := by
      have hc' : Continuous (fun t : ℝ => (t • v, (0 : V))) := by fun_prop
      simpa using! (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp hl) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hz : socFBRoot (t • v) 0 = t • socUnit ℝ := by
      apply socJordanSqrt_unique (by simpa [socUnit] using ht'.le)
      rw [show socSquare (0 : V) = 0 by simp [socSquare, socJordanProduct], add_zero]
      simp only [socSquare, socJordanProduct_smul_left, socJordanProduct_smul_right,
        socJordanProduct_socUnit_left, show socJordanProduct v v = socUnit ℝ from hv]
    have he := (socFBAux_spec (t • v) 0).1
    rw [socFischerBurmeister_eq, hz, socJordanProduct_smul_left, socJordanProduct_socUnit_left,
      add_zero, ← smul_sub] at he
    exact smul_right_injective V ht'.ne' he
  have h₁ := hray (socUnit ℝ) (by simp [socSquare])
  have h₂ := hray (-socUnit ℝ) (by
    rw [← neg_one_smul ℝ, socSquare, socJordanProduct_smul_left, socJordanProduct_smul_right]
    simp)
  have h := congrArg WithLp.fst (h₁.symm.trans h₂)
  norm_num [socUnit] at h

end MeritGradient

end Optimlib.Examples

#print axioms Optimlib.continuous_socFBGradX
#print axioms Optimlib.continuous_socFBGradY
#print axioms Optimlib.contDiff_socFBMerit
#print axioms Optimlib.Examples.fbGrad_limit_singular
#print axioms Optimlib.Examples.fbGrad_limit_origin
#print axioms Optimlib.Examples.fbMerit_contDiffAt_origin
#print axioms Optimlib.Examples.fbAux_not_continuousAt_origin
