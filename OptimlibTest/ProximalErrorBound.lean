import Optimlib

set_option autoImplicit false

open Metric Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples.ProximalErrorBound

section AbsoluteValue

local notation "F" => (fun _ : ℝ => (0 : ℝ))
local notation "G" => (fun x : ℝ => ((|x| : ℝ) : EReal))

private theorem gradient_lipschitz : LipschitzWith 0 (gradient F) := by
  rw [show gradient F = fun _ => 0 from funext fun x => (hasGradientAt_const x (0 : ℝ)).gradient]
  exact LipschitzWith.const _

private theorem abs_convex : Convex ℝ (realEpigraph G) :=
  convex_realEpigraph_coe_iff.mpr (convexOn_norm convex_univ)

private theorem abs_lsc : LowerSemicontinuous G :=
  (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous

theorem abs_solutions : minimizers (compositeValue F G) (effectiveDomain G) = {0} := by
  ext x
  simp [mem_minimizers_iff, isMinOn_iff, effectiveDomain, compositeValue]
  refine ⟨fun h => ?_, fun h y => by rw [h, abs_zero]; exact abs_nonneg y⟩
  simpa using h 0

theorem abs_growth : HasCompositeQuadraticGrowth F G 0 2 1 := by
  refine ⟨by rw [abs_solutions]; exact rfl, fun x hx => ?_⟩
  have h : |x| ≤ 1 := by simpa [compositeValue] using hx.2
  rw [abs_solutions, infDist_singleton, dist_zero_right, Real.norm_eq_abs]
  simp only [compositeValue, EReal.toReal_coe, zero_add, abs_zero, sub_zero]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg x)]

theorem abs_capped_model : HasProximalPLOn F G 2 0 (1 / 4) (compositeSublevel F G 1) := by
  convert abs_growth.proximalPLOn (convexOn_const 0 convex_univ) (differentiable_const _)
    (isProperFunction_coe _) abs_convex abs_lsc two_pos two_pos using 1 <;>
    norm_num [compositeValue]

theorem abs_sublevel_bounds :
    HasLuoTsengErrorBound F G 1 2 1 1 ∧ HasCompositeQuadraticGrowth F G 0 (1 / 4) (1 / 2) := by
  have hb : HasLuoTsengErrorBound F G 1 2 1 1 := by
    simpa [one_add_one_eq_two] using abs_growth.luoTsengErrorBound (convexOn_const 0 convex_univ)
      (differentiable_const _) gradient_lipschitz (isProperFunction_coe _) abs_convex abs_lsc
      one_pos (by simp) two_pos 1
  refine ⟨hb, ?_⟩
  convert hb.compositeQuadraticGrowth (convexOn_const 0 convex_univ)
    (differentiable_const _) gradient_lipschitz (isProperFunction_coe _) abs_convex abs_lsc
    one_pos (by simp) abs_growth.1 two_pos one_pos using 1 <;> norm_num [compositeValue]

theorem abs_local_bounds :
    MetricSubregularAt (fun x => {gradientMapping F G 1 x}) 0 0 2 ∧
      HasLocalQuadraticGrowth (compositeObjective F G) 0 (1 / 4) ∧
      MetricSubregularAt (convexSubdiff (compositeObjective F G)) 0 0 8 := by
  have hq : HasLocalQuadraticGrowth (compositeObjective F G) 0 2 := by
    rw [hasLocalQuadraticGrowth_compositeObjective_iff (isProperFunction_coe _)]
    refine ⟨abs_growth.1, two_pos, 1, one_pos, fun x hx hx' => abs_growth.2 x ⟨hx', ?_⟩⟩
    simpa [compositeValue, Real.norm_eq_abs] using hx.le
  have hb : MetricSubregularAt (fun x => {gradientMapping F G 1 x}) 0 0 2 := by
    simpa [one_add_one_eq_two] using hq.metricSubregularAt_gradientMapping
      (convexOn_const 0 convex_univ) (differentiable_const _) gradient_lipschitz
      (isProperFunction_coe _) abs_convex abs_lsc one_pos (by simp)
  have hg : HasLocalQuadraticGrowth (compositeObjective F G) 0 (1 / 4) := by
    convert hb.hasLocalQuadraticGrowth_compositeObjective (convexOn_const 0 convex_univ)
      (differentiable_const _) gradient_lipschitz (isProperFunction_coe _) abs_convex abs_lsc
      one_pos (by simp) using 1
    norm_num
  refine ⟨hb, hg, ?_⟩
  convert hg.metricSubregularAt (isProperFunction_compositeObjective (isProperFunction_coe _))
    using 1
  norm_num

theorem abs_no_global_bound {κ : ℝ} (hκ : 0 < κ) :
    ¬ ∀ c, HasLuoTsengErrorBound F G 1 κ 1 c := by
  intro hb
  let x := κ + 1
  have hx : 1 < x := by unfold x; linarith
  have hx' : x ∈ compositeSublevel F G x :=
    ⟨EReal.coe_ne_top _, by simp [compositeValue, abs_of_pos (one_pos.trans hx)]⟩
  have he : gradientMapping F G 1 x = 1 := by
    rw [gradientMapping, proximalGradientStep, (hasGradientAt_const x (0 : ℝ)).gradient,
      smul_zero, sub_zero, prox_abs one_pos, softThreshold, ite_eq_right (by linarith : ¬x < -1),
      ite_eq_left hx, sub_sub_cancel, inv_one, one_smul]
  have h := (hb x).2 x hx' (by simp [he])
  rw [abs_solutions, infDist_singleton, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (one_pos.trans hx), he, norm_one, mul_one] at h
  exact (lt_add_one κ).not_ge h

theorem abs_no_global_growth {α : ℝ} (hα : 0 < α) :
    ¬ ∀ c, HasCompositeQuadraticGrowth F G 0 α c := by
  intro h
  apply abs_no_global_bound (κ := 1 + 2 / α) (by positivity)
  exact fun c => (h c).luoTsengErrorBound (convexOn_const 0 convex_univ)
    (differentiable_const _) gradient_lipschitz (isProperFunction_coe _) abs_convex abs_lsc
    one_pos (by simp) hα 1

end AbsoluteValue

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => (fun x : E => x 0 ^ 2)
local notation "Z" => (fun _ : E => (0 : EReal))

private theorem rankOne_gradient (x : E) : HasGradientAt Q !₂[2 * x 0, 0] x := by
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (A.hasFDerivAt (x := x)).pow 2 using 1
  · rfl
  ext y
  simp [InnerProductSpace.toDual_apply_apply, A, EuclideanSpace.proj,
    PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem rankOne_diff : Differentiable ℝ Q := fun x =>
  (rankOne_gradient x).differentiableAt

private theorem rankOne_convex : ConvexOn ℝ univ Q :=
  (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (EuclideanSpace.proj 0).toLinearMap

private theorem rankOne_lipschitz : LipschitzWith 2 (gradient Q) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rw [(rankOne_gradient x).gradient, (rankOne_gradient y).gradient]
  simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, ← mul_sub, abs_mul]
    using mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) (two_pos (α := ℝ)).le

private theorem rankOne_min {x : E} (hx : x 0 = 0) :
    x ∈ minimizers (compositeValue Q Z) (effectiveDomain Z) := by
  refine ⟨EReal.zero_ne_top, isMinOn_iff.mpr fun y _ => ?_⟩
  simpa [compositeValue, hx] using sq_nonneg (y 0)

theorem rankOne_not_unique :
    (0 : E) ∈ minimizers (compositeValue Q Z) (effectiveDomain Z) ∧
    (!₂[0, 1] : E) ∈ minimizers (compositeValue Q Z) (effectiveDomain Z) ∧
    (!₂[0, 1] : E) ≠ 0 := by
  refine ⟨rankOne_min rfl, rankOne_min rfl, fun h => ?_⟩
  simpa using congrArg (fun x : E => x 1) h

theorem rankOne_sharp_model (c : ℝ) :
    HasProximalPLOn Q Z (1 / 2) (compositeValue Q Z 0) 2 (compositeSublevel Q Z c) := by
  have h : HasPL Q (compositeValue Q Z 0) 2 := by
    intro x
    rw [(rankOne_gradient x).gradient]
    simp [compositeValue, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    exact le_of_eq (by ring)
  exact fun x _ hx => (hasProximalPLOn_zero_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr h x
    (mem_univ _) hx

theorem rankOne_growth (c : ℝ) : HasCompositeQuadraticGrowth Q Z 0 2 c := by
  convert (rankOne_sharp_model c).compositeQuadraticGrowth rankOne_convex rankOne_diff
    rankOne_lipschitz (isProperFunction_zero _) (convex_realEpigraph_zero _)
    lowerSemicontinuous_const (by norm_num) (by norm_num) rankOne_not_unique.1
    (by norm_num) using 1
  norm_num

theorem rankOne_growth_model (c : ℝ) :
    HasProximalPLOn Q Z (1 / 2) 0 (1 / 2) (compositeSublevel Q Z c) := by
  convert (rankOne_growth c).proximalPLOn rankOne_convex rankOne_diff (isProperFunction_zero _)
    (convex_realEpigraph_zero _) lowerSemicontinuous_const (by norm_num : (0 : ℝ) < 1 / 2)
    two_pos using 1 <;> norm_num [compositeValue]

theorem rankOne_rates {x : ℕ → E}
    (hstep : ∀ i, x (i + 1) = proximalGradientStep Q Z (1 / 2) (x i)) (k : ℕ) :
    Q (x k) ≤ (3 / 4) ^ k * Q (x 0) ∧ Q (x (k + 1)) = 0 := by
  let c := compositeValue Q Z (x 0)
  have hx : x 0 ∈ compositeSublevel Q Z c := ⟨EReal.zero_ne_top, le_rfl⟩
  have hq := (rankOne_growth c).proximalGradient_gap_le rankOne_convex rankOne_diff
    rankOne_lipschitz (isProperFunction_zero _) (convex_realEpigraph_zero _)
    lowerSemicontinuous_const (by norm_num) (by norm_num) two_pos hx hstep k
  have hp := (rankOne_sharp_model c).proximalGradient_gap_le rankOne_diff rankOne_lipschitz
    (isProperFunction_zero _) (convex_realEpigraph_zero _) lowerSemicontinuous_const
    (by norm_num) (by norm_num) (by norm_num) hx hstep (k + 1)
  norm_num [compositeValue] at hq hp
  exact ⟨hq, by simp [hp]⟩

end Optimlib.Examples.ProximalErrorBound

#print axioms Optimlib.HasCompositeQuadraticGrowth
#print axioms Optimlib.hasLocalQuadraticGrowth_compositeObjective_iff
#print axioms Optimlib.HasLuoTsengErrorBound
#print axioms Optimlib.metricSubregularAt_gradientMapping_iff
#print axioms Optimlib.HasCompositeQuadraticGrowth.proximalPLOn
#print axioms Optimlib.HasCompositeQuadraticGrowth.luoTsengErrorBound
#print axioms Optimlib.HasLocalQuadraticGrowth.metricSubregularAt_gradientMapping
#print axioms Optimlib.HasLuoTsengErrorBound.compositeQuadraticGrowth
#print axioms Optimlib.MetricSubregularAt.hasLocalQuadraticGrowth_compositeObjective
#print axioms Optimlib.exists_metricSubregularAt_gradientMapping_iff
#print axioms Optimlib.HasCompositeQuadraticGrowth.proximalGradient_gap_le
#print axioms Optimlib.HasProximalPLOn.proximalGradient_dist_le
#print axioms Optimlib.HasProximalPLOn.compositeQuadraticGrowth
#print axioms Optimlib.Examples.ProximalErrorBound.gradient_lipschitz
#print axioms Optimlib.Examples.ProximalErrorBound.abs_convex
#print axioms Optimlib.Examples.ProximalErrorBound.abs_lsc
#print axioms Optimlib.Examples.ProximalErrorBound.abs_solutions
#print axioms Optimlib.Examples.ProximalErrorBound.abs_growth
#print axioms Optimlib.Examples.ProximalErrorBound.abs_capped_model
#print axioms Optimlib.Examples.ProximalErrorBound.abs_sublevel_bounds
#print axioms Optimlib.Examples.ProximalErrorBound.abs_local_bounds
#print axioms Optimlib.Examples.ProximalErrorBound.abs_no_global_bound
#print axioms Optimlib.Examples.ProximalErrorBound.abs_no_global_growth
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_gradient
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_diff
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_convex
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_lipschitz
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_min
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_not_unique
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_sharp_model
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_growth
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_growth_model
#print axioms Optimlib.Examples.ProximalErrorBound.rankOne_rates
