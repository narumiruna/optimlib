import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.Examples.ProximalIdentification

local notation "g" => (fun x : ℝ => ((|x| : ℝ) : EReal))

private theorem convex_g : Convex ℝ (realEpigraph g) :=
  convex_realEpigraph_coe_iff.mpr ((convexOn_norm convex_univ).congr fun x _ => Real.norm_eq_abs x)

private theorem lsc_g : LowerSemicontinuous g :=
  (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous

private theorem subgrad {u : ℝ} (hu : |u| ≤ 1) : u ∈ convexSubdiff g 0 := by
  rw [mem_convexSubdiff_coe_iff]
  intro y
  simp only [abs_zero, zero_add, sub_zero, Real.inner_apply]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

private theorem partly_smooth : IsPartlySmoothAt g {0} 0 := by
  refine IsPartlySmoothAt.of_affine (T := ⊥) (.of_forall fun x => by simp)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _) 0 ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp [Set.mem_singleton_iff.mp hx]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_singleton_iff.mp hx]
  · rw [Submodule.bot_orthogonal_eq_top, Submodule.eq_top_iff']
    intro x
    have h := vsub_mem_vectorSpan ℝ (subgrad (u := 1) (by norm_num)) (subgrad (u := 0) (by norm_num))
    simpa using (vectorSpan ℝ (convexSubdiff g 0)).smul_mem x h

theorem softThreshold_identifies {x : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hx : ∀ k, x (k + 1) = softThreshold t (x k)) : ∃ N, ∀ k ≥ N, x k = 0 := by
  let f := fun _ : ℝ => (0 : ℝ)
  have hgrad (a : ℝ) : gradient f a = 0 := (hasGradientAt_const a 0).gradient
  have hlip : LipschitzWith 0 (gradient f) := by
    exact LipschitzWith.of_dist_le_mul fun a b => by simp [hgrad]
  have hstep (k : ℕ) : x (k + 1) = proximalGradientStep f g t (x k) := by
    rw [proximalGradientStep, hgrad, smul_zero, sub_zero, hx, prox_abs ht]
  have hmin : (0 : ℝ) ∈ minimizers (compositeValue f g) (effectiveDomain g) := by
    simp [mem_minimizers_iff, isMinOn_univ_iff, compositeValue, f]
  obtain ⟨p, hp, _, hid⟩ := proximalGradient_tendsto_identifies (convexOn_const 0 convex_univ)
    (differentiable_const 0) hlip (isProperFunction_coe _) convex_g lsc_g ht (by simp)
    ⟨0, hmin⟩ hstep
  have hp0 := isMinOn_iff.mp hp.2 0 hmin.1
  simp [compositeValue, abs_nonpos_iff] at hp0
  subst p
  refine eventually_atTop.mp (hid _ partly_smooth ?_)
  rw [hgrad, neg_zero]
  refine interior_subset_intrinsicInterior (mem_interior_iff_mem_nhds.mpr ?_)
  filter_upwards [(continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
    (show |(0 : ℝ)| < 1 by norm_num)] with u hu
  exact subgrad hu.le

theorem boundary_multiplier {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) :
    let f := halfSquaredDist (1 : ℝ)
    let x := fun k : ℕ => (1 - t) ^ k * a
    (∀ z, f z = (z - 1) ^ 2 / 2) ∧ IsMinOn (compositeValue f g) Set.univ 0 ∧
      IsPartlySmoothAt g {0} 0 ∧ x 0 = a ∧
      (∀ k, x (k + 1) = proximalGradientStep f g t (x k)) ∧ Tendsto x atTop (𝓝 0) ∧
      (∀ k, 0 < x k) ∧ -gradient f 0 ∈ convexSubdiff g 0 ∧
      -gradient f 0 ∉ intrinsicInterior ℝ (convexSubdiff g 0) := by
  intro f x
  have hf (z : ℝ) : f z = (z - 1) ^ 2 / 2 := by simp [f, halfSquaredDist, Real.norm_eq_abs]
  have hpos (k : ℕ) : 0 < x k := mul_pos (pow_pos (sub_pos.mpr ht') k) ha
  have hstep (k : ℕ) : x (k + 1) = proximalGradientStep f g t (x k) := by
    have hlt : t < x k - t * (x k - 1) := by nlinarith [hpos k]
    rw [proximalGradientStep, (hasGradientAt_halfSquaredDist 1 (x k)).gradient,
      smul_eq_mul, prox_abs ht, softThreshold, ite_eq_right (by linarith), ite_eq_left hlt]
    unfold x
    ring
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht'.le)
      (show 1 - t < 1 by linarith)).mul_const a
  refine ⟨hf, isMinOn_univ_iff.mpr fun z => ?_, partly_smooth, by simp [x], hstep, hx, hpos,
    subgrad ?_, fun hu => ?_⟩
  · simp only [compositeValue, EReal.toReal_coe, hf, abs_zero]
    nlinarith [sq_nonneg z, le_abs_self z]
  · norm_num [f, (hasGradientAt_halfSquaredDist (1 : ℝ) 0).gradient]
  · have hlip : LipschitzWith 1 (gradient f) := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      rw [(hasGradientAt_halfSquaredDist 1 u).gradient, (hasGradientAt_halfSquaredDist 1 v).gradient]
      simp
    obtain ⟨k, hk⟩ := (partly_smooth.identifies_proximalGradient hlip (isProperFunction_coe _)
      convex_g lsc_g ht hstep hx hu).exists
    exact (hpos k).ne' hk

end Optimlib.Examples.ProximalIdentification

#print axioms Optimlib.gradientMapping_sub_gradient_tendsto
#print axioms Optimlib.IsPartlySmoothAt.identifies_proximalGradient
#print axioms Optimlib.proximalGradient_tendsto_identifies
#print axioms Optimlib.Examples.ProximalIdentification.softThreshold_identifies
#print axioms Optimlib.Examples.ProximalIdentification.boundary_multiplier
