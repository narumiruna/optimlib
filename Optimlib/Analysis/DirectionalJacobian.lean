/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Semismooth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Right derivatives and the Clarke Jacobian

For a locally Lipschitz map, every right derivative is the action of a Clarke
Jacobian in that direction. The segment itself may contain no differentiability
points. We integrate scalar bounds along parallel segments and use continuity
at the endpoints. This gives directional tests for the semismooth remainders.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set Metric MeasureTheory
open scoped NNReal Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x d : E}
  {s : Set E} {K : ℝ≥0} {ℓ : F →L[ℝ] ℝ} {c : ℝ}

/-- Integrate on a segment where the ambient derivative exists almost everywhere. -/
private theorem increment_le_on_good_line (hl : LipschitzOnWith K f s)
    (hseg : MapsTo (fun t : ℝ => x + t • d) (Icc 0 1) s)
    (hd : ∀ᵐ t : ℝ, x + t • d ∈ s → DifferentiableAt ℝ f (x + t • d))
    (hb : ∀ y ∈ s, DifferentiableAt ℝ f y → ℓ (fderiv ℝ f y d) ≤ c) :
    ℓ (f (x + d) - f x) ≤ c := by
  let g (t : ℝ) := ℓ (f (x + t • d))
  have hg : AbsolutelyContinuousOnInterval g 0 1 := by
    let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d
    have hline := (LipschitzWith.const x).add L.lipschitzWith
    rw [← uIcc_of_le zero_le_one] at hseg
    exact (ℓ.lipschitzWith.comp_lipschitzOnWith
      (hl.comp hline.lipschitzOnWith hseg)).absolutelyContinuousOnInterval
  have hle : deriv g ≤ᵐ[volume.restrict (Icc 0 1)] fun _ => c := by
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with t ht hI
    have hft := ht (hseg hI)
    have hline : HasDerivAt (fun u : ℝ => x + u • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    have hfg : HasDerivAt (fun u : ℝ => f (x + u • d)) (fderiv ℝ f (x + t • d) d) t :=
      HasFDerivAt.comp_hasDerivAt t (f := fun u : ℝ => x + u • d) hft.hasFDerivAt hline
    have hgt : HasDerivAt g (ℓ (fderiv ℝ f (x + t • d) d)) t :=
      HasFDerivAt.comp_hasDerivAt t ℓ.hasFDerivAt hfg
    rw [hgt.deriv]
    exact hb _ (hseg hI) hft
  have h := intervalIntegral.integral_mono_ae_restrict zero_le_one hg.intervalIntegrable_deriv
    intervalIntegrable_const hle
  rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_const] at h
  simpa [g, map_sub] using h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Rademacher and Fubini give a dense set of base points for each fixed direction. -/
private theorem dense_good_lines (hl : LipschitzOnWith K f s) (hs : IsOpen s) (d : E) :
    Dense {z : E | ∀ᵐ t : ℝ, z + t • d ∈ s → DifferentiableAt ℝ f (z + t • d)} := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hd : ∀ᵐ y ∂μ, y ∈ s → DifferentiableAt ℝ f y := by
    filter_upwards [hl.ae_differentiableWithinAt_of_mem] with y hy hys
    exact (hy hys).differentiableAt (hs.mem_nhds hys)
  obtain ⟨B, hB, hm, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  have hgood : ∀ᵐ y ∂μ, y ∈ Bᶜ := by
    change Bᶜ ∈ ae μ
    rwa [mem_ae_iff, compl_compl]
  let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d
  apply Measure.dense_of_ae (μ := μ)
  filter_upwards [(ae_ae_add_linearMap_mem_iff L.toLinearMap volume μ hm.compl).mpr hgood]
    with z hz
  filter_upwards [hz] with t ht
  by_contra h
  exact ht (hB h)

/-- A bound on the scalar action of the derivative at differentiability points controls
increments on every parallel segment in an open convex set. -/
theorem linear_increment_le_of_fderiv_le (hl : LipschitzOnWith K f s) (hs : IsOpen s)
    (hc : Convex ℝ s) (hx : x ∈ s) (hxd : x + d ∈ s)
    (hb : ∀ y ∈ s, DifferentiableAt ℝ f y → ℓ (fderiv ℝ f y d) ≤ c) :
    ℓ (f (x + d) - f x) ≤ c := by
  have ht : ContinuousAt (fun z => z + d) x := (continuousAt_id' x).add_const d
  have hcont : ContinuousAt (fun z => ℓ (f (z + d) - f z)) x := by
    have he := (hl.continuousOn.continuousAt (hs.mem_nhds hxd)).comp (f := fun z => z + d) ht
    have hx' := hl.continuousOn.continuousAt (hs.mem_nhds hx)
    exact ℓ.continuous.continuousAt.comp (he.fun_sub hx')
  apply le_of_tendsto_of_frequently hcont
  have hfreq := mem_closure_iff_frequently.mp (dense_good_lines hl hs d x)
  have hends : ∀ᶠ z in 𝓝 x, z ∈ s ∧ z + d ∈ s :=
    inter_mem (hs.mem_nhds hx) (ht.preimage_mem_nhds (hs.mem_nhds hxd))
  exact (hfreq.and_eventually hends).mono fun z ⟨hz, hzs, hzd⟩ =>
    increment_le_on_good_line hl (fun _ hu => hc.add_smul_mem hzs hzd hu) hz hb

variable {v : F} {ρ : ℝ}

/-- Each existing right derivative of a locally Lipschitz map is the action of some
Clarke Jacobian. The selection can depend on the direction. -/
theorem HasRightDerivative.exists_mem_clarkeJacobian (hd : HasRightDerivative f x d v)
    (hl : LocallyLipschitzAt f x) : ∃ V ∈ clarkeJacobian f x, V d = v := by
  obtain ⟨K, s, hs, hK⟩ := hl
  let A := ContinuousLinearMap.apply ℝ F d
  change v ∈ A '' clarkeJacobian f x
  by_contra h
  have hc := (convex_clarkeJacobian f x).linear_image A.toLinearMap
  have hk := (isCompact_clarkeJacobian hK hs).image A.continuous
  obtain ⟨ℓ, c, hsep, hv⟩ := geometric_hahn_banach_closed_point hc hk.isClosed h
  -- The strict separation persists on all nearby classical derivatives.
  let T := (ℓ.comp A) ⁻¹' Iio c
  have ho : IsOpen T := isOpen_Iio.preimage (ℓ.comp A).continuous
  have hb : bJacobian f x ⊆ T := fun V hV =>
    hsep _ ⟨V, bJacobian_subset_clarkeJacobian f x hV, rfl⟩
  have he := (upperHemicontinuousAt_bJacobian hK hs).forall_isOpen T ho hb
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hs he)
  have hL : LipschitzOnWith K f (ball x r) := hK.mono fun _ hy => (hB hy).1
  have hline : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.smul (tendsto_const_nhds (x := d))).const_add x
  -- Thus each sufficiently short positive secant has scalar slope at most c.
  apply hv.not_ge
  apply le_of_tendsto ((ℓ.continuous.tendsto v).comp hd)
  filter_upwards [eventually_mem_nhdsWithin, hline.eventually (ball_mem_nhds x hr)]
    with t (ht : 0 < t) htx
  rw [Function.comp_apply, map_smul, smul_eq_mul, inv_mul_le_iff₀ ht]
  apply linear_increment_le_of_fderiv_le hL isOpen_ball (convex_ball _ _) (mem_ball_self hr) htx
  intro y hy hdy
  have hy' : ℓ (fderiv ℝ f y d) < c := (hB hy).2 (fderiv_mem_bJacobian hdy)
  rw [map_smul, map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hy'.le ht.le

/-- With any continuous error bound, it suffices to test the radial right derivative
at displaced points where it exists. At differentiability points this is the usual
derivative, so the reverse implication follows by closure and convexity. -/
theorem clarkeJacobian_remainder_iff_rightDerivative (hl : LocallyLipschitzAt f x)
    {r : E → ℝ} (hr : Continuous r) :
    (∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f y, ‖f y - f x - V (y - x)‖ ≤ r y) ↔
    ∀ᶠ y in 𝓝 x, ∀ v, HasRightDerivative f y (y - x) v → ‖f y - f x - v‖ ≤ r y := by
  constructor
  · intro h
    filter_upwards [hl.eventually, h] with y hy hrest v hv
    obtain ⟨V, hV, rfl⟩ := hv.exists_mem_clarkeJacobian hy
    exact hrest V hV
  · intro h
    apply clarkeJacobian_remainder_of_fderiv hl hr
    filter_upwards [h] with y hy hdy using hy _ (hasRightDerivative_fderiv hdy _)

/-- First-order directional remainder criterion for semismoothness. -/
theorem semismoothAt_iff_rightDerivative (hl : LocallyLipschitzAt f x)
    (hd : RightDifferentiableAt f x) :
    SemismoothAt f x ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ v, HasRightDerivative f y (y - x) v →
      ‖f y - f x - v‖ ≤ ε * ‖y - x‖ := by
  have he (ε : ℝ) := clarkeJacobian_remainder_iff_rightDerivative hl
    (r := fun y => ε * ‖y - x‖) (continuous_const.mul (continuous_id.sub continuous_const).norm)
  exact ⟨fun h ε hε => (he ε).mp (h.remainder ε hε),
    fun h => ⟨hl, hd, fun ε hε => (he ε).mpr (h ε hε)⟩⟩

/-- Directional remainder criterion for semismoothness of any positive order. -/
theorem semismoothOrderAt_iff_rightDerivative (hp : 0 < ρ) (hl : LocallyLipschitzAt f x)
    (hd : RightDifferentiableAt f x) :
    SemismoothOrderAt f x ρ ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v,
      HasRightDerivative f y (y - x) v → ‖f y - f x - v‖ ≤ C * ‖y - x‖ ^ (1 + ρ) := by
  have he (C : ℝ) := clarkeJacobian_remainder_iff_rightDerivative hl
    (r := fun y => C * ‖y - x‖ ^ (1 + ρ))
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      fun _ => .inr (add_nonneg zero_le_one hp.le)))
  constructor
  · intro h
    obtain ⟨C, hC, hb⟩ := h.remainder
    exact ⟨C, hC, (he C).mp hb⟩
  · rintro ⟨C, hC, hb⟩
    exact ⟨hp, hl, hd, C, hC, (he C).mpr hb⟩

/-- The strong directional criterion uses the ordinary square. -/
theorem stronglySemismoothAt_iff_rightDerivative (hl : LocallyLipschitzAt f x)
    (hd : RightDifferentiableAt f x) :
    StronglySemismoothAt f x ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v,
      HasRightDerivative f y (y - x) v → ‖f y - f x - v‖ ≤ C * ‖y - x‖ ^ 2 := by
  simpa only [one_add_one_eq_two, Real.rpow_two] using
    semismoothOrderAt_iff_rightDerivative zero_lt_one hl hd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem eventually_rightDerivative_iff_exists (hd : ∀ᶠ y in 𝓝 x, RightDifferentiableAt f y)
    (r : E → ℝ) :
    (∀ᶠ y in 𝓝 x, ∀ v, HasRightDerivative f y (y - x) v → ‖f y - f x - v‖ ≤ r y) ↔
    ∀ᶠ y in 𝓝 x, ∃ v, HasRightDerivative f y (y - x) v ∧ ‖f y - f x - v‖ ≤ r y := by
  constructor
  · intro h
    filter_upwards [hd, h] with y hdy hy
    obtain ⟨v, hv⟩ := hdy (y - x)
    exact ⟨v, hv, hy v hv⟩
  · intro h
    filter_upwards [h] with y hy v hv
    obtain ⟨w, hw, hle⟩ := hy
    rwa [tendsto_nhds_unique hv hw]

/-- If right derivatives exist nearby, the first-order test uses one such value at
each displaced point. -/
theorem semismoothAt_iff_exists_rightDerivative (hl : LocallyLipschitzAt f x)
    (hd : ∀ᶠ y in 𝓝 x, RightDifferentiableAt f y) :
    SemismoothAt f x ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∃ v, HasRightDerivative f y (y - x) v ∧
      ‖f y - f x - v‖ ≤ ε * ‖y - x‖ := by
  rw [semismoothAt_iff_rightDerivative hl hd.self_of_nhds]
  exact forall_congr' fun ε => forall_congr' fun _ =>
    eventually_rightDerivative_iff_exists hd (fun y => ε * ‖y - x‖)

/-- If right derivatives exist nearby, the positive-order test uses one such value at
each displaced point. -/
theorem semismoothOrderAt_iff_exists_rightDerivative (hp : 0 < ρ) (hl : LocallyLipschitzAt f x)
    (hd : ∀ᶠ y in 𝓝 x, RightDifferentiableAt f y) :
    SemismoothOrderAt f x ρ ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∃ v,
      HasRightDerivative f y (y - x) v ∧ ‖f y - f x - v‖ ≤ C * ‖y - x‖ ^ (1 + ρ) := by
  rw [semismoothOrderAt_iff_rightDerivative hp hl hd.self_of_nhds]
  exact exists_congr fun C => and_congr_right fun _ =>
    eventually_rightDerivative_iff_exists hd (fun y => C * ‖y - x‖ ^ (1 + ρ))

end Optimlib
