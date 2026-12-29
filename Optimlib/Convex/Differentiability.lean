module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Optimlib.Convex.DirectionalMax

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → EReal} {x u : H}

private theorem tendsto_of_convexSubdiff_eq_singleton (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f))
    (hu : convexSubdiff f x = {u}) {g : H → H} (hg : ∀ᶠ y in 𝓝 x, g y ∈ convexSubdiff f y) :
    Tendsto g (𝓝 x) (𝓝 u) := by
  obtain ⟨C, hC⟩ := eventually_norm_le_convexSubdiff hf hc hx
  apply (isCompact_closedBall (0 : H) C).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hg, hC] with y hy h
    simpa only [Metric.mem_closedBall, dist_zero_right] using h _ hy
  · intro v _ hv
    obtain ⟨z, hz, ht⟩ := hv.exists_seq_tendsto
    exact (eq_singleton_iff_unique_mem.mp hu).2 _
      (mem_convexSubdiff_of_tendsto hf hc hx ht hz (ht.eventually hg))

theorem hasGradientAt_iff_convexSubdiff_eq_singleton (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) :
    HasGradientAt (fun y => (f y).toReal) u x ↔ convexSubdiff f x = {u} := by
  constructor
  · intro h
    refine eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨convexSubdiff_nonempty_of_mem_intrinsicInterior hf hc (interior_subset_intrinsicInterior hx),
        fun v hv => ?_⟩
    have he := tendsto_nhds_unique (hasRightDerivative_convexDirectionalDeriv hf hc hx (v - u))
      (hasRightDerivative_fderiv h.differentiableAt (v - u))
    have hle := inner_le_convexDirectionalDeriv_toReal hf hc hx hv (v - u)
    rw [he, h.fderiv_apply] at hle
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact le_antisymm (by rw [inner_sub_left]; exact sub_nonpos.mpr hle) real_inner_self_nonneg
  · intro hu
    choose! g hg using fun y (hy : y ∈ interior (effectiveDomain f)) =>
      convexSubdiff_nonempty_of_mem_intrinsicInterior hf hc (interior_subset_intrinsicInterior hy)
    have hm : ∀ᶠ y in 𝓝 x, g y ∈ convexSubdiff f y := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy using hg y hy
    have ht := tendsto_of_convexSubdiff_eq_singleton hf hc hx hu hm
    have hx' := interior_subset hx
    have hlow := (mem_convexSubdiff_iff_on_domain hf hx').mp (eq_singleton_iff_unique_mem.mp hu).1
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hm, Metric.tendsto_nhds.mp ht ε hε] with y hy hεy
    have hupp := (mem_convexSubdiff_iff_on_domain hf hy.1).mp hy x hx'
    rw [← neg_sub y x, inner_neg_right] at hupp
    rw [dist_eq_norm] at hεy
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hlow y hy.1])]
    refine le_trans ?_ ((real_inner_le_norm (g y - u) (y - x)).trans
      (mul_le_mul_of_nonneg_right hεy.le (norm_nonneg _)))
    rw [inner_sub_left]
    linarith only [hupp]

theorem differentiableAt_iff_convexSubdiff_eq_singleton (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) :
    DifferentiableAt ℝ (fun y => (f y).toReal) x ↔ ∃ u, convexSubdiff f x = {u} := by
  simp_rw [← hasGradientAt_iff_convexSubdiff_eq_singleton hf hc hx]
  exact ⟨fun h => ⟨_, h.hasGradientAt⟩, fun ⟨_, h⟩ => h.differentiableAt⟩

variable {f : H → ℝ} {s : Set H}

theorem hasGradientAt_iff_convexSubdiff_coe_eq_singleton (hf : ConvexOn ℝ univ f) {x u : H} :
    HasGradientAt f u x ↔ convexSubdiff (fun y => (f y : EReal)) x = {u} := by
  simpa only [EReal.toReal_coe] using hasGradientAt_iff_convexSubdiff_eq_singleton
    (isProperFunction_coe f) (convex_realEpigraph_coe_iff.mpr hf) (x := x) (u := u) (by simp)

theorem continuousOn_gradient_of_convexOn (hs : IsOpen s) (hf : ConvexOn ℝ s f)
    (hd : DifferentiableOn ℝ f s) : ContinuousOn (gradient f) s := by
  classical
  intro x hx
  let F (y : H) : EReal := if y ∈ s then ↑(f y) else ⊤
  have hdom : effectiveDomain F = s := by
    ext y
    by_cases hy : y ∈ s <;> simp [mem_effectiveDomain, F, hy]
  have hp : IsProperFunction F := by
    refine ⟨fun y => ?_, x, hdom.symm ▸ hx⟩
    by_cases hy : y ∈ s <;> simp [F, hy]
  have hc : Convex ℝ (realEpigraph F) := by
    rw [convex_realEpigraph_iff_on_domain hp, hdom]
    exact hf.congr fun y hy => by simp [F, hy]
  have hi : interior (effectiveDomain F) = s := by rw [hdom, hs.interior_eq]
  have he (y : H) (hy : y ∈ s) : convexSubdiff F y = {gradient f y} := by
    apply (hasGradientAt_iff_convexSubdiff_eq_singleton hp hc (hi.symm ▸ hy)).mp
    apply (hd.hasGradientAt (hs.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hy] with z hz
    simp [F, hz]
  apply ContinuousAt.continuousWithinAt
  apply tendsto_of_convexSubdiff_eq_singleton hp hc (hi.symm ▸ hx) (he x hx)
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (eq_singleton_iff_unique_mem.mp (he y hy)).1

open MeasureTheory in
theorem ae_differentiableAt_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {s : Set E} {f : E → ℝ} (hs : IsOpen s) (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ.restrict s, DifferentiableAt ℝ f x := by
  choose K U hU hL using fun x (hx : x ∈ s) => hf.locallyLipschitzOn hs hx
  obtain ⟨t, ht, hcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
    (fun x hx => interior (U x hx)) fun x hx => by
      rw [interior_mem_nhds, ← hs.nhdsWithin_eq hx]
      exact hU x hx
  have ha : ∀ᵐ y ∂μ, ∀ x ∈ t, y ∈ U x x.property → DifferentiableWithinAt ℝ f (U x x.property) y :=
    (ae_ball_iff ht).mpr fun x _ => (hL x x.property).ae_differentiableWithinAt_of_mem
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [ha] with y hy hys
  obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.mp (hcover hys)
  exact (hy x hxt (interior_subset hxy)).differentiableAt (mem_interior_iff_mem_nhds.mp hxy)

end Optimlib
