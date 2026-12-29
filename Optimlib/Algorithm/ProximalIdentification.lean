module

public import Optimlib.Algorithm.GradientMapping
public import Optimlib.Variational.PartialSmoothness

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {g : H → EReal} {t : ℝ} {L : ℝ≥0} {x : ℕ → H} {p : H} {M : Set H}

theorem gradientMapping_sub_gradient_tendsto (hlip : LipschitzWith L (gradient f))
    (hstep : ∀ k, x (k + 1) = proximalGradientStep f g t (x k)) (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun k => gradientMapping f g t (x k) - gradient f (x k)) atTop
      (𝓝 (-gradient f p)) := by
  have hd := (hx.sub ((tendsto_add_atTop_iff_nat 1).mpr hx)).const_smul t⁻¹
  simpa only [gradientMapping, ← hstep, Function.comp_apply, sub_self, smul_zero, zero_sub]
    using hd.sub ((hlip.continuous.tendsto p).comp hx)

theorem IsPartlySmoothAt.identifies_proximalGradient (h : IsPartlySmoothAt g M p)
    (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g) (ht : 0 < t)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep f g t (x k)) (hx : Tendsto x atTop (𝓝 p))
    (hu : -gradient f p ∈ intrinsicInterior ℝ (convexSubdiff g p)) :
    ∀ᶠ k in atTop, x k ∈ M := by
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  refine h.identifies ((tendsto_add_atTop_iff_nat 1).mpr hx)
    (gradientMapping_sub_gradient_tendsto hlip hstep hx) (.of_forall fun k => ?_) hu
  rw [hstep]
  exact gradientMapping_sub_gradient_mem_convexSubdiff hg hgc hgl ht (x k)

theorem proximalGradient_tendsto_identifies (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hp : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep f g t (x k)) :
    ∃ p ∈ minimizers (compositeValue f g) (effectiveDomain g), Tendsto x atTop (𝓝 p) ∧
      ∀ M, IsPartlySmoothAt g M p → -gradient f p ∈ intrinsicInterior ℝ (convexSubdiff g p) →
        ∀ᶠ k in atTop, x k ∈ M := by
  obtain ⟨p, hmin, hx⟩ := proximalGradient_tendsto hc hd hlip hg hgc hgl ht hLt hp hstep
  exact ⟨p, hmin, hx, fun _ h => h.identifies_proximalGradient hlip hg hgc hgl ht hstep hx⟩

end Optimlib
