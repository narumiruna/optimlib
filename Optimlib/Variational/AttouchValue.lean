module

public import Optimlib.Variational.AttouchProx
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace NNReal

namespace Optimlib

private theorem uniformOn_of_lipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : ℕ → X → Y} {f : X → Y} {K : Set X} {L : ℝ≥0}
    (hF : ∀ n, LipschitzWith L (F n)) (hf : LipschitzWith L f)
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hK : IsCompact K) :
    TendstoUniformlyOn F f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra! h
  obtain ⟨φ, hφ, hm⟩ := extraction_of_frequently_atTop h
  choose u hu hu' using hm
  obtain ⟨x, _, ψ, hψ, ht⟩ := hK.tendsto_subseq hu
  have hv : Tendsto (fun n => F (φ (ψ n)) (u (ψ n))) atTop (𝓝 (f x)) := by
    apply ((hp x).comp (hφ.comp hψ).tendsto_atTop).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hF (φ (ψ n))).dist_le_mul _ _) ?_
    simpa only [Function.comp_apply, dist_self, mul_zero] using
      ((tendsto_const_nhds (x := x)).dist ht).const_mul (L : ℝ)
  have hle := ge_of_tendsto (((hf.continuous.tendsto x).comp ht).dist hv)
    (.of_forall fun n => hu' (ψ n))
  rw [dist_self] at hle
  exact hε.not_ge hle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def HasSubdiffValueAnchor (F : ℕ → H → EReal) (f : H → EReal) : Prop :=
  ∃ (x u : H) (X U : ℕ → H), u ∈ convexSubdiff f x ∧
    (∀ n, U n ∈ convexSubdiff (F n) (X n)) ∧ Tendsto X atTop (𝓝 x) ∧ Tendsto U atTop (𝓝 u) ∧
    Tendsto (fun n => F n (X n)) atTop (𝓝 (f x))

variable [FiniteDimensional ℝ H] {F : ℕ → H → EReal} {f : H → EReal} {t : ℝ} {K : Set H}
  (hF : ∀ n, IsProperFunction (F n)) (hFc : ∀ n, Convex ℝ (realEpigraph (F n)))
  (hFl : ∀ n, LowerSemicontinuous (F n)) (hf : IsProperFunction f)
  (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)

include hF hFc hFl hf hc hl

theorem GraphConverges.tendstoUniformlyOn_prox
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ht : 0 < t) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => prox (F n) t) (prox f t) atTop K :=
  uniformOn_of_lipschitz (fun n => lipschitzWith_prox (hF n) (hFc n) (hFl n) ht)
    (lipschitzWith_prox hf hc hl ht)
    ((graphConverges_convexSubdiff_iff_tendsto_prox hF hFc hFl hf hc hl ht).mp h) hK

theorem GraphConverges.tendstoUniformlyOn_gradient_moreauEnvelope
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ht : 0 < t) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => gradient (moreauEnvelope (F n) t))
      (gradient (moreauEnvelope f t)) atTop K := by
  refine uniformOn_of_lipschitz
    (fun n => lipschitzWith_gradient_moreauEnvelope (hF n) (hFc n) (hFl n) ht)
    (lipschitzWith_gradient_moreauEnvelope hf hc hl ht) (fun z => ?_) hK
  simp only [(hasGradientAt_moreauEnvelope hf hc hl ht z).gradient,
    (hasGradientAt_moreauEnvelope (hF _) (hFc _) (hFl _) ht z).gradient]
  exact (tendsto_const_nhds.sub
    (h.tendsto_prox hF hFc hFl hf hc hl ht tendsto_const_nhds)).const_smul t⁻¹

private theorem anchor_centers (ha : HasSubdiffValueAnchor F f) (ht : 0 < t) :
    ∃ (z : H) (Z : ℕ → H), Tendsto Z atTop (𝓝 z) ∧
      Tendsto (fun n => moreauEnvelope (F n) t (Z n)) atTop (𝓝 (moreauEnvelope f t z)) := by
  obtain ⟨x, u, X, U, hu, hU, hx, hv, hval⟩ := ha
  have hz := hx.add (hv.const_smul t)
  refine ⟨_, _, hz, ?_⟩
  simp only [moreauEnvelope_eq hf hc hl ht, moreauEnvelope_eq (hF _) (hFc _) (hFl _) ht,
    (prox_add_smul_eq_iff hf hc hl ht _ _).mpr hu,
    (prox_add_smul_eq_iff (hF _) (hFc _) (hFl _) ht _ _).mpr (hU _)]
  exact ((EReal.tendsto_toReal hu.1 hu.2.1).comp hval).add
    ((((hx.sub hz).norm.pow 2).div_const 2).const_mul _)

theorem GraphConverges.tendstoUniformlyOn_moreauEnvelope
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ha : HasSubdiffValueAnchor F f) (ht : 0 < t) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => moreauEnvelope (F n) t) (moreauEnvelope f t) atTop K := by
  obtain ⟨z, Z, hz, he⟩ := anchor_centers hF hFc hFl hf hc hl ha ht
  let d (n : ℕ) := moreauEnvelope f t - moreauEnvelope (F n) t
  have hd : Tendsto (fun n => ‖d n (Z n)‖) atTop (𝓝 0) := by
    simpa only [d, Pi.sub_apply, Function.comp_apply, sub_self, norm_zero] using
      ((((hasGradientAt_moreauEnvelope hf hc hl ht z).continuousAt.tendsto).comp hz).sub he).norm
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall z).mp hK.isBounded
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : K ⊆ Metric.closedBall z R := hr.trans (Metric.closedBall_subset_closedBall
    (le_max_left _ _))
  have hg := h.tendstoUniformlyOn_gradient_moreauEnvelope hF hFc hFl hf hc hl ht
    (isCompact_closedBall z R)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := (ε / 2) / (2 * R)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hd.eventually_lt_const (half_pos hε), hz.eventually_mem
    (Metric.closedBall_mem_nhds z hR), Metric.tendstoUniformlyOn_iff.mp hg δ hδ] with n hn hZ hgn
  intro y hy
  have hdiff (w : H) := (hasGradientAt_moreauEnvelope hf hc hl ht w).hasFDerivAt.sub
    (hasGradientAt_moreauEnvelope (hF n) (hFc n) (hFl n) ht w).hasFDerivAt
  have hbound (w : H) (hw : w ∈ Metric.closedBall z R) : ‖fderiv ℝ (d n) w‖ ≤ δ := by
    rw [show fderiv ℝ (d n) w = _ from (hdiff w).fderiv, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm,
      ← (hasGradientAt_moreauEnvelope hf hc hl ht w).gradient,
      ← (hasGradientAt_moreauEnvelope (hF n) (hFc n) (hFl n) ht w).gradient]
    exact (hgn w hw).le
  have hmv := (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (hdiff w).differentiableAt) hbound hZ (hKR hy)
  have hdist : ‖y - Z n‖ ≤ 2 * R := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_right _ _ z).trans (add_le_add (hKR hy) hZ)
  rw [dist_eq_norm]
  calc
    ‖d n y‖ ≤ ‖d n y - d n (Z n)‖ + ‖d n (Z n)‖ := norm_le_norm_sub_add _ _
    _ < δ * (2 * R) + ε / 2 :=
      add_lt_add_of_le_of_lt (hmv.trans (mul_le_mul_of_nonneg_left hdist hδ.le)) hn
    _ = ε := by rw [show δ * (2 * R) = ε / 2 from div_mul_cancel₀ _ (by positivity), add_halves]

theorem GraphConverges.tendsto_moreauEnvelope
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ha : HasSubdiffValueAnchor F f) (ht : 0 < t) (z : H) :
    Tendsto (fun n => moreauEnvelope (F n) t z) atTop (𝓝 (moreauEnvelope f t z)) :=
  (h.tendstoUniformlyOn_moreauEnvelope hF hFc hFl hf hc hl ha ht
    (isCompact_singleton (x := z))).tendsto_at rfl

theorem GraphConverges.hasSubdiffValueAnchor_iff
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f)) (ht : 0 < t) :
    HasSubdiffValueAnchor F f ↔
      ∃ z, Tendsto (fun n => moreauEnvelope (F n) t z) atTop (𝓝 (moreauEnvelope f t z)) := by
  refine ⟨fun ha => ⟨0, h.tendsto_moreauEnvelope hF hFc hFl hf hc hl ha ht 0⟩, ?_⟩
  rintro ⟨z, he⟩
  have hp := h.tendsto_prox hF hFc hFl hf hc hl ht (tendsto_const_nhds (x := z))
  exact ⟨_, _, _, _, prox_mem_convexSubdiff hf hc hl ht z,
    fun n => prox_mem_convexSubdiff (hF n) (hFc n) (hFl n) ht z, hp,
    (tendsto_const_nhds.sub hp).const_smul t⁻¹,
    tendsto_value_prox_of_tendsto_moreauEnvelope hF hFc hFl hf hc hl ht tendsto_const_nhds hp he⟩

theorem GraphConverges.hasSubdiffValueAnchor_iff_exists_tendsto_moreauEnvelope
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f)) :
    HasSubdiffValueAnchor F f ↔ ∃ t : ℝ, 0 < t ∧
      ∃ z, Tendsto (fun n => moreauEnvelope (F n) t z) atTop (𝓝 (moreauEnvelope f t z)) := by
  constructor
  · exact fun ha => ⟨1, one_pos, (h.hasSubdiffValueAnchor_iff hF hFc hFl hf hc hl one_pos).mp ha⟩
  · rintro ⟨t, ht, he⟩
    exact (h.hasSubdiffValueAnchor_iff hF hFc hFl hf hc hl ht).mpr he

end Optimlib
