module

public import Optimlib.Variational.AttouchValue

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : ℕ → H → EReal} {f : H → EReal} {t : ℝ}

private theorem tendsto_prox_of_bounded_envelope (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) {x : H} {a : ℝ}
    (ha : ∀ t : ℝ, 0 < t → moreauEnvelope f t x ≤ a) :
    Tendsto (fun t => prox f t x) (𝓝[>] 0) (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  let e := moreauEnvelope f 1 x
  have hlim : Tendsto (fun t => Real.sqrt (4 * t * (a - e))) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul, Real.sqrt_zero] using ((ht.const_mul 4).mul_const (a - e)).sqrt
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  obtain ⟨ht, ht'⟩ := ht
  have he : (e : EReal) ≤ proxObjective f 1 x (prox f t x) := by
    rw [show (e : EReal) = _ from coe_moreauEnvelope hf hc hl one_pos x]
    exact iInf_le _ _
  rw [proxObjective, ← hf.coe_toReal (prox_mem_convexSubdiff hf hc hl ht x).1, ← EReal.coe_add,
    EReal.coe_le_coe_iff, inv_one, one_mul, halfSquaredDist] at he
  have hv := ha t ht
  rw [moreauEnvelope_eq hf hc hl ht, halfSquaredDist] at hv
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  field_simp at hv
  linarith only [hv, mul_le_mul_of_nonneg_left he ht.le,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖prox f t x - x‖)]

theorem tendsto_prox_nhdsGT_zero (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) {x : H} (hx : x ∈ effectiveDomain f) :
    Tendsto (fun t => prox f t x) (𝓝[>] 0) (𝓝 x) := by
  refine tendsto_prox_of_bounded_envelope hf hc hl (a := (f x).toReal) fun t ht => ?_
  rw [← EReal.coe_le_coe_iff, coe_moreauEnvelope hf hc hl ht, hf.coe_toReal hx]
  exact (iInf_le (proxObjective f t x) x).trans (by simp [proxObjective, halfSquaredDist])

private theorem value_prox_le_envelope (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    f (prox f t x) ≤ (moreauEnvelope f t x : EReal) := by
  rw [moreauEnvelope_eq hf hc hl ht, ← hf.coe_toReal (prox_mem_convexSubdiff hf hc hl ht x).1,
    EReal.toReal_coe, EReal.coe_le_coe_iff, halfSquaredDist]
  exact le_add_of_nonneg_right (by positivity)

private theorem value_le_of_moreauEnvelope_le (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) {x : H} {a : ℝ}
    (ha : ∀ t : ℝ, 0 < t → moreauEnvelope f t x ≤ a) : f x ≤ (a : EReal) := by
  apply (hl.isClosed_preimage (a : EReal)).mem_of_tendsto
    (tendsto_prox_of_bounded_envelope hf hc hl ha)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (value_prox_le_envelope hf hc hl ht x).trans (EReal.coe_le_coe (ha t ht))

variable (hF : ∀ n, IsProperFunction (F n)) (hFc : ∀ n, Convex ℝ (realEpigraph (F n)))
  (hFl : ∀ n, LowerSemicontinuous (F n)) (hf : IsProperFunction f)
  (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)

include hF hFc hFl hf hc hl

private theorem envelope_le_liminf_subseq
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ha : HasSubdiffValueAnchor F f) (ht : 0 < t) {x : H} {φ : ℕ → ℕ} {u : ℕ → H}
    (hφ : StrictMono φ) (hu : Tendsto u atTop (𝓝 x)) :
    (moreauEnvelope f t x : EReal) ≤ liminf (fun n => F (φ n) (u n)) atTop := by
  let p := prox f t x
  let P (n : ℕ) := prox (F n) t x
  have hp := h.tendsto_prox hF hFc hFl hf hc hl ht (tendsto_const_nhds (x := x))
  have he := h.tendsto_moreauEnvelope hF hFc hFl hf hc hl ha ht x
  have hv := tendsto_value_prox_of_tendsto_moreauEnvelope hF hFc hFl hf hc hl ht
    tendsto_const_nhds hp he
  have hm := prox_mem_convexSubdiff hf hc hl ht x
  have hs : Tendsto (fun n => (F (φ n) (P (φ n))).toReal +
      ⟪t⁻¹ • (x - P (φ n)), u n - P (φ n)⟫) atTop
      (𝓝 ((f p).toReal + ⟪t⁻¹ • (x - p), x - p⟫)) := by
    have hp' := hp.comp hφ.tendsto_atTop
    exact (((EReal.tendsto_toReal hm.1 hm.2.1).comp hv).comp hφ.tendsto_atTop).add
      (((tendsto_const_nhds.sub hp').const_smul t⁻¹).inner (hu.sub hp'))
  apply le_trans _ (le_trans (EReal.tendsto_coe.mpr hs).liminf_eq.ge
    (liminf_le_liminf (.of_forall fun n => ?_)))
  · rw [EReal.coe_le_coe_iff, moreauEnvelope_eq hf hc hl ht, halfSquaredDist,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_rev p x]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (half_le_self (sq_nonneg _))
      (inv_pos.mpr ht).le) _
  · have hsub := prox_mem_convexSubdiff (hF (φ n)) (hFc (φ n)) (hFl (φ n)) ht x
    rw [EReal.coe_add, (hF (φ n)).coe_toReal hsub.1]
    exact hsub.2.2 (u n)

private theorem mem_innerLimit_realEpigraph_of_prox
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ha : HasSubdiffValueAnchor F f) (ht : 0 < t) {x : H} {r : ℝ} (hx : f x ≤ (r : EReal)) :
    (prox f t x, r) ∈ innerLimit (fun n => realEpigraph (F n)) := by
  have hp := h.tendsto_prox hF hFc hFl hf hc hl ht (tendsto_const_nhds (x := x))
  have he := h.tendsto_moreauEnvelope hF hFc hFl hf hc hl ha ht x
  have hr : moreauEnvelope f t x ≤ r := by
    rw [← EReal.coe_le_coe_iff, coe_moreauEnvelope hf hc hl ht]
    exact (iInf_le (proxObjective f t x) x).trans (by simpa [proxObjective, halfSquaredDist] using hx)
  refine ⟨fun n => (prox (F n) t x, moreauEnvelope (F n) t x + (r - moreauEnvelope f t x)),
    .of_forall fun n => ?_, ?_⟩
  · exact (value_prox_le_envelope (hF n) (hFc n) (hFl n) ht x).trans
      (EReal.coe_le_coe (le_add_of_nonneg_right (sub_nonneg.mpr hr)))
  · simpa only [add_sub_cancel] using hp.prodMk_nhds (he.add_const (r - moreauEnvelope f t x))

theorem GraphConverges.epiConverges
    (h : GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f))
    (ha : HasSubdiffValueAnchor F f) : EpiConverges F f := by
  constructor
  · rintro ⟨x, r⟩ ⟨φ, hφ, p, hp, ht⟩
    apply value_le_of_moreauEnvelope_le hf hc hl
    intro t hpos
    apply EReal.coe_le_coe_iff.mp
    exact (envelope_le_liminf_subseq hF hFc hFl hf hc hl h ha hpos hφ ht.fst_nhds).trans
      ((liminf_le_liminf (.of_forall fun n => mem_realEpigraph.mp (hp n))).trans
        (EReal.tendsto_coe.mpr ht.snd_nhds).liminf_eq.le)
  · rintro ⟨x, r⟩ hx
    have hfin : x ∈ effectiveDomain f := ne_top_of_le_ne_top (EReal.coe_ne_top _) hx
    apply (isClosed_innerLimit _).mem_of_tendsto
      ((tendsto_prox_nhdsGT_zero hf hc hl hfin).prodMk_nhds (tendsto_const_nhds (x := r)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_innerLimit_realEpigraph_of_prox hF hFc hFl hf hc hl h ha ht hx

theorem epiConverges_iff_graphConverges_convexSubdiff :
    EpiConverges F f ↔ GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f) ∧
      HasSubdiffValueAnchor F f := by
  refine ⟨fun h => ?_, fun ⟨hg, ha⟩ => hg.epiConverges hF hFc hFl hf hc hl ha⟩
  have ht (z : H) := h.tendsto_prox_moreauEnvelope hF hFc hFl hf hc one_pos
    (tendsto_const_nhds (x := z))
  have hg := (graphConverges_convexSubdiff_iff_tendsto_prox hF hFc hFl hf hc hl one_pos).mpr
    (fun z => (ht z).1)
  exact ⟨hg, (hg.hasSubdiffValueAnchor_iff hF hFc hFl hf hc hl one_pos).mpr ⟨0, (ht 0).2.1⟩⟩

theorem epiConverges_iff_tendsto_prox (ht : 0 < t) :
    EpiConverges F f ↔
      (∀ z, Tendsto (fun n => prox (F n) t z) atTop (𝓝 (prox f t z))) ∧
      ∃ z, Tendsto (fun n => moreauEnvelope (F n) t z) atTop (𝓝 (moreauEnvelope f t z)) := by
  rw [epiConverges_iff_graphConverges_convexSubdiff hF hFc hFl hf hc hl,
    ← graphConverges_convexSubdiff_iff_tendsto_prox hF hFc hFl hf hc hl ht]
  exact and_congr_right fun h => h.hasSubdiffValueAnchor_iff hF hFc hFl hf hc hl ht

end Optimlib
