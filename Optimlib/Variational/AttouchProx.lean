module

public import Optimlib.Algorithm.MoreauEnvelope
public import Optimlib.Variational.EpiMinimizers
public import Optimlib.Variational.GraphLimit
import Mathlib.Analysis.Convex.Mul
import Optimlib.Convex.ConvexOperations
import Optimlib.Convex.Epigraph

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib

theorem EpiConverges.minimizer_stability {E : Type*} [MetricSpace E] [ProperSpace E]
    {F : ℕ → E → EReal} {f : E → EReal} (h : EpiConverges F f)
    (hF : ∀ n, IsProperFunction (F n)) (hFl : ∀ n, LowerSemicontinuous (F n))
    (hf : IsProperFunction f) (hb : EventuallyLevelBounded F) {u : ℕ → E}
    (hu : ∀ᶠ n in atTop, u n ∈ argmin (F n)) :
    Tendsto (fun n => ⨅ y, F n y) atTop (𝓝 (⨅ y, f y)) ∧
    (∀ x, MapClusterPt x atTop u → x ∈ argmin f) ∧
    ∀ x, argmin f = {x} → Tendsto u atTop (𝓝 x) := by
  obtain ⟨hv, _, _, _, _, ⟨C, hC, hs⟩, ho⟩ :=
    h.minimization hF hFl hf h.lowerSemicontinuous hb
  have hm (x : E) (hx : MapClusterPt x atTop u) : x ∈ argmin f := by
    obtain ⟨φ, hφ, hφx⟩ := hx.tendsto_subseq
    exact ho (mem_outerLimit_of_tendsto hφ (hφ.tendsto_atTop.eventually hu) hφx)
  refine ⟨hv, hm, fun x hx => ?_⟩
  apply hC.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hu, hs] with n hn hsub using subset_closure (hsub hn)
  · intro y _ hy
    simpa only [hx, mem_singleton_iff] using hm y hy

variable {H : Type*} [NormedAddCommGroup H] {F : ℕ → H → EReal} {f : H → EReal}
  {t : ℝ} {Z : ℕ → H} {z : H}

private theorem mem_realEpigraph_proxObjective {x : H} {r : ℝ} :
    (x, r) ∈ realEpigraph (proxObjective f t z) ↔
      (x, r - t⁻¹ * halfSquaredDist z x) ∈ realEpigraph f := by
  rw [mem_realEpigraph, mem_realEpigraph, proxObjective, EReal.coe_sub,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]

theorem EpiConverges.proxObjective (h : EpiConverges F f) (t : ℝ)
    (hZ : Tendsto Z atTop (𝓝 z)) :
    EpiConverges (fun n => proxObjective (F n) t (Z n)) (proxObjective f t z) := by
  have hq {x : H} {X : ℕ → H} (hx : Tendsto X atTop (𝓝 x))
      {Y : ℕ → H} (hy : Tendsto Y atTop (𝓝 z)) :
      Tendsto (fun n => t⁻¹ * halfSquaredDist (Y n) (X n)) atTop
        (𝓝 (t⁻¹ * halfSquaredDist z x)) :=
    ((((hx.sub hy).norm.pow 2).div_const 2).const_mul _)
  constructor
  · rintro ⟨x, r⟩ ⟨φ, hφ, p, hp, ht⟩
    apply mem_realEpigraph_proxObjective.mpr
    exact h.1 ⟨φ, hφ, fun n => ((p n).1, (p n).2 - t⁻¹ * halfSquaredDist (Z (φ n)) (p n).1),
      fun n => mem_realEpigraph_proxObjective.mp (hp n),
      ht.fst_nhds.prodMk_nhds (ht.snd_nhds.sub (hq ht.fst_nhds (hZ.comp hφ.tendsto_atTop)))⟩
  · rintro ⟨x, r⟩ hr
    obtain ⟨p, hp, ht⟩ := h.2 (mem_realEpigraph_proxObjective.mp hr)
    refine ⟨fun n => ((p n).1, (p n).2 + t⁻¹ * halfSquaredDist (Z n) (p n).1), ?_, ?_⟩
    · filter_upwards [hp] with n hn
      apply mem_realEpigraph_proxObjective.mpr
      rwa [add_sub_cancel_right, Prod.mk.eta]
    · simpa only [sub_add_cancel] using
        ht.fst_nhds.prodMk_nhds (ht.snd_nhds.add (hq ht.fst_nhds hZ))

private theorem proper_proxObjective (hf : IsProperFunction f) (t : ℝ) (z : H) :
    IsProperFunction (proxObjective f t z) := by
  obtain ⟨x, hx⟩ := hf.nonempty
  exact ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot y, EReal.coe_ne_bot _⟩,
    x, EReal.add_ne_top hx (EReal.coe_ne_top _)⟩

private theorem lsc_proxObjective (hl : LowerSemicontinuous f) (t : ℝ) (z : H) :
    LowerSemicontinuous (proxObjective f t z) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph] at hl ⊢
  have he : realEpigraph (proxObjective f t z) =
      (fun p : H × ℝ => (p.1, p.2 - t⁻¹ * halfSquaredDist z p.1)) ⁻¹' realEpigraph f :=
    Set.ext fun _ => mem_realEpigraph_proxObjective
  rw [he]
  exact hl.preimage (by unfold halfSquaredDist; fun_prop)

variable [InnerProductSpace ℝ H]

private theorem convex_proxObjective (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (ht : 0 < t) (z : H) : Convex ℝ (realEpigraph (proxObjective f t z)) := by
  refine convex_realEpigraph_add (g := fun x => ↑(t⁻¹ * halfSquaredDist z x)) hf.ne_bot
    (fun _ => EReal.coe_ne_bot _) hc (convex_realEpigraph_coe_iff.mpr ?_)
  have h := ((convexOn_dist z convex_univ).pow (fun _ _ => dist_nonneg) 2).smul
    (show 0 ≤ t⁻¹ / 2 by positivity)
  simpa only [halfSquaredDist, dist_eq_norm, Pi.pow_apply, smul_eq_mul, div_mul_eq_mul_div,
    mul_div_assoc] using h

variable [FiniteDimensional ℝ H]

private theorem eventuallyLevelBounded_of_convex (h : EpiConverges F f)
    (hFc : ∀ n, Convex ℝ (realEpigraph (F n))) (hf : IsProperFunction f)
    (hb : ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)}) : EventuallyLevelBounded F := by
  intro a
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨b, hxb, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hx)
  let c := max a b
  have hxc : f x < (c : EReal) := hxb.trans_le (EReal.coe_le_coe (le_max_right _ _))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball x).mp (hb c)
  obtain ⟨u, hu, hv⟩ := h.recovery x
  refine ⟨Metric.ball x R, Metric.isBounded_ball, ?_⟩
  have hs : ∀ᶠ n in atTop, ∀ y ∈ Metric.sphere x R, (c : EReal) < F n y := by
    by_contra! he
    obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop he
    choose y hy hy' using hp
    obtain ⟨w, hw, ψ, hψ, ht⟩ := (isCompact_sphere x R).tendsto_subseq hy
    have hw' : f w ≤ (c : EReal) := (h.le_liminf_subseq (hφ.comp hψ) ht).trans
      (liminf_le_of_frequently_le (.of_forall fun n => hy' (ψ n)))
    exact (Metric.mem_sphere.mp hw).not_lt (Metric.mem_ball.mp (hR hw'))
  filter_upwards [hs, hu.eventually_mem (Metric.isOpen_ball.mem_nhds (hR hxc.le)),
    hv.eventually_lt_const hxc] with n hn hun hvn
  intro y hy
  by_contra hny
  have hconv : Convex ℝ {w | F n w ≤ (c : EReal)} := by
    intro p hp q hq u v hu hv huv
    have hmem := hFc n (x := (p, c)) hp (y := (q, c)) hq hu hv huv
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, huv, one_mul,
      mem_realEpigraph, mem_ofPred_eq] using hmem
  obtain ⟨w, hw, hw'⟩ := hconv.isPreconnected.intermediate_value hvn.le
    (le_trans hy (EReal.coe_le_coe (le_max_left a b)))
    (continuous_id.dist (continuous_const (y := x))).continuousOn
    (show R ∈ Icc (dist (u n) x) (dist y x) from
      ⟨(Metric.mem_ball.mp hun).le, le_of_not_gt hny⟩)
  exact (hn w (Metric.mem_sphere.mpr hw')).not_ge hw

private theorem bounded_proxObjective (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (z : H) (a : ℝ) :
    Bornology.IsBounded {x | proxObjective f t z x ≤ (a : EReal)} := by
  let e := moreauEnvelope f (2 * t) z
  refine (Metric.isBounded_iff_subset_closedBall z).mpr ⟨Real.sqrt (4 * t * (a - e)),
    fun x hx => ?_⟩
  have he : (e : EReal) ≤ proxObjective f (2 * t) z x := by
    rw [show (e : EReal) = _ from coe_moreauEnvelope hf hc hl (by positivity : 0 < 2 * t) z]
    exact iInf_le _ _
  change proxObjective f t z x ≤ (a : EReal) at hx
  have hx' : f x ≠ ⊤ := by
    intro htop
    rw [proxObjective, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hx
    exact EReal.coe_ne_top _ (top_le_iff.mp hx)
  rw [proxObjective, ← hf.coe_toReal hx', ← EReal.coe_add, EReal.coe_le_coe_iff,
    halfSquaredDist] at he hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  field_simp at he hx
  linarith only [he, hx]

theorem EpiConverges.eventuallyLevelBounded_proxObjective (h : EpiConverges F f)
    (hF : ∀ n, IsProperFunction (F n)) (hFc : ∀ n, Convex ℝ (realEpigraph (F n)))
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (ht : 0 < t)
    (hZ : Tendsto Z atTop (𝓝 z)) :
    EventuallyLevelBounded (fun n => Optimlib.proxObjective (F n) t (Z n)) :=
  eventuallyLevelBounded_of_convex (h.proxObjective t hZ)
    (fun n => convex_proxObjective (hF n) (hFc n) ht (Z n)) (proper_proxObjective hf t z)
    (bounded_proxObjective hf hc h.lowerSemicontinuous ht z)

theorem lipschitzWith_prox (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) : LipschitzWith 1 (prox f t) := by
  apply IsFirmlyNonexpansive.lipschitz
  intro x y
  rw [real_inner_comm]
  exact prox_norm_sub_sq_le_inner hf hc hl ht x y

theorem prox_add_smul_eq_iff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x u : H) :
    prox f t (x + t • u) = x ↔ u ∈ convexSubdiff f x := by
  rw [prox_eq_iff hf hc hl ht, add_sub_cancel_left, inv_smul_smul₀ ht.ne']

private theorem argmin_proxObjective (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (z : H) :
    argmin (proxObjective f t z) = {prox f t z} := by
  ext x
  rw [(proper_proxObjective hf t z).mem_argmin_iff, mem_singleton_iff, eq_comm,
    prox_eq_iff_isMinOn hf hc hl ht, isMinOn_univ_iff, le_iInf_iff]

variable (hF : ∀ n, IsProperFunction (F n)) (hFc : ∀ n, Convex ℝ (realEpigraph (F n)))
  (hFl : ∀ n, LowerSemicontinuous (F n)) (hf : IsProperFunction f)
  (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)

include hF hFc hFl hf hc hl

theorem GraphConverges.tendsto_prox (h : GraphConverges (fun n => convexSubdiff (F n))
    (convexSubdiff f)) (ht : 0 < t) (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => prox (F n) t (Z n)) atTop (𝓝 (prox f t z)) := by
  obtain ⟨X, U, hm, hx, hu⟩ := (graphConverges_iff.mp h).2 _ _
    (prox_mem_convexSubdiff hf hc hl ht z)
  have hv : Tendsto (fun n => X n + t • U n) atTop (𝓝 z) := by
    simpa only [smul_inv_smul₀ ht.ne', add_sub_cancel] using hx.add (hu.const_smul t)
  apply hx.congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun n => dist (X n + t • U n) (Z n)) atTop (𝓝 0) by
      simpa only [dist_self] using hv.dist hZ)
  filter_upwards [hm] with n hn
  simpa only [(prox_add_smul_eq_iff (hF n) (hFc n) (hFl n) ht _ _).mpr hn, NNReal.coe_one,
    one_mul] using (lipschitzWith_prox (hF n) (hFc n) (hFl n) ht).dist_le_mul
      (X n + t • U n) (Z n)

theorem graphConverges_convexSubdiff_iff_tendsto_prox (ht : 0 < t) :
    GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f) ↔
      ∀ z, Tendsto (fun n => prox (F n) t z) atTop (𝓝 (prox f t z)) := by
  refine ⟨fun h _ => h.tendsto_prox hF hFc hFl hf hc hl ht tendsto_const_nhds,
    fun h => graphConverges_iff.mpr ⟨?_, ?_⟩⟩
  · intro φ hφ X U x u hx hu hm
    apply (prox_add_smul_eq_iff hf hc hl ht x u).mp
    apply tendsto_nhds_unique ((h (x + t • u)).comp hφ.tendsto_atTop)
    apply hx.congr_dist
    have hv := hx.add (hu.const_smul t)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp hv)
    filter_upwards [hm] with n hn
    simpa only [Function.comp_apply, (prox_add_smul_eq_iff (hF (φ n)) (hFc (φ n))
      (hFl (φ n)) ht _ _).mpr hn, NNReal.coe_one, one_mul] using
      (lipschitzWith_prox (hF (φ n)) (hFc (φ n)) (hFl (φ n)) ht).dist_le_mul
        (X n + t • U n) (x + t • u)
  · intro x u hu
    have hx := h (x + t • u)
    rw [(prox_add_smul_eq_iff hf hc hl ht _ _).mpr hu] at hx
    refine ⟨_, _, .of_forall fun n => prox_mem_convexSubdiff (hF n) (hFc n) (hFl n) ht
      (x + t • u), hx, ?_⟩
    simpa only [add_sub_cancel_left, inv_smul_smul₀ ht.ne'] using
      ((tendsto_const_nhds (x := x + t • u)).sub hx).const_smul t⁻¹

theorem graphConverges_convexSubdiff_iff_exists_tendsto_prox :
    GraphConverges (fun n => convexSubdiff (F n)) (convexSubdiff f) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ z, Tendsto (fun n => prox (F n) t z) atTop (𝓝 (prox f t z)) := by
  constructor
  · exact fun h => ⟨1, one_pos, (graphConverges_convexSubdiff_iff_tendsto_prox hF hFc hFl
      hf hc hl one_pos).mp h⟩
  · rintro ⟨t, ht, h⟩
    exact (graphConverges_convexSubdiff_iff_tendsto_prox hF hFc hFl hf hc hl ht).mpr h

theorem tendsto_value_prox_of_tendsto_moreauEnvelope (ht : 0 < t)
    (hZ : Tendsto Z atTop (𝓝 z))
    (hp : Tendsto (fun n => prox (F n) t (Z n)) atTop (𝓝 (prox f t z)))
    (he : Tendsto (fun n => moreauEnvelope (F n) t (Z n)) atTop (𝓝 (moreauEnvelope f t z))) :
    Tendsto (fun n => F n (prox (F n) t (Z n))) atTop (𝓝 (f (prox f t z))) := by
  have hq := (((hp.sub hZ).norm.pow 2).div_const 2).const_mul t⁻¹
  have hv := EReal.tendsto_coe.mpr (he.sub hq)
  simp only [moreauEnvelope_eq hf hc hl ht, moreauEnvelope_eq (hF _) (hFc _) (hFl _) ht,
    halfSquaredDist, add_sub_cancel_right, hf.coe_toReal (prox_mem_convexSubdiff hf hc hl ht _).1,
    (hF _).coe_toReal (prox_mem_convexSubdiff (hF _) (hFc _) (hFl _) ht _).1] at hv
  exact hv

omit hl in
theorem EpiConverges.tendsto_prox_moreauEnvelope (h : EpiConverges F f) (ht : 0 < t)
    (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => prox (F n) t (Z n)) atTop (𝓝 (prox f t z)) ∧
    Tendsto (fun n => moreauEnvelope (F n) t (Z n)) atTop (𝓝 (moreauEnvelope f t z)) ∧
    Tendsto (fun n => F n (prox (F n) t (Z n))) atTop (𝓝 (f (prox f t z))) := by
  have hl := h.lowerSemicontinuous
  have hb := h.eventuallyLevelBounded_proxObjective hF hFc hf hc ht hZ
  obtain ⟨hv, _, hu⟩ := (h.proxObjective t hZ).minimizer_stability
    (fun n => proper_proxObjective (hF n) t (Z n)) (fun n => lsc_proxObjective (hFl n) t (Z n))
    (proper_proxObjective hf t z) hb (u := fun n => prox (F n) t (Z n))
    (.of_forall fun n => by rw [argmin_proxObjective (hF n) (hFc n) (hFl n) ht]; exact rfl)
  have hp := hu _ (argmin_proxObjective hf hc hl ht z)
  obtain ⟨h₁, h₂⟩ := moreauEnvelopeValue_finite hf hc hl ht z
  have he : Tendsto (fun n => moreauEnvelope (F n) t (Z n)) atTop (𝓝 (moreauEnvelope f t z)) :=
    (EReal.tendsto_toReal h₁ h₂).comp hv
  exact ⟨hp, he, tendsto_value_prox_of_tendsto_moreauEnvelope hF hFc hFl hf hc hl ht hZ hp he⟩

end Optimlib
