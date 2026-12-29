import Optimlib

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.Attouch

noncomputable section

def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_tendsto : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def affine (b x : ℝ) : EReal := ↑(x + b)

theorem affine_data (b : ℝ) : IsProperFunction (affine b) ∧ Convex ℝ (realEpigraph (affine b)) ∧
    LowerSemicontinuous (affine b) :=
  ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr
    ((convexOn_id convex_univ).add (convexOn_const b convex_univ)),
    (EReal.continuous_coe_iff.mpr (continuous_id.add continuous_const)).lowerSemicontinuous⟩

theorem affine_epi : EpiConverges (fun n => affine (step n)) (affine 0) := by
  have h {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n => affine (step n) (u n)) atTop (𝓝 (affine 0 x)) :=
    EReal.tendsto_coe.mpr (hu.add step_tendsto)
  exact epiConverges_iff.mpr ⟨fun _ _ hu => (h hu).liminf_eq.ge,
    fun _ => ⟨_, tendsto_const_nhds, (h tendsto_const_nhds).limsup_eq.le⟩⟩

theorem noncoercive_affine :
    ¬ EventuallyLevelBounded (fun n => affine (step n)) ∧
    EventuallyLevelBounded (fun n => proxObjective (affine (step n)) 2 (3 + step n)) ∧
    Tendsto (fun n => prox (affine (step n)) 2 (3 + step n)) atTop (𝓝 1) ∧
    Tendsto (fun n => moreauEnvelope (affine (step n)) 2 (3 + step n)) atTop (𝓝 2) ∧
    Tendsto (fun n => affine (step n) (prox (affine (step n)) 2 (3 + step n))) atTop (𝓝 1) := by
  obtain ⟨hf, hc, hl⟩ := affine_data 0
  have ht : (0 : ℝ) < 2 := two_pos
  have hz : Tendsto (fun n => 3 + step n) atTop (𝓝 3) := by simpa using step_tendsto.const_add 3
  have hp : prox (affine 0) 2 3 = 1 := by
    rw [prox_eq_iff hf hc hl ht]
    unfold affine
    rw [mem_convexSubdiff_coe_iff]
    intro y
    norm_num [Real.inner_apply]
  have he : moreauEnvelope (affine 0) 2 3 = 2 := by
    rw [moreauEnvelope_eq hf hc hl ht, hp]
    norm_num [affine, halfSquaredDist]
  refine ⟨?_, affine_epi.eventuallyLevelBounded_proxObjective (fun n => (affine_data _).1)
    (fun n => (affine_data _).2.1) hf hc ht hz, ?_⟩
  · intro h
    obtain ⟨C, hC, hs⟩ := h 0
    obtain ⟨a, ha⟩ := hC.bddBelow
    obtain ⟨n, hn⟩ := hs.exists
    have := ha (hn (show affine (step n) (min a 0 - step n - 1) ≤ ((0 : ℝ) : EReal) from
      EReal.coe_le_coe (by linarith [min_le_right a 0])))
    linarith [min_le_left a 0, step_pos n]
  · simpa only [hp, he, show affine 0 1 = 1 by simp [affine]] using
      affine_epi.tendsto_prox_moreauEnvelope (fun n => (affine_data _).1)
        (fun n => (affine_data _).2.1) (fun n => (affine_data _).2.2) hf hc ht hz

def pin (a : ℝ) := convexIndicator {a}

theorem pin_proper (a : ℝ) : IsProperFunction (pin a) :=
  isProperFunction_convexIndicator_iff.mpr (singleton_nonempty _)

theorem pin_convex (a : ℝ) : Convex ℝ (realEpigraph (pin a)) :=
  convex_realEpigraph_convexIndicator (convex_singleton _)

theorem pin_lsc (a : ℝ) : LowerSemicontinuous (pin a) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, pin, realEpigraph_convexIndicator]
  exact isClosed_singleton.prod isClosed_Ici

theorem prox_pin (a z : ℝ) {t : ℝ} (ht : 0 < t) : prox (pin a) t z = a := by
  rw [pin, prox_convexIndicator_eq_iff (singleton_nonempty _) isClosed_singleton
    (convex_singleton _) ht]
  simp [mem_minimizers_iff, isMinOn_iff]

theorem pin_anchor : Tendsto (fun n => moreauEnvelope (pin (step n)) 2 3) atTop
    (𝓝 (moreauEnvelope (pin 0) 2 3)) ∧ moreauEnvelope (pin 0) 2 3 = 9 / 4 := by
  have he (a : ℝ) : moreauEnvelope (pin a) 2 3 = dist 3 a ^ 2 / (2 * 2) := by
    rw [pin, moreauEnvelope_convexIndicator (singleton_nonempty _) isClosed_singleton
      (convex_singleton _) two_pos, Metric.infDist_singleton]
  simp only [he]
  exact ⟨((tendsto_const_nhds.dist step_tendsto).pow 2).div_const _, by norm_num⟩

theorem moving_closed_set : EpiConverges (fun n => pin (step n)) (pin 0) ∧
    ¬ Tendsto (fun n => pin (step n) 0) atTop (𝓝 (pin 0 0)) := by
  constructor
  · refine (epiConverges_iff_tendsto_prox (fun n => pin_proper (step n))
      (fun n => pin_convex _) (fun n => pin_lsc _) (pin_proper 0) (pin_convex 0) (pin_lsc 0)
      two_pos).mpr ⟨fun z => ?_, 3, pin_anchor.1⟩
    simpa only [prox_pin _ _ two_pos] using step_tendsto
  · intro h
    have he (n : ℕ) : pin (step n) 0 = ⊤ := convexIndicator_of_notMem (step_pos n).ne
    have := tendsto_nhds_unique_of_forall h tendsto_const_nhds he
    simp [pin] at this

theorem moving_pin_centers {Z : ℕ → ℝ} (hz : Tendsto Z atTop (𝓝 3)) :
    EpiConverges (fun n => proxObjective (pin (step n)) 2 (Z n)) (proxObjective (pin 0) 2 3) ∧
    EventuallyLevelBounded (fun n => proxObjective (pin (step n)) 2 (Z n)) ∧
    Tendsto (fun n => prox (pin (step n)) 2 (Z n)) atTop (𝓝 0) ∧
    Tendsto (fun n => moreauEnvelope (pin (step n)) 2 (Z n)) atTop (𝓝 (9 / 4)) ∧
    Tendsto (fun n => pin (step n) (prox (pin (step n)) 2 (Z n))) atTop (𝓝 0) := by
  have h := moving_closed_set.1
  have hF := fun n => pin_proper (step n)
  have hFc := fun n => pin_convex (step n)
  refine ⟨h.proxObjective 2 hz, h.eventuallyLevelBounded_proxObjective hF hFc (pin_proper 0)
    (pin_convex 0) two_pos hz, ?_⟩
  simpa only [prox_pin 0 3 two_pos, pin_anchor.2, show pin 0 0 = 0 by simp [pin]] using
    h.tendsto_prox_moreauEnvelope hF hFc (fun _ => pin_lsc _) (pin_proper 0) (pin_convex 0)
      two_pos hz

theorem moving_pin_limits {t : ℝ} (ht : 0 < t) {K : Set ℝ} (hK : IsCompact K) :
    GraphConverges (fun n => convexSubdiff (pin (step n))) (convexSubdiff (pin 0)) ∧
    HasSubdiffValueAnchor (fun n => pin (step n)) (pin 0) ∧
    TendstoUniformlyOn (fun n => prox (pin (step n)) t) (prox (pin 0) t) atTop K ∧
    TendstoUniformlyOn (fun n => gradient (moreauEnvelope (pin (step n)) t))
      (gradient (moreauEnvelope (pin 0) t)) atTop K ∧
    TendstoUniformlyOn (fun n => moreauEnvelope (pin (step n)) t) (moreauEnvelope (pin 0) t)
      atTop K := by
  have hF := fun n => pin_proper (step n)
  have hFc := fun n => pin_convex (step n)
  have hFl := fun n => pin_lsc (step n)
  obtain ⟨h, ha⟩ := (epiConverges_iff_graphConverges_convexSubdiff hF hFc hFl (pin_proper 0)
    (pin_convex 0) (pin_lsc 0)).mp moving_closed_set.1
  exact ⟨h, ha,
    h.tendstoUniformlyOn_prox hF hFc hFl (pin_proper 0) (pin_convex 0) (pin_lsc 0) ht hK,
    h.tendstoUniformlyOn_gradient_moreauEnvelope hF hFc hFl (pin_proper 0) (pin_convex 0)
      (pin_lsc 0) ht hK,
    h.tendstoUniformlyOn_moreauEnvelope hF hFc hFl (pin_proper 0) (pin_convex 0) (pin_lsc 0)
      ha ht hK⟩

theorem moving_pin_minimizers {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u n ∈ argmin (pin (step n))) :
    Tendsto (fun n => ⨅ y, pin (step n) y) atTop (𝓝 (⨅ y, pin 0 y)) ∧
    (∀ x, MapClusterPt x atTop u → x ∈ argmin (pin 0)) ∧ Tendsto u atTop (𝓝 0) := by
  have hb : EventuallyLevelBounded (fun n => pin (step n)) := by
    intro a
    refine ⟨_, Metric.isBounded_Icc 0 1, .of_forall fun n x hx => ?_⟩
    by_cases h : x = step n
    · rw [h]
      exact ⟨(step_pos n).le, (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp)⟩
    · simp [pin, h] at hx
  have ha : argmin (pin 0) = {(0 : ℝ)} := by
    simpa [minimizers, pin, isMinOn_iff] using
      argmin_add_convexIndicator (fun _ : ℝ => (0 : ℝ)) {0}
  obtain ⟨hv, hc, ht⟩ := moving_closed_set.1.minimizer_stability (fun n => pin_proper _)
    (fun n => pin_lsc _) (pin_proper 0) hb hu
  exact ⟨hv, hc, ht 0 ha⟩

def boundary := fenchelConjugate (fun x : ℝ => (Real.exp x : EReal))

def movingBoundary (n : ℕ) (x : ℝ) := boundary (x + -step n)

theorem boundary_graph :
    GraphConverges (fun n => convexSubdiff (movingBoundary n)) (convexSubdiff boundary) ∧
    HasSubdiffValueAnchor movingBoundary boundary ∧ EpiConverges movingBoundary boundary := by
  have hf : IsLegendre boundary := isLegendre_exp.fenchelConjugate
  have hF (n : ℕ) : IsProperFunction (movingBoundary n) := by
    refine ⟨fun _ => hf.proper.ne_bot _, step n, ?_⟩
    simp [mem_effectiveDomain, movingBoundary, boundary, fenchelConjugate_exp_zero]
  have hFc (n : ℕ) : Convex ℝ (realEpigraph (movingBoundary n)) :=
    convex_realEpigraph_comp_affineMap (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (-step n)) hf.convex
  have hFl (n : ℕ) : LowerSemicontinuous (movingBoundary n) :=
    hf.closed.comp (continuous_id.add continuous_const)
  have hg := (graphConverges_convexSubdiff_iff_tendsto_prox hF hFc hFl hf.proper hf.convex
    hf.closed two_pos).mpr (by
      intro z
      have he (n : ℕ) : prox (movingBoundary n) 2 z = prox boundary 2 (z - step n) + step n := by
        rw [prox_eq_iff (hF n) (hFc n) (hFl n) two_pos]
        unfold movingBoundary
        rw [convexSubdiff_translate, add_neg_cancel_right, add_comm _ (step n), ← sub_sub]
        exact prox_mem_convexSubdiff hf.proper hf.convex hf.closed two_pos _
      have hp :=
        (lipschitzWith_prox hf.proper hf.convex hf.closed two_pos).continuous.tendsto (z - 0)
      simp only [he]
      simpa only [Function.comp_apply, sub_zero, add_zero] using
        (hp.comp (tendsto_const_nhds.sub step_tendsto)).add step_tendsto)
  let x := prox boundary 1 0
  let v := (1 : ℝ)⁻¹ • (0 - x)
  have hv : v ∈ convexSubdiff boundary x :=
    prox_mem_convexSubdiff hf.proper hf.convex hf.closed one_pos 0
  have ha : HasSubdiffValueAnchor movingBoundary boundary := by
    refine ⟨x, v, fun n => x + step n, fun _ => v, hv, fun n => ?_, ?_, tendsto_const_nhds, ?_⟩
    · unfold movingBoundary
      rwa [convexSubdiff_translate, add_neg_cancel_right]
    · simpa using step_tendsto.const_add x
    · simp only [movingBoundary, add_neg_cancel_right]
      exact tendsto_const_nhds
  exact ⟨hg, ha, hg.epiConverges hF hFc hFl hf.proper hf.convex hf.closed ha⟩

theorem boundary_recovery : boundary 0 = 0 ∧ convexSubdiff boundary 0 = ∅ ∧
    (∀ n, movingBoundary n 0 = ⊤) ∧
    (∃ u, Tendsto u atTop (𝓝 0) ∧ Tendsto (fun n => movingBoundary n (u n)) atTop (𝓝 0)) ∧
    boundary (-1) = ⊤ ∧
    ∃ u, Tendsto u atTop (𝓝 (-1)) ∧ Tendsto (fun n => movingBoundary n (u n)) atTop (𝓝 ⊤) := by
  have h0 : boundary 0 = 0 := fenchelConjugate_exp_zero
  have ht : boundary (-1) = ⊤ := fenchelConjugate_exp_of_neg (by norm_num)
  have h := boundary_graph.2.2
  refine ⟨h0, ?_, fun n => ?_, h0 ▸ h.recovery 0, ht, ht ▸ h.recovery (-1)⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hm := (mem_convexSubdiff_iff_mem_convexSubdiff_conjugate isLegendre_exp.proper
      isLegendre_exp.convex isLegendre_exp.closed u 0).mpr hu
    have hle := (mem_convexSubdiff_coe_iff.mp hm) (u - 1)
    simp only [inner_zero_left, add_zero] at hle
    exact (Real.exp_lt_exp.mpr (sub_lt_self _ one_pos)).not_ge hle
  · exact fenchelConjugate_exp_of_neg (by simpa using step_pos n)

theorem constant_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {f : H → EReal} (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    let g := fun y => f y + ((1 : ℝ) : EReal)
    convexSubdiff g = convexSubdiff f ∧ (∀ t : ℝ, 0 < t → prox g t = prox f t) ∧
    GraphConverges (fun _ => convexSubdiff g) (convexSubdiff f) ∧
    ¬ HasSubdiffValueAnchor (fun _ => g) f ∧ ¬ EpiConverges (fun _ => g) f := by
  intro g
  have hg : IsProperFunction g := by
    obtain ⟨x, hx⟩ := hf.nonempty
    exact ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot y, EReal.coe_ne_bot 1⟩,
      x, EReal.add_ne_top hx (EReal.coe_ne_top 1)⟩
  have hgc : Convex ℝ (realEpigraph g) := convex_realEpigraph_add (g := fun _ => ↑(1 : ℝ))
    hf.ne_bot (fun _ => EReal.coe_ne_bot 1) hc
    (convex_realEpigraph_coe_iff.mpr (convexOn_const 1 convex_univ))
  have hgl : LowerSemicontinuous g := by
    have he : realEpigraph g = (fun p : H × ℝ => (p.1, p.2 - 1)) ⁻¹' realEpigraph f := by
      ext p
      rw [mem_preimage, mem_realEpigraph, mem_realEpigraph, EReal.coe_sub,
        EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl).preimage (by fun_prop)
  have hs : convexSubdiff g = convexSubdiff f := by
    ext x u
    simp only [mem_convexSubdiff, g, EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot 1)
      (EReal.coe_ne_top 1), EReal.add_ne_bot_iff, and_iff_left (EReal.coe_ne_bot 1),
      add_right_comm (f x) ((1 : ℝ) : EReal), (EReal.addLECancellable_coe 1).add_le_add_iff_right]
  have hp (t : ℝ) (ht : 0 < t) : prox g t = prox f t := by
    funext z
    rw [prox_eq_iff hg hgc hgl ht, hs]
    exact prox_mem_convexSubdiff hf hc hl ht z
  have hG := (graphConverges_convexSubdiff_iff_tendsto_prox (fun _ => hg) (fun _ => hgc)
    (fun _ => hgl) hf hc hl one_pos).mpr (fun z => by rw [hp _ one_pos]; exact tendsto_const_nhds)
  have ha : ¬ HasSubdiffValueAnchor (fun _ => g) f := by
    intro h
    have he := tendsto_nhds_unique (hG.tendsto_moreauEnvelope (fun _ => hg) (fun _ => hgc)
      (fun _ => hgl) hf hc hl h one_pos 0) tendsto_const_nhds
    rw [moreauEnvelope_eq hf hc hl one_pos, moreauEnvelope_eq hg hgc hgl one_pos,
      hp _ one_pos] at he
    unfold g at he
    rw [EReal.toReal_add (prox_mem_convexSubdiff hf hc hl one_pos 0).1 (hf.ne_bot _)
      (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1), EReal.toReal_coe] at he
    linarith
  exact ⟨hs, hp, hG, ha, fun he => ha ((epiConverges_iff_graphConverges_convexSubdiff
    (fun _ => hg) (fun _ => hgc) (fun _ => hgl) hf hc hl).mp he).2⟩

def escape (n : ℕ) (x : ℝ) : EReal := ↑((x / (n + 1 : ℝ) - 1) ^ 2 : ℝ)

theorem escape_data (n : ℕ) : IsProperFunction (escape n) ∧ Convex ℝ (realEpigraph (escape n)) ∧
    LowerSemicontinuous (escape n) := by
  have hl : Continuous (escape n) := by
    unfold escape
    apply EReal.continuous_coe_iff.mpr
    fun_prop
  refine ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr ⟨convex_univ, ?_⟩,
    hl.lowerSemicontinuous⟩
  intro x _ y _ a b ha hb hab
  dsimp only
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ (x / (n + 1 : ℝ) - 1))
    (mem_univ (y / (n + 1 : ℝ) - 1)) ha hb hab
  rw [show (a • x + b • y) / (n + 1 : ℝ) - 1 =
      a • (x / (n + 1 : ℝ) - 1) + b • (y / (n + 1 : ℝ) - 1) by
        simp only [smul_eq_mul]; linear_combination hab]
  exact h

theorem escape_epi : EpiConverges escape (fun _ => 1) := by
  have hv {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n => escape n (u n)) atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [escape, zero_sub, neg_sq, one_pow, EReal.coe_one] using
      EReal.tendsto_coe.mpr (((hu.div_atTop hn).sub_const 1).pow 2)
  exact epiConverges_iff.mpr ⟨fun _ _ hu => (hv hu).liminf_eq.ge,
    fun x => ⟨fun _ => x, tendsto_const_nhds, (hv tendsto_const_nhds).limsup_eq.le⟩⟩

theorem escape_minima : (∀ n, (⨅ x, escape n x) = 0) ∧
    (∀ n, argmin (escape n) = {(n : ℝ) + 1}) ∧
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop ∧ ¬ EventuallyLevelBounded escape ∧
    ¬ Tendsto (fun n => ⨅ x, escape n x) atTop (𝓝 (⨅ _ : ℝ, (1 : EReal))) := by
  have hv (n : ℕ) : (⨅ x, escape n x) = 0 := by
    refine le_antisymm ((iInf_le (escape n) (n + 1 : ℝ)).trans ?_)
      (le_iInf fun x => EReal.coe_nonneg.mpr (sq_nonneg _))
    simp [escape, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
  have hfail : ¬ Tendsto (fun n => ⨅ x, escape n x) atTop (𝓝 (⨅ _ : ℝ, (1 : EReal))) := by
    intro h
    have he := tendsto_nhds_unique_of_forall h tendsto_const_nhds hv
    simp at he
  refine ⟨hv, fun n => ?_, tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop, fun hb => hfail (escape_epi.tendsto_iInf hb), hfail⟩
  ext x
  rw [(escape_data n).1.mem_argmin_iff, hv, mem_singleton_iff, escape, EReal.coe_nonpos,
    sq_nonpos_iff, sub_eq_zero, div_eq_iff (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]

end

end Optimlib.Examples.Attouch

#print axioms Optimlib.EpiConverges.minimizer_stability
#print axioms Optimlib.EpiConverges.proxObjective
#print axioms Optimlib.EpiConverges.eventuallyLevelBounded_proxObjective
#print axioms Optimlib.lipschitzWith_prox
#print axioms Optimlib.prox_add_smul_eq_iff
#print axioms Optimlib.GraphConverges.tendsto_prox
#print axioms Optimlib.graphConverges_convexSubdiff_iff_tendsto_prox
#print axioms Optimlib.graphConverges_convexSubdiff_iff_exists_tendsto_prox
#print axioms Optimlib.tendsto_value_prox_of_tendsto_moreauEnvelope
#print axioms Optimlib.EpiConverges.tendsto_prox_moreauEnvelope
#print axioms Optimlib.HasSubdiffValueAnchor
#print axioms Optimlib.GraphConverges.tendstoUniformlyOn_prox
#print axioms Optimlib.GraphConverges.tendstoUniformlyOn_gradient_moreauEnvelope
#print axioms Optimlib.GraphConverges.tendstoUniformlyOn_moreauEnvelope
#print axioms Optimlib.GraphConverges.tendsto_moreauEnvelope
#print axioms Optimlib.GraphConverges.hasSubdiffValueAnchor_iff
#print axioms Optimlib.GraphConverges.hasSubdiffValueAnchor_iff_exists_tendsto_moreauEnvelope
#print axioms Optimlib.tendsto_prox_nhdsGT_zero
#print axioms Optimlib.GraphConverges.epiConverges
#print axioms Optimlib.epiConverges_iff_graphConverges_convexSubdiff
#print axioms Optimlib.epiConverges_iff_tendsto_prox
#print axioms Optimlib.Examples.Attouch.step
#print axioms Optimlib.Examples.Attouch.step_pos
#print axioms Optimlib.Examples.Attouch.step_tendsto
#print axioms Optimlib.Examples.Attouch.affine
#print axioms Optimlib.Examples.Attouch.affine_data
#print axioms Optimlib.Examples.Attouch.affine_epi
#print axioms Optimlib.Examples.Attouch.noncoercive_affine
#print axioms Optimlib.Examples.Attouch.pin
#print axioms Optimlib.Examples.Attouch.pin_proper
#print axioms Optimlib.Examples.Attouch.pin_convex
#print axioms Optimlib.Examples.Attouch.pin_lsc
#print axioms Optimlib.Examples.Attouch.prox_pin
#print axioms Optimlib.Examples.Attouch.pin_anchor
#print axioms Optimlib.Examples.Attouch.moving_closed_set
#print axioms Optimlib.Examples.Attouch.moving_pin_centers
#print axioms Optimlib.Examples.Attouch.moving_pin_limits
#print axioms Optimlib.Examples.Attouch.moving_pin_minimizers
#print axioms Optimlib.Examples.Attouch.boundary
#print axioms Optimlib.Examples.Attouch.movingBoundary
#print axioms Optimlib.Examples.Attouch.boundary_graph
#print axioms Optimlib.Examples.Attouch.boundary_recovery
#print axioms Optimlib.Examples.Attouch.constant_shift
#print axioms Optimlib.Examples.Attouch.escape
#print axioms Optimlib.Examples.Attouch.escape_data
#print axioms Optimlib.Examples.Attouch.escape_epi
#print axioms Optimlib.Examples.Attouch.escape_minima
