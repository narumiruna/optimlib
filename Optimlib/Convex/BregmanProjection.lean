module

public import Optimlib.Convex.Bregman
public import Optimlib.Convex.Legendre
import Optimlib.Convex.ConjugateCalculus
import Optimlib.Convex.RecessionFunction
import Optimlib.Convex.SubdiffAffine
import Optimlib.Convex.SupportFunction

@[expose] public section

set_option autoImplicit false

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {g : H → H} {x y p u : H} {C : Set H}

local notation "F" => (fun z => EReal.toReal (f z))

theorem bregman_nonneg_of_mem_convexSubdiff (hf : IsProperFunction f)
    (hx : g x ∈ convexSubdiff f x) (hy : y ∈ effectiveDomain f) :
    0 ≤ bregman F g y x := by
  rw [bregman, sub_nonneg, le_sub_iff_add_le']
  exact (mem_convexSubdiff_iff_on_domain hf hx.1).mp hx y hy

private noncomputable def tilt (f : H → EReal) (u y : H) : EReal :=
  f y + ↑(⟪-u, y⟫ + 0)

private theorem domain_tilt (f : H → EReal) (u : H) :
    effectiveDomain (tilt f u) = effectiveDomain f := by
  ext y
  by_cases hy : f y = ⊤
  · simp [mem_effectiveDomain, tilt, hy]
  exact iff_of_true (EReal.add_ne_top hy (EReal.coe_ne_top _)) hy

private theorem proper_tilt (hf : IsProperFunction f) (u : H) : IsProperFunction (tilt f u) := by
  refine ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot y, EReal.coe_ne_bot _⟩, ?_⟩
  rw [domain_tilt]
  exact hf.nonempty

private theorem convex_tilt (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (u : H) :
    Convex ℝ (realEpigraph (tilt f u)) := by
  refine convex_realEpigraph_add (g := fun y => ↑(⟪-u, y⟫ + 0)) hf.ne_bot
    (fun _ => EReal.coe_ne_bot _) hc (convex_realEpigraph_coe_iff.mpr ⟨convex_univ, ?_⟩)
  intro y _ z _ a b _ _ _
  simp only [add_zero, inner_add_right, real_inner_smul_right, smul_eq_mul, le_refl]

private theorem closed_tilt (hl : LowerSemicontinuous f) (u : H) :
    LowerSemicontinuous (tilt f u) := by
  let T := fun q : H × ℝ => (q.1, q.2 - (⟪-u, q.1⟫ + 0))
  have he : realEpigraph (tilt f u) = T ⁻¹' realEpigraph f := by
    ext ⟨y, r⟩
    simp only [mem_realEpigraph, mem_preimage, T, tilt, EReal.coe_sub,
      EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
  exact (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl).preimage (by unfold T; fun_prop)

private theorem bregman_le_iff_tilt_le (hf : IsProperFunction f) (hp : p ∈ effectiveDomain f)
    (hy : y ∈ effectiveDomain f) :
    bregman F g p x ≤ bregman F g y x ↔ tilt f (g x) p ≤ tilt f (g x) y := by
  unfold tilt
  conv_rhs => rw [← hf.coe_toReal hp, ← hf.coe_toReal hy, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  simp only [bregman, inner_sub_right, inner_neg_left, add_zero]
  constructor <;> intro h <;> linarith

variable [FiniteDimensional ℝ H]

private theorem exists_min_tilt (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (hu : u ∈ interior (effectiveDomain (fenchelConjugate f)))
    (hcl : IsClosed C) (hne : (C ∩ effectiveDomain f).Nonempty) :
    ∃ p ∈ C ∩ effectiveDomain f, IsMinOn (tilt f u) C p := by
  have ht := proper_tilt hf u
  have htc := convex_tilt hf hc u
  have htl := closed_tilt hl u
  have hpos : ∀ d ≠ 0, 0 < recessionFunction (tilt f u) d := by
    intro d hd
    have hlim : Tendsto (fun t : ℝ => t • d - -u) (𝓝[>] 0) (𝓝 u) := by
      have htend : Continuous (fun t : ℝ => t • d - -u) := by fun_prop
      simpa using (htend.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t, ht₀, htu⟩ := (eventually_mem_nhdsWithin.and
      (hlim.eventually (mem_interior_iff_mem_nhds.mp hu))).exists
    have hm : t • d ∈ effectiveDomain (fenchelConjugate (tilt f u)) := by
      unfold tilt
      rw [mem_effectiveDomain, fenchelConjugate_add_affine, EReal.coe_zero, sub_zero]
      exact htu
    rw [recessionFunction_eq_supportFunction ht htc htl]
    refine lt_of_lt_of_le (EReal.coe_pos.mpr ?_) (inner_le_supportFunction hm d)
    rw [real_inner_smul_right]
    exact mul_pos ht₀ (real_inner_self_pos.mpr hd)
  obtain ⟨a, haC, ha⟩ := hne
  have ha' : a ∈ effectiveDomain (tilt f u) := by rwa [domain_tilt]
  obtain ⟨r, hr⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp ha'
  have hb := (forall_isBounded_sublevel_iff_recessionFunction_pos ht htc htl).mpr hpos r
  have hs := (Metric.isCompact_of_isClosed_isBounded
    (lowerSemicontinuous_iff_isClosed_preimage.mp htl r) hb).inter_left hcl
  have hne' : (C ∩ {y | tilt f u y ≤ (r : EReal)}).Nonempty := ⟨a, haC, hr⟩
  obtain ⟨p, ⟨hpC, hpr⟩, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne' hs
    (htl.lowerSemicontinuousOn _)
  refine ⟨p, ⟨hpC, ?_⟩, isMinOn_iff.mpr fun y hy => ?_⟩
  · rw [← domain_tilt f u]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top r) hpr
  · rcases le_total (tilt f u y) (r : EReal) with h | h
    · exact hmin ⟨hy, h⟩
    · exact le_trans hpr h

private theorem ri_of_inter_interior (hC : Convex ℝ C)
    (hne : (C ∩ interior (effectiveDomain f)).Nonempty) :
    ∃ a ∈ intrinsicInterior ℝ C, a ∈ intrinsicInterior ℝ (effectiveDomain f) := by
  obtain ⟨x, hx, hx'⟩ := hne
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior hC ⟨x, hx⟩
  have h : x ∈ closure (intrinsicInterior ℝ C) :=
    closure_mono (hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
      (subset_intrinsicClosure hx)) (segment_subset_closure_openSegment (right_mem_segment ℝ y x))
  obtain ⟨a, ha, ha'⟩ := mem_closure_iff.mp h _ isOpen_interior hx'
  exact ⟨a, ha', interior_subset_intrinsicInterior ha⟩

namespace IsLegendre

local notation "G" => (gradient F)
local notation "D" => (bregman F G)

theorem bregman_eq_zero_iff (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f))
    (hy : y ∈ effectiveDomain f) : D y x = 0 ↔ y = x := by
  constructor
  · intro he
    have hg := h.gradient_mem_convexSubdiff hx
    apply h.eq_of_mem_convexSubdiff _ hg
    apply subgradient_of_support_on_domain h.proper hy
    intro z hz
    have hs := (mem_convexSubdiff_iff_on_domain h.proper hg.1).mp hg z hz
    simp only [bregman, inner_sub_right] at he hs ⊢
    linarith
  · rintro rfl
    simp [bregman]

private theorem gradient_pairing (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f)) :
    ⟪G x, x⟫ = F x + (Optimlib.fenchelConjugate f (G x)).toReal := by
  have he := (fenchelYoung_eq_iff h.proper _ _).mpr (h.gradient_mem_convexSubdiff hx)
  apply EReal.coe_injective
  rw [EReal.coe_add, h.proper.coe_toReal (interior_subset hx),
    h.fenchelConjugate.proper.coe_toReal (interior_subset (h.gradient_mem_interior hx)), he]

theorem bregman_eq_conjugate (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f))
    (hy : y ∈ interior (effectiveDomain f)) :
    D y x = bregman (fun u => (Optimlib.fenchelConjugate f u).toReal)
      (gradient (fun u => (Optimlib.fenchelConjugate f u).toReal)) (G x) (G y) := by
  rw [bregman, bregman, h.gradient_conjugate_gradient hy, inner_sub_right, inner_sub_right,
    real_inner_comm (G x) y, real_inner_comm (G y) y, h.gradient_pairing hx, h.gradient_pairing hy]
  ring

theorem mem_bregmanMinimizers_iff (h : IsLegendre f) (_ : x ∈ interior (effectiveDomain f))
    (hC : Convex ℝ C) (hne : (C ∩ interior (effectiveDomain f)).Nonempty) :
    p ∈ minimizers (fun y => D y x) (C ∩ effectiveDomain f) ↔
      p ∈ C ∩ interior (effectiveDomain f) ∧ ∀ z ∈ C, 0 ≤ ⟪G p - G x, z - p⟫ := by
  constructor
  · rintro ⟨⟨hpC, hp⟩, hmin⟩
    have hm : IsMinOn (tilt f (G x)) C p := by
      refine isMinOn_iff.mpr fun y hy => ?_
      by_cases hy' : y ∈ effectiveDomain f
      · exact (bregman_le_iff_tilt_le h.proper hp hy').mp (hmin ⟨hy, hy'⟩)
      · rw [mem_effectiveDomain, not_ne_iff] at hy'
        simp [tilt, hy']
    have hq := (isMinOn_iff_zero_mem_convexSubdiff_add_regularNormalConeAt_of_ri
      (proper_tilt h.proper (G x)) (convex_tilt h.proper h.convex _) hC hpC
      (by rwa [domain_tilt]) (by rw [domain_tilt]; exact ri_of_inter_interior hC hne)).mp hm
    unfold tilt at hq
    rw [convexSubdiff_add_affine] at hq
    obtain ⟨w, hw, v, hv, hwv⟩ := mem_add.mp hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hw
    have hi := h.mem_interior_of_mem_convexSubdiff ha
    have hga : a = G p := (isEssentiallySmooth_iff_subsingleton h.proper h.convex h.closed).mp
      h.smooth p ha (h.gradient_mem_convexSubdiff hi)
    rw [hga, mem_singleton_iff.mp hb, ← sub_eq_add_neg] at hwv
    rw [eq_neg_of_add_eq_zero_right hwv, mem_regularNormalConeAt_iff_of_convex hC] at hv
    exact ⟨⟨hpC, hi⟩, fun z hz => by simpa only [inner_neg_left, neg_nonpos] using hv.2 z hz⟩
  · rintro ⟨⟨hpC, hp⟩, hvi⟩
    refine ⟨⟨hpC, interior_subset hp⟩, isMinOn_iff.mpr fun y hy => ?_⟩
    have hn : 0 ≤ D y p := bregman_nonneg_of_mem_convexSubdiff h.proper
      (h.gradient_mem_convexSubdiff hp) hy.2
    linarith only [hn, hvi y hy.1, bregman_three_point F G y p x]

theorem bregman_pythagorean (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f))
    (hC : Convex ℝ C) (hne : (C ∩ interior (effectiveDomain f)).Nonempty)
    (hp : p ∈ minimizers (fun y => D y x) (C ∩ effectiveDomain f))
    (hy : y ∈ C ∩ effectiveDomain f) : D y p + D p x ≤ D y x := by
  have hvi := ((h.mem_bregmanMinimizers_iff hx hC hne).mp hp).2 y hy.1
  linarith only [hvi, bregman_three_point F G y p x]

theorem exists_bregmanProjection (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f))
    (hcl : IsClosed C) (hC : Convex ℝ C) (hne : (C ∩ interior (effectiveDomain f)).Nonempty) :
    ∃ p ∈ C ∩ interior (effectiveDomain f),
      minimizers (fun y => D y x) (C ∩ effectiveDomain f) = {p} := by
  obtain ⟨p, hp, hmin⟩ := exists_min_tilt h.proper h.convex h.closed
    (h.gradient_mem_interior hx) hcl (hne.mono (inter_subset_inter_right _ interior_subset))
  have hm : p ∈ minimizers (fun y => D y x) (C ∩ effectiveDomain f) :=
    ⟨hp, isMinOn_iff.mpr fun y hy =>
      (bregman_le_iff_tilt_le h.proper hp.2 hy.2).mpr (hmin hy.1)⟩
  have hi := ((h.mem_bregmanMinimizers_iff hx hC hne).mp hm).1
  refine ⟨p, hi, eq_singleton_iff_unique_mem.mpr ⟨hm, fun y hy => ?_⟩⟩
  apply (h.bregman_eq_zero_iff hi.2 hy.1.2).mp
  have hn : 0 ≤ D y p := bregman_nonneg_of_mem_convexSubdiff h.proper
    (h.gradient_mem_convexSubdiff hi.2) hy.1.2
  linarith only [hn, h.bregman_pythagorean hx hC hne hm hy.1, isMinOn_iff.mp hy.2 p hp]

end IsLegendre

end Optimlib
