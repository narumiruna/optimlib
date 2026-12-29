/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.ClosedLinearImage
public import Optimlib.Convex.RecessionFunction

/-!
# Infimal convolution

Strict upper bounds give decompositions even when the infimum is not attained.
A recession condition on two closed convex inputs makes the epigraph sum closed
and gives an exact decomposition at every finite value.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace Topology

namespace Optimlib

section Values

variable {E : Type*} [AddCommGroup E] {f g : E → EReal} {x : E}

/-- Infimum of the combined cost over all decompositions of `x`. -/
noncomputable def infimalConvolution (f g : E → EReal) (x : E) : EReal :=
  ⨅ y, f y + g (x - y)

/-- Any particular split gives an upper bound. -/
theorem infimalConvolution_le_add (f g : E → EReal) (y z : E) :
    infimalConvolution f g (y + z) ≤ f y + g z := by
  simpa only [infimalConvolution, add_sub_cancel_left] using iInf_le (fun w => f w + g (y + z - w)) y

/-- A strict upper bound has a witness, including when the value is `⊥`. -/
theorem infimalConvolution_lt_iff {r : EReal} :
    infimalConvolution f g x < r ↔ ∃ y, f y + g (x - y) < r :=
  iInf_lt_iff

/-- The effective domain is the Minkowski sum, including points with value `⊥`. -/
theorem effectiveDomain_infimalConvolution (hf : IsProperFunction f) (hg : IsProperFunction g) :
    effectiveDomain (infimalConvolution f g) = effectiveDomain f + effectiveDomain g := by
  ext x
  rw [mem_effectiveDomain, ← lt_top_iff_ne_top, infimalConvolution_lt_iff, Set.mem_add]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hyf, hyg⟩ := (EReal.add_ne_top_iff_ne_top₂ (hf.ne_bot y) (hg.ne_bot _)).mp hy.ne
    exact ⟨y, hyf, x - y, hyg, add_sub_cancel _ _⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, by rw [add_sub_cancel_left]; exact (EReal.add_ne_top hy hz).lt_top⟩

/-- Adding epigraph points gives an epigraph point without any attainment assumption. -/
theorem realEpigraph_add_subset_infimalConvolution (f g : E → EReal) :
    realEpigraph f + realEpigraph g ⊆ realEpigraph (infimalConvolution f g) := by
  rintro _ ⟨⟨y, s⟩, hy, ⟨z, t⟩, hz, rfl⟩
  change infimalConvolution f g (y + z) ≤ (↑(s + t) : EReal)
  rw [EReal.coe_add]
  exact (infimalConvolution_le_add f g y z).trans (add_le_add hy hz)

/-- The epigraph consists of the points whose every positive vertical translate
belongs to the sum of the two epigraphs. -/
theorem mem_realEpigraph_infimalConvolution_iff (hf : IsProperFunction f)
    (hg : IsProperFunction g) {p : E × ℝ} :
    p ∈ realEpigraph (infimalConvolution f g) ↔
      ∀ ε : ℝ, 0 < ε → p + (0, ε) ∈ realEpigraph f + realEpigraph g := by
  obtain ⟨x, t⟩ := p
  simp only [Prod.mk_add_mk, add_zero]
  constructor
  · intro h ε hε
    obtain ⟨y, hy⟩ := infimalConvolution_lt_iff.mp
      ((mem_realEpigraph.mp h).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t hε)))
    have hyf := ((EReal.add_ne_top_iff_ne_top₂ (hf.ne_bot y) (hg.ne_bot _)).mp hy.ne_top).1
    refine Set.mem_add.mpr ⟨(y, (f y).toReal), EReal.le_coe_toReal hyf,
      (x - y, t + ε - (f y).toReal), ?_, by rw [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel]⟩
    change g (x - y) ≤ (↑(t + ε - (f y).toReal) : EReal)
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), hf.coe_toReal hyf, add_comm]
    exact hy.le
  · intro h
    apply EReal.le_of_forall_lt_iff_le.mp
    intro r hr
    have hp := realEpigraph_add_subset_infimalConvolution f g
      (h (r - t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)))
    rwa [add_sub_cancel] at hp

/-- Mixing approximate splits proves convexity without a minimizer. -/
theorem convex_realEpigraph_infimalConvolution [Module ℝ E] (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hfc : Convex ℝ (realEpigraph f)) (hgc : Convex ℝ (realEpigraph g)) :
    Convex ℝ (realEpigraph (infimalConvolution f g)) := by
  intro p hp q hq a b ha hb hab
  rw [mem_realEpigraph_infimalConvolution_iff hf hg] at hp hq ⊢
  intro ε hε
  have h := hfc.add hgc (hp ε hε) (hq ε hε) ha hb hab
  rwa [smul_add, smul_add, add_add_add_comm, Convex.combo_self hab] at h

/-- Equality of epigraphs gives a minimizing split at every finite value. -/
theorem exists_infimalConvolution_eq_of_realEpigraph
    (he : realEpigraph (infimalConvolution f g) = realEpigraph f + realEpigraph g)
    (hx : x ∈ effectiveDomain (infimalConvolution f g)) (hb : infimalConvolution f g x ≠ ⊥) :
    ∃ y, infimalConvolution f g x = f y + g (x - y) := by
  have hp : (x, (infimalConvolution f g x).toReal) ∈ realEpigraph (infimalConvolution f g) :=
    EReal.le_coe_toReal hx
  rw [he, Set.mem_add] at hp
  obtain ⟨⟨y, s⟩, hy, ⟨z, t⟩, hz, h⟩ := hp
  rw [Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, ht⟩ := h
  refine ⟨y, ?_⟩
  rw [add_sub_cancel_left]
  refine le_antisymm (infimalConvolution_le_add f g y z) ?_
  exact (add_le_add (mem_realEpigraph.mp hy) (mem_realEpigraph.mp hz)).trans
    (by rw [← EReal.coe_add, ht, EReal.coe_toReal hx hb])

end Values

variable {H : Type*} [NormedAddCommGroup H] {f g : H → EReal}

/-- Closedness of the sum turns positive-tolerance splits into exact epigraph membership. -/
theorem realEpigraph_infimalConvolution_of_isClosed (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hs : IsClosed (realEpigraph f + realEpigraph g)) :
    realEpigraph (infimalConvolution f g) = realEpigraph f + realEpigraph g := by
  refine Set.Subset.antisymm ?_ (realEpigraph_add_subset_infimalConvolution f g)
  intro p hp
  have ht : Filter.Tendsto (fun ε : ℝ => p + (0, ε)) (𝓝[>] 0) (𝓝 p) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (continuous_const.add (continuous_const.prodMk continuous_id)).tendsto' _ _ (add_zero p)
  exact hs.mem_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε =>
    (mem_realEpigraph_infimalConvolution_iff hf hg).mp hp ε hε)

variable [InnerProductSpace ℝ H]

/-- The conjugate of the infimum is the sum of the conjugates. Neither convexity
nor attainment of the infimum is necessary. -/
theorem fenchelConjugate_infimalConvolution (hf : IsProperFunction f) (hg : IsProperFunction g) :
    fenchelConjugate (infimalConvolution f g) = fenchelConjugate f + fenchelConjugate g := by
  funext u
  rw [Pi.add_apply]
  apply le_antisymm
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro r hr
    refine fenchelConjugate_le_coe_iff.mpr fun x => le_iInf fun y => ?_
    have h := add_le_add (fenchelYoung hf y u) (fenchelYoung hg (x - y) u)
    rw [← EReal.coe_add, ← inner_add_right, add_sub_cancel, add_add_add_comm] at h
    rw [EReal.coe_sub]
    exact EReal.sub_le_of_le_add (h.trans (add_le_add le_rfl hr.le))
  · apply EReal.add_le_of_forall_lt
    intro a ha b hb
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp ha
    obtain ⟨z, hz⟩ := lt_iSup_iff.mp hb
    refine (add_le_add hy.le hz.le).trans ?_
    rw [← EReal.add_sub_add_comm (.inl (hf.ne_bot y)) (.inr (hg.ne_bot z)),
      ← EReal.coe_add, ← inner_add_right]
    exact (EReal.sub_le_sub le_rfl (infimalConvolution_le_add f g y z)).trans
      (inner_sub_le_fenchelConjugate _ _ _)

variable [FiniteDimensional ℝ H]

/-- Strict growth for opposite directions closes the epigraph sum and rules out
any ray of decreasing heights at a fixed point. -/
theorem isClosed_add_realEpigraph_of_recessionFunction (hf : IsProperFunction f)
    (hg : IsProperFunction g) (hfc : Convex ℝ (realEpigraph f)) (hgc : Convex ℝ (realEpigraph g))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hpos : ∀ d : H, d ≠ 0 → 0 < recessionFunction f d + recessionFunction g (-d)) :
    IsClosed (realEpigraph f + realEpigraph g) ∧
      (0, -1) ∉ recessionCone (realEpigraph f + realEpigraph g) := by
  let C := realEpigraph f ×ˢ realEpigraph g
  let L : (H × ℝ) × (H × ℝ) →L[ℝ] H × ℝ :=
    ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
  have himage : L '' C = realEpigraph f + realEpigraph g := Set.add_image_prod
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨y, hy⟩ := hg.nonempty
  obtain ⟨a, ha⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hx
  obtain ⟨b, hb⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hy
  have hne : C.Nonempty := ⟨((x, a), (y, b)), ha, hb⟩
  have hc : IsClosed C := (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hfl).prod
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hgl)
  have hv : Convex ℝ C := hfc.prod hgc
  -- A lift of a nonpositive vertical direction must vanish in both factors.
  have hzero : ∀ w ∈ recessionCone C, (L w).1 = 0 → (L w).2 ≤ 0 → w = 0 := by
    rintro ⟨⟨d, s⟩, ⟨e, t⟩⟩ hw hde hst
    change d + e = 0 at hde
    change s + t ≤ 0 at hst
    obtain rfl := neg_eq_of_add_eq_zero_right hde
    have hs : recessionFunction f d ≤ (s : EReal) :=
      (mem_recessionCone_realEpigraph_iff hf hfc hfl (p := (d, s))).mp fun p hp r hr =>
        (hw (p, (y, b)) ⟨hp, hb⟩ r hr).1
    have ht : recessionFunction g (-d) ≤ (t : EReal) :=
      (mem_recessionCone_realEpigraph_iff hg hgc hgl (p := (-d, t))).mp fun p hp r hr =>
        (hw ((x, a), p) ⟨ha, hp⟩ r hr).2
    have hd : d = 0 := by
      by_contra hd
      have h := (hpos d hd).trans_le (add_le_add hs ht)
      rw [← EReal.coe_add, EReal.coe_pos] at h
      exact h.not_ge hst
    subst d
    rw [recessionFunction_zero hf hfc hfl, EReal.coe_nonneg] at hs
    rw [neg_zero, recessionFunction_zero hg hgc hgl, EReal.coe_nonneg] at ht
    rw [neg_zero, show s = 0 by linarith, show t = 0 by linarith]
    rfl
  have hker : ∀ w ∈ recessionCone C, L w = 0 → -w ∈ recessionCone C := by
    intro w hw he
    rw [hzero w hw (by rw [he]; rfl) (by rw [he]; exact le_rfl), neg_zero]
    exact zero_mem_recessionCone _
  rw [← himage]
  refine ⟨isClosed_linear_image_of_recessionCone L hne hc hv hker, ?_⟩
  rw [recessionCone_linear_image L hne hc hv hker]
  rintro ⟨w, hw, he⟩
  have h := hzero w hw (by rw [he]) (by rw [he]; exact neg_nonpos.mpr zero_le_one)
  rw [h, map_zero] at he
  exact neg_ne_zero.mpr one_ne_zero (congrArg Prod.snd he).symm

/-- Under strict growth for opposite directions, the convolution is proper, closed and
convex, its epigraph is the epigraph sum, and all finite infima are attained. -/
theorem infimalConvolution_of_recessionFunction (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hfc : Convex ℝ (realEpigraph f)) (hgc : Convex ℝ (realEpigraph g))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hpos : ∀ d : H, d ≠ 0 → 0 < recessionFunction f d + recessionFunction g (-d)) :
    IsProperFunction (infimalConvolution f g) ∧ LowerSemicontinuous (infimalConvolution f g) ∧
    Convex ℝ (realEpigraph (infimalConvolution f g)) ∧
    realEpigraph (infimalConvolution f g) = realEpigraph f + realEpigraph g ∧
    ∀ x ∈ effectiveDomain (infimalConvolution f g),
      ∃ y, infimalConvolution f g x = f y + g (x - y) := by
  obtain ⟨hs, hdown⟩ := isClosed_add_realEpigraph_of_recessionFunction hf hg hfc hgc hfl hgl hpos
  have he := realEpigraph_infimalConvolution_of_isClosed hf hg hs
  rw [← he] at hs hdown
  have hc := convex_realEpigraph_infimalConvolution hf hg hfc hgc
  have hbot (x : H) : infimalConvolution f g x ≠ ⊥ := by
    intro hb
    have hx : (x, 0) ∈ realEpigraph (infimalConvolution f g) := by simp [mem_realEpigraph, hb]
    apply hdown
    apply (mem_recessionCone_iff_of_mem hs hc hx).mpr
    intro t _
    simp [mem_realEpigraph, hb]
  refine ⟨⟨hbot, ?_⟩, lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hs, hc, he,
    fun x hx => exists_infimalConvolution_eq_of_realEpigraph he hx (hbot x)⟩
  rw [effectiveDomain_infimalConvolution hf hg]
  exact hf.nonempty.add hg.nonempty

end Optimlib
