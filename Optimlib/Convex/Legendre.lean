module

public import Optimlib.Convex.ConjugateClosed
public import Optimlib.Convex.Differentiability
import Optimlib.Convex.SupportingHyperplane
import Optimlib.Convex.ConjugatePower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {x y u : H}

def IsEssentiallyStrictlyConvex (f : H → EReal) : Prop :=
  ∀ s ⊆ {x | (convexSubdiff f x).Nonempty}, Convex ℝ s →
    StrictConvexOn ℝ s (fun x => (f x).toReal)

private theorem mem_convexSubdiff_iff_tight (hf : IsProperFunction f)
    (hu : u ∈ convexSubdiff f x) (hy : y ∈ effectiveDomain f) :
    u ∈ convexSubdiff f y ↔ (f y).toReal = (f x).toReal + ⟪u, y - x⟫ := by
  have hs := (mem_convexSubdiff_iff_on_domain hf hu.1).mp hu
  constructor
  · intro hv
    have h := (mem_convexSubdiff_iff_on_domain hf hy).mp hv x hu.1
    rw [← neg_sub y x, inner_neg_right] at h
    exact le_antisymm (by linarith) (hs y hy)
  · intro h
    apply subgradient_of_support_on_domain hf hy
    intro z hz
    rw [h, add_assoc, ← inner_add_right, add_comm (y - x), sub_add_sub_cancel]
    exact hs z hz

private theorem support_combo (u x y z : H) (c : ℝ) {a b : ℝ} (hab : a + b = 1) :
    c + ⟪u, a • x + b • y - z⟫ =
      a * (c + ⟪u, x - z⟫) + b * (c + ⟪u, y - z⟫) := by
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  linear_combination (⟪u, z⟫ - c) * hab

theorem isEssentiallyStrictlyConvex_iff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) : IsEssentiallyStrictlyConvex f ↔
      ∀ ⦃x y u⦄, u ∈ convexSubdiff f x → u ∈ convexSubdiff f y → x = y := by
  have hconv := (convex_realEpigraph_iff_on_domain hf).mp hc
  constructor
  · intro hs x y u hx hy
    let s := {z | u ∈ convexSubdiff f z}
    have hseg : Convex ℝ s := by
      intro p hp q hq a b ha hb hab
      change u ∈ convexSubdiff f p at hp
      change u ∈ convexSubdiff f q at hq
      have hz := hconv.1 hp.1 hq.1 ha hb hab
      rw [mem_ofPred, mem_convexSubdiff_iff_tight hf hx hz]
      apply le_antisymm _ ((mem_convexSubdiff_iff_on_domain hf hx.1).mp hx _ hz)
      rw [support_combo _ _ _ _ _ hab, ← (mem_convexSubdiff_iff_tight hf hx hp.1).mp hp,
        ← (mem_convexSubdiff_iff_tight hf hx hq.1).mp hq]
      exact hconv.2 hp.1 hq.1 ha hb hab
    by_contra hne
    have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hlt := (hs s (fun _ h => ⟨u, h⟩) hseg).2 hx hy hne (by norm_num) (by norm_num) hhalf
    have hle := (mem_convexSubdiff_iff_on_domain hf hx.1).mp hx _
      (hconv.1 hx.1 hy.1 (by norm_num) (by norm_num) hhalf)
    rw [support_combo _ _ _ _ _ hhalf, ← (mem_convexSubdiff_iff_tight hf hx hy.1).mp hy,
      sub_self, inner_zero_right, add_zero] at hle
    exact hlt.not_ge hle
  · intro h s hsub hs
    refine ⟨hs, ?_⟩
    intro x hx y hy hne a b ha hb hab
    obtain ⟨u, hu⟩ := hsub (hs hx hy ha.le hb.le hab)
    have hx' := (hsub hx).choose_spec.1
    have hy' := (hsub hy).choose_spec.1
    have hsup := (mem_convexSubdiff_iff_on_domain hf hu.1).mp hu
    have he := support_combo u x y (a • x + b • y) (f (a • x + b • y)).toReal hab
    rw [sub_self, inner_zero_right, add_zero] at he
    change (f _).toReal < a * (f x).toReal + b * (f y).toReal
    by_contra! hle
    apply hne
    apply h (u := u)
    · apply (mem_convexSubdiff_iff_tight hf hu hx').mpr
      apply le_antisymm _ (hsup x hx')
      apply le_of_mul_le_mul_left _ ha
      linarith only [hle, he, mul_le_mul_of_nonneg_left (hsup y hy') hb.le]
    · apply (mem_convexSubdiff_iff_tight hf hu hy').mpr
      apply le_antisymm _ (hsup y hy')
      apply le_of_mul_le_mul_left _ hb
      linarith only [hle, he, mul_le_mul_of_nonneg_left (hsup x hx') ha.le]

variable [FiniteDimensional ℝ H]

structure IsEssentiallySmooth (f : H → EReal) : Prop where
  interior_nonempty : (interior (effectiveDomain f)).Nonempty
  differentiableOn : DifferentiableOn ℝ (fun y => (f y).toReal) (interior (effectiveDomain f))
  tendsto_norm_gradient : ∀ ⦃x⦄, x ∈ frontier (effectiveDomain f) → ∀ z : ℕ → H,
    (∀ n, z n ∈ interior (effectiveDomain f)) → Tendsto z atTop (𝓝 x) →
    Tendsto (fun n => ‖gradient (fun y => (f y).toReal) (z n)‖) atTop atTop

structure IsLegendre (f : H → EReal) : Prop where
  proper : IsProperFunction f
  convex : Convex ℝ (realEpigraph f)
  closed : LowerSemicontinuous f
  smooth : IsEssentiallySmooth f
  strict : IsEssentiallyStrictlyConvex f

omit [FiniteDimensional ℝ H] in
private theorem mem_convexSubdiff_of_tendsto_closed (hf : IsProperFunction f)
    (hl : LowerSemicontinuous f) {z v : ℕ → H} (hz : Tendsto z atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 u)) (hm : ∀ n, v n ∈ convexSubdiff f (z n)) :
    u ∈ convexSubdiff f x := by
  have h (y : H) (hy : y ∈ effectiveDomain f) : f x ≤ ↑((f y).toReal - ⟪u, y - x⟫) := by
    apply (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl).mem_of_tendsto
      (hz.prodMk_nhds (tendsto_const_nhds.sub (hv.inner (tendsto_const_nhds.sub hz))))
    refine Eventually.of_forall fun n => ?_
    have hle := (mem_convexSubdiff_iff_on_domain hf (hm n).1).mp (hm n) y hy
    exact (EReal.le_coe_toReal (hm n).1).trans (EReal.coe_le_coe (le_sub_iff_add_le.mpr hle))
  obtain ⟨a, ha⟩ := hf.nonempty
  have hx : x ∈ effectiveDomain f := ne_top_of_le_ne_top (EReal.coe_ne_top _) (h a ha)
  apply subgradient_of_support_on_domain hf hx
  intro y hy
  exact le_sub_iff_add_le.mp (EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal_le (hf.ne_bot x)).trans (h y hy)))

private theorem mem_interior_of_subsingleton (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hs : (convexSubdiff f x).Subsingleton)
    (hu : u ∈ convexSubdiff f x) : x ∈ interior (effectiveDomain f) := by
  have hd := convex_effectiveDomain hf hc
  have hi : x ∈ interior (closure (effectiveDomain f)) := by
    by_contra hn
    obtain ⟨v, hv, hvnorm⟩ := exists_unit_regularNormalConeAt_of_mem_frontier isClosed_closure
      hd.closure (x := x) ⟨subset_closure (subset_closure hu.1), hn⟩
    have hn' := ((mem_regularNormalConeAt_iff_of_convex hd.closure).mp hv).2
    have hv' : u + v ∈ convexSubdiff f x := by
      apply subgradient_of_support_on_domain hf hu.1
      intro y hy
      rw [inner_add_left, ← add_assoc]
      exact (add_le_of_nonpos_right (hn' y (subset_closure hy))).trans
        ((mem_convexSubdiff_iff_on_domain hf hu.1).mp hu y hy)
    have he : v = 0 := add_left_cancel ((hs hv' hu).trans (add_zero u).symm)
    simp [he] at hvnorm
  have htop := hd.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x, hi⟩
  have hspan : affineSpan ℝ (effectiveDomain f) = ⊤ := by
    apply top_unique
    rw [← htop, affineSpan_le]
    exact closure_minimal (subset_affineSpan _ _) (affineSpan ℝ _).isClosed_of_finiteDimensional
  rwa [hd.interior_closure_eq_interior_of_nonempty_interior
    (hd.interior_nonempty_iff_affineSpan_eq_top.mpr hspan)] at hi

omit [FiniteDimensional ℝ H] in
private theorem radial_bound (hf : IsProperFunction f) (hu : u ∈ convexSubdiff f x)
    {z v : H} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hv : v ∈ convexSubdiff f (x + t • (z - x))) (hy : y ∈ effectiveDomain f) :
    (f x).toReal + ⟪u, z - x⟫ + ⟪v, y - z⟫ ≤ (f y).toReal := by
  have h₁ := (mem_convexSubdiff_iff_on_domain hf hu.1).mp hu _ hv.1
  have h₂ := (mem_convexSubdiff_iff_on_domain hf hv.1).mp hv x hu.1
  have h₃ := (mem_convexSubdiff_iff_on_domain hf hv.1).mp hv y hy
  rw [add_sub_cancel_left, real_inner_smul_right] at h₁
  rw [← neg_sub (x + _) x, add_sub_cancel_left, inner_neg_right, real_inner_smul_right] at h₂
  have h₄ : ⟪u, z - x⟫ ≤ ⟪v, z - x⟫ := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [h₁, h₂]
  rw [show y - (x + t • (z - x)) = y - z + (1 - t) • (z - x) by module,
    inner_add_right, real_inner_smul_right] at h₃
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr ht')]

private theorem IsEssentiallySmooth.convexSubdiff_eq_singleton (hs : IsEssentiallySmooth f)
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hx : x ∈ interior (effectiveDomain f)) :
    convexSubdiff f x = {gradient (fun y => (f y).toReal) x} :=
  (hasGradientAt_iff_convexSubdiff_eq_singleton hf hc hx).mp
    (hs.differentiableOn.hasGradientAt (isOpen_interior.mem_nhds hx))

theorem IsEssentiallySmooth.convexSubdiff_domain (hs : IsEssentiallySmooth f)
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) :
    {x | (convexSubdiff f x).Nonempty} = interior (effectiveDomain f) := by
  ext x
  refine ⟨?_, fun hx => convexSubdiff_nonempty_of_mem_intrinsicInterior hf hc
    (interior_subset_intrinsicInterior hx)⟩
  rintro ⟨u, hu⟩
  by_contra hn
  obtain ⟨z, hz⟩ := hs.interior_nonempty
  have hcont := ((convex_realEpigraph_iff_on_domain hf).mp hc).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
    (mem_interior_iff_mem_nhds.mp hz) (hcont.preimage_mem_nhds (Iio_mem_nhds
      (lt_add_one (f z).toReal))))
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' (n : ℕ) : t n ≤ 1 := by
    exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  let p (n : ℕ) := x + t n • (z - x)
  have hp (n : ℕ) : p n ∈ interior (effectiveDomain f) := by
    rw [show p n = (1 - t n) • x + t n • z by unfold p; module]
    exact (convex_effectiveDomain hf hc).combo_self_interior_mem_interior hu.1 hz
      (sub_nonneg.mpr (ht' n)) (ht n) (sub_add_cancel _ _)
  have hp' : Tendsto p atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x) (f := atTop)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := z - x)))
  have hlim := hs.tendsto_norm_gradient ⟨subset_closure hu.1, hn⟩ p hp hp'
  obtain ⟨n, hpos, hlarge⟩ := ((hlim.eventually (eventually_gt_atTop 0)).and
    (hlim.eventually (eventually_gt_atTop
      (((f z).toReal + 1 - ((f x).toReal + ⟪u, z - x⟫)) / r)))).exists
  let v := gradient (fun y => (f y).toReal) (p n)
  change 0 < ‖v‖ at hpos
  have hv : v ∈ convexSubdiff f (p n) := by
    rw [hs.convexSubdiff_eq_singleton hf hc (hp n)]
    exact mem_singleton_self _
  have hy : z + (r / ‖v‖) • v ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul_of_nonneg (div_pos hr hpos).le, div_mul_cancel₀ _ hpos.ne']
  have hbound := radial_bound hf hu (ht n) (ht' n) hv (hball hy).1
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hbound
  have hupper : (f (z + (r / ‖v‖) • v)).toReal < (f z).toReal + 1 := (hball hy).2
  linarith only [hbound, hupper, (div_lt_iff₀ hr).mp hlarge]

theorem isEssentiallySmooth_iff_subsingleton (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    IsEssentiallySmooth f ↔ ∀ x, (convexSubdiff f x).Subsingleton := by
  constructor
  · intro hs x u hu v hv
    have hx : x ∈ interior (effectiveDomain f) := by
      rw [← hs.convexSubdiff_domain hf hc]
      exact ⟨u, hu⟩
    rw [hs.convexSubdiff_eq_singleton hf hc hx] at hu hv
    exact subsingleton_singleton hu hv
  · intro hs
    have hd (x : H) (hx : x ∈ interior (effectiveDomain f)) :
        DifferentiableAt ℝ (fun y => (f y).toReal) x := by
      obtain ⟨u, hu⟩ := convexSubdiff_nonempty_of_mem_intrinsicInterior hf hc
        (interior_subset_intrinsicInterior hx)
      exact (differentiableAt_iff_convexSubdiff_eq_singleton hf hc hx).mpr
        ⟨u, (hs x).eq_singleton_of_mem hu⟩
    refine ⟨?_, fun x hx => (hd x hx).differentiableWithinAt, ?_⟩
    · obtain ⟨x, hx⟩ := hf.nonempty.intrinsicInterior (convex_effectiveDomain hf hc)
      obtain ⟨u, hu⟩ := convexSubdiff_nonempty_of_mem_intrinsicInterior hf hc hx
      exact ⟨x, mem_interior_of_subsingleton hf hc (hs x) hu⟩
    · intro x hx z hz hlim
      apply tendsto_atTop.mpr
      intro C
      by_contra h
      let v (n : ℕ) := gradient (fun y => (f y).toReal) (z n)
      have hfreq : ∃ᶠ n in atTop, v n ∈ Metric.closedBall (0 : H) C := by
        apply (not_eventually.mp h).mono
        intro n hn
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (not_le.mp hn).le
      obtain ⟨u, -, φ, hφ, hv⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq' hfreq
      apply hx.2 (mem_interior_of_subsingleton hf hc (hs x)
        (mem_convexSubdiff_of_tendsto_closed hf hl (hlim.comp hφ.tendsto_atTop) hv ?_))
      intro n
      rw [Function.comp_apply, (hasGradientAt_iff_convexSubdiff_eq_singleton hf hc (hz _)).mp
        (hd _ (hz _)).hasGradientAt]
      exact mem_singleton_self _

theorem isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_conjugate (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    IsEssentiallyStrictlyConvex f ↔ IsEssentiallySmooth (fenchelConjugate f) := by
  rw [isEssentiallyStrictlyConvex_iff hf hc,
    isEssentiallySmooth_iff_subsingleton (hf.fenchelConjugate hc hl)
      (convex_realEpigraph_fenchelConjugate f) (lowerSemicontinuous_fenchelConjugate f)]
  simp_rw [mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl]
  exact ⟨fun h u _ hx _ hy => h hx hy, fun h _ _ u hx hy => h u hx hy⟩

theorem isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_conjugate (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    IsEssentiallySmooth f ↔ IsEssentiallyStrictlyConvex (fenchelConjugate f) := by
  rw [isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_conjugate (hf.fenchelConjugate hc hl)
    (convex_realEpigraph_fenchelConjugate f) (lowerSemicontinuous_fenchelConjugate f),
    fenchelMoreau hf hc hl]

namespace IsLegendre

theorem fenchelConjugate (h : IsLegendre f) : IsLegendre (Optimlib.fenchelConjugate f) :=
  ⟨h.proper.fenchelConjugate h.convex h.closed, convex_realEpigraph_fenchelConjugate f,
    lowerSemicontinuous_fenchelConjugate f,
    (isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_conjugate h.proper h.convex h.closed).mp
      h.strict,
    (isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_conjugate h.proper h.convex h.closed).mp
      h.smooth⟩

theorem gradient_mem_convexSubdiff (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f)) :
    gradient (fun y => (f y).toReal) x ∈ convexSubdiff f x := by
  rw [h.smooth.convexSubdiff_eq_singleton h.proper h.convex hx]
  exact mem_singleton_self _

theorem mem_interior_of_mem_convexSubdiff (h : IsLegendre f) (hu : u ∈ convexSubdiff f x) :
    x ∈ interior (effectiveDomain f) := by
  rw [← h.smooth.convexSubdiff_domain h.proper h.convex]
  exact ⟨u, hu⟩

theorem eq_of_mem_convexSubdiff (h : IsLegendre f) (hu : u ∈ convexSubdiff f x)
    (hv : u ∈ convexSubdiff f y) : x = y :=
  (isEssentiallyStrictlyConvex_iff h.proper h.convex).mp h.strict hu hv

theorem gradient_mem_interior (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f)) :
    gradient (fun y => (f y).toReal) x ∈ interior (effectiveDomain (Optimlib.fenchelConjugate f)) :=
  h.fenchelConjugate.mem_interior_of_mem_convexSubdiff
    ((mem_convexSubdiff_iff_mem_convexSubdiff_conjugate h.proper h.convex h.closed _ _).mp
      (h.gradient_mem_convexSubdiff hx))

theorem gradient_conjugate_gradient (h : IsLegendre f) (hx : x ∈ interior (effectiveDomain f)) :
    gradient (fun u => (Optimlib.fenchelConjugate f u).toReal)
      (gradient (fun y => (f y).toReal) x) = x :=
  h.eq_of_mem_convexSubdiff
    ((mem_convexSubdiff_iff_mem_convexSubdiff_conjugate h.proper h.convex h.closed _ _).mpr
      (h.fenchelConjugate.gradient_mem_convexSubdiff (h.gradient_mem_interior hx)))
    (h.gradient_mem_convexSubdiff hx)

theorem gradient_gradient_conjugate (h : IsLegendre f)
    (hu : u ∈ interior (effectiveDomain (Optimlib.fenchelConjugate f))) :
    gradient (fun y => (f y).toReal)
      (gradient (fun v => (Optimlib.fenchelConjugate f v).toReal) u) = u := by
  simpa only [fenchelMoreau h.proper h.convex h.closed] using
    h.fenchelConjugate.gradient_conjugate_gradient hu

theorem continuousOn_gradient (h : IsLegendre f) :
    ContinuousOn (gradient (fun y => (f y).toReal)) (interior (effectiveDomain f)) := by
  have hc := (convex_realEpigraph_iff_on_domain h.proper).mp h.convex
  exact continuousOn_gradient_of_convexOn isOpen_interior (hc.subset interior_subset hc.1.interior)
    h.smooth.differentiableOn

end IsLegendre

private theorem essentiallySmooth_coe {g : H → ℝ} (hd : Differentiable ℝ g) :
    IsEssentiallySmooth (fun x => (g x : EReal)) := by
  refine ⟨by simp, ?_, ?_⟩
  · simpa only [EReal.toReal_coe] using hd.differentiableOn (s := interior
      (effectiveDomain (fun x => (g x : EReal))))
  · simp

theorem isLegendre_halfNormSq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : IsLegendre (fun x : H => ↑(‖x‖ ^ 2 / 2 : ℝ)) := by
  let f (x : H) := (↑(‖x‖ ^ 2 / 2 : ℝ) : EReal)
  have he : fenchelConjugate f = f := fenchelConjugate_halfNormSq
  have hp : IsProperFunction f := isProperFunction_coe _
  have hc : Convex ℝ (realEpigraph f) := he ▸ convex_realEpigraph_fenchelConjugate f
  have hl : LowerSemicontinuous f := he ▸ lowerSemicontinuous_fenchelConjugate f
  have hid : Differentiable ℝ (id : H → H) := differentiable_id
  have hs : IsEssentiallySmooth f := by
    apply essentiallySmooth_coe
    simpa only [div_eq_mul_inv, id] using (hid.norm_sq ℝ).mul_const (2 : ℝ)⁻¹
  refine ⟨hp, hc, hl, hs,
    (isEssentiallyStrictlyConvex_iff_isEssentiallySmooth_conjugate hp hc hl).mpr ?_⟩
  rwa [he]

theorem isLegendre_exp : IsLegendre (fun x : ℝ => (Real.exp x : EReal)) := by
  refine ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr convexOn_exp,
    (continuous_coe_real_ereal.comp Real.continuous_exp).lowerSemicontinuous,
    essentiallySmooth_coe Real.differentiable_exp, ?_⟩
  intro s _ hs
  simpa only [EReal.toReal_coe] using strictConvexOn_exp.subset (subset_univ s) hs

end Optimlib
