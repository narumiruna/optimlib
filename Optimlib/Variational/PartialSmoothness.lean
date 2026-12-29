module

public import Optimlib.Convex.Conjugate
public import Optimlib.Convex.RelativeInterior
public import Optimlib.Variational.NormalCone
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics
open scoped Topology RealInnerProductSpace

namespace Optimlib

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : H → EReal} {M : Set H} {p : H} {φ : E → H} {ψ : H → E}

structure IsEmbeddedChartAt (M : Set H) (p : H) (φ : E → H) (ψ : H → E) : Prop where
  center : φ 0 = p
  smooth : ContDiffAt ℝ 2 φ 0
  immersion : Function.Injective (fderiv ℝ φ 0)
  mapsTo : ∀ᶠ t in 𝓝 0, φ t ∈ M
  inverse : Tendsto ψ (𝓝[M] p) (𝓝 0)
  left_inv : ∀ᶠ t in 𝓝 0, ψ (φ t) = t
  right_inv : ∀ᶠ x in 𝓝[M] p, φ (ψ x) = x

structure IsPartlySmoothAt (g : H → EReal) (M : Set H) (p : H) : Prop where
  mem : p ∈ M
  finite : ∀ᶠ x in 𝓝[M] p, g x ≠ ⊤ ∧ g x ≠ ⊥
  chart : ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (φ : E → H) (ψ : H → E),
    IsEmbeddedChartAt M p φ ψ ∧ ContDiffAt ℝ 2 (fun t => (g (φ t)).toReal) 0
  inner : ∀ v ∈ convexSubdiff g p, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝓝[M] p, ∃ w ∈ convexSubdiff g x, ‖w - v‖ < ε
  outer : ∀ {x v : ℕ → H} {u : H}, Tendsto x atTop (𝓝[M] p) → Tendsto v atTop (𝓝 u) →
    (∀ᶠ k in atTop, v k ∈ convexSubdiff g (x k)) → u ∈ convexSubdiff g p
  sharp : (vectorSpan ℝ (convexSubdiff g p) : Set H) = regularNormalConeAt M p

namespace IsEmbeddedChartAt

theorem mem (h : IsEmbeddedChartAt M p φ ψ) : p ∈ M :=
  h.center ▸ h.mapsTo.self_of_nhds

theorem tendsto (h : IsEmbeddedChartAt M p φ ψ) : Tendsto φ (𝓝 0) (𝓝[M] p) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.center ▸ h.smooth.continuousAt.tendsto, h.mapsTo⟩

theorem map_nhds_eq (h : IsEmbeddedChartAt M p φ ψ) : map φ (𝓝 0) = 𝓝[M] p := by
  refine le_antisymm h.tendsto (tendsto_id'.mp ?_)
  exact (tendsto_map.comp h.inverse).congr' h.right_inv

private theorem exists_closedBall (h : IsEmbeddedChartAt M p φ ψ) :
    ∃ r : ℝ, 0 < r ∧ (∀ ⦃t⦄, t ∈ Metric.closedBall 0 r →
      ContDiffAt ℝ 2 φ t ∧ φ t ∈ M ∧ ψ (φ t) = t) ∧
      ∀ᶠ y in 𝓝[M] p, ψ y ∈ Metric.closedBall 0 r ∧ φ (ψ y) = y := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((h.smooth.eventually (by norm_num)).and (h.mapsTo.and h.left_inv))
  exact ⟨r, hr, hb, (h.inverse.eventually (Metric.closedBall_mem_nhds 0 hr)).and h.right_inv⟩

theorem eventually_continuousWithinAt [FiniteDimensional ℝ E] (h : IsEmbeddedChartAt M p φ ψ) :
    ∀ᶠ x in 𝓝[M] p, ContinuousWithinAt ψ M x := by
  obtain ⟨r, _, hb, hcover⟩ := h.exists_closedBall
  filter_upwards [eventually_eventually_nhdsWithin.mpr hcover] with x hx
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨U, hU, hopen, hmem⟩ := mem_nhds_iff.mp hs
  have hc : IsCompact (φ '' (Metric.closedBall 0 r \ U)) :=
    ((isCompact_closedBall 0 r).diff hopen).image_of_continuousOn fun t ht =>
      (hb ht.1).1.continuousAt.continuousWithinAt
  have hnot : x ∉ φ '' (Metric.closedBall 0 r \ U) := by
    rintro ⟨a, ha, rfl⟩
    exact ha.2 ((hb ha.1).2.2 ▸ hmem)
  filter_upwards [hx, mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hnot)]
    with y hy hy'
  exact hU (by_contra fun hyU => hy' ⟨ψ y, ⟨hy.1, hyU⟩, hy.2⟩)

theorem posTangentConeAt_eq [FiniteDimensional ℝ E] (h : IsEmbeddedChartAt M p φ ψ) :
    posTangentConeAt M p = ((fderiv ℝ φ 0).range : Set H) := by
  have hd := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  apply Set.Subset.antisymm
  · intro d hdM
    obtain ⟨t, ht, v, hv, hm⟩ := (mem_posTangentConeAt_iff_exists_tendsto h.mem).mp hdM
    obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
    let x (i : ℕ) := p + t i • v i
    have hx : Tendsto x atTop (𝓝[M] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hm⟩
      simpa [x] using (tendsto_const_nhds (x := p)).add (ht₀.smul hv)
    have hind : Topology.IsInducing (fderiv ℝ φ 0) :=
      (LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ φ 0).toLinearMap)
        (LinearMap.ker_eq_bot.mpr h.immersion)).isInducing
    have hr := (hd.isLittleO.trans_isBigO (hd.isTheta_sub hind).isBigO_symm).comp_tendsto
      (h.inverse.comp hx)
    have hO : (fun i => φ (ψ (x i)) - φ 0) =O[atTop] t := by
      have hscale : (fun i => t i • v i) =O[atTop] t := by
        simpa using (isBigO_refl t atTop).smul (hv.isBigO_one ℝ)
      refine hscale.congr' ?_ .rfl
      filter_upwards [hx.eventually h.right_inv] with i hi
      simp only [hi, h.center, x, add_sub_cancel_left]
    have hlim := hv.sub (hr.trans_isBigO hO).tendsto_inv_smul_nhds_zero
    rw [sub_zero] at hlim
    refine (fderiv ℝ φ 0).range.isClosed_of_finiteDimensional.mem_of_tendsto hlim ?_
    filter_upwards [hx.eventually h.right_inv, hpos] with i hi (ht' : 0 < t i)
    simp only [Function.comp_apply, hi, h.center, x, add_sub_cancel_left, sub_zero,
      smul_sub, inv_smul_smul₀ ht'.ne', sub_sub_cancel]
    exact (fderiv ℝ φ 0).range.smul_mem _ ⟨_, rfl⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    have hlim := (hd.hasLineDerivAt a).tendsto_slope_zero_right.comp ht
    refine mem_posTangentConeAt_of_tendsto ht hlim ?_
    obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
    have ha : Tendsto (fun i => t i • a) atTop (𝓝 0) := by simpa using ht₀.smul_const a
    filter_upwards [ha.eventually h.mapsTo, hpos] with i hi (ht' : 0 < t i)
    simpa only [Function.comp_apply, smul_inv_smul₀ ht'.ne', zero_add, h.center,
      add_sub_cancel] using hi

theorem regularNormalConeAt_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (h : IsEmbeddedChartAt M p φ ψ) :
    regularNormalConeAt M p = ((fderiv ℝ φ 0).rangeᗮ : Set H) := by
  rw [regularNormalConeAt_eq_conePolar h.mem, h.posTangentConeAt_eq]
  ext v
  rw [SetLike.mem_coe, mem_conePolar, SetLike.mem_coe, Submodule.mem_orthogonal']
  refine ⟨fun hv a ha => le_antisymm (hv a ha) ?_, fun hv a ha => (hv a ha).le⟩
  simpa using hv (-a) ((fderiv ℝ φ 0).range.neg_mem ha)

private theorem orthogonal_of_localMin {z : H} {t : E} (hd : DifferentiableAt ℝ φ t)
    (hm : IsLocalMin (fun s => dist z (φ s)) t) : z - φ t ∈ (fderiv ℝ φ t).rangeᗮ := by
  have hm' : IsLocalMin (fun s => ‖z - φ s‖ ^ 2) t := by
    filter_upwards [hm] with s hs
    simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hs 2
  have he := hm'.hasFDerivAt_eq_zero (hd.hasFDerivAt.const_sub z).norm_sq
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨a, rfl⟩
  rw [inner_sub_left, sub_eq_zero]
  symm
  simpa [sub_eq_zero] using DFunLike.congr_fun he a

theorem exists_localProjection [FiniteDimensional ℝ E] (h : IsEmbeddedChartAt M p φ ψ) :
    ∃ t : H → E, Tendsto t (𝓝 p) (𝓝 0) ∧ ∀ᶠ z in 𝓝 p,
      φ (t z) ∈ M ∧ IsLocalMinOn (dist z) M (φ (t z)) ∧
      z - φ (t z) ∈ (fderiv ℝ φ (t z)).rangeᗮ := by
  obtain ⟨r, hr, hb, hcover⟩ := h.exists_closedBall
  have h0 : (0 : E) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  have hex (z : H) : ∃ s ∈ Metric.closedBall (0 : E) r,
      IsMinOn (fun s => dist z (φ s)) (Metric.closedBall 0 r) s := by
    refine (isCompact_closedBall 0 r).exists_isMinOn ⟨0, h0⟩ fun s hs => ?_
    exact ContinuousAt.continuousWithinAt (continuousAt_const.dist (hb hs).1.continuousAt)
  choose t ht hmin using hex
  have hx : Tendsto (fun z => φ (t z)) (𝓝 p) (𝓝[M] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr ?_,
      .of_forall fun z => (hb (ht z)).2.1⟩
    have hd : Tendsto (fun z => dist z p) (𝓝 p) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp tendsto_id
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (by simpa using hd.add hd)
    refine (dist_triangle _ z _).trans (add_le_add_left ?_ _)
    rw [dist_comm]
    simpa only [h.center] using isMinOn_iff.mp (hmin z) 0 h0
  have ht₀ : Tendsto t (𝓝 p) (𝓝 0) := (h.inverse.comp hx).congr
    (fun z => (hb (ht z)).2.2)
  refine ⟨t, ht₀, ?_⟩
  filter_upwards [ht₀.eventually (Metric.ball_mem_nhds 0 hr),
    hx.eventually (eventually_eventually_nhdsWithin.mpr hcover)] with z hz hnear
  refine ⟨(hb (ht z)).2.1, ?_, orthogonal_of_localMin
    ((hb (ht z)).1.differentiableAt (by norm_num)) ((hmin z).isLocalMin ?_)⟩
  · filter_upwards [hnear] with y hy
    simpa only [hy.2] using isMinOn_iff.mp (hmin z) (ψ y) hy.1
  · exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall

end IsEmbeddedChartAt

variable [FiniteDimensional ℝ H]

theorem IsPartlySmoothAt.of_chart [FiniteDimensional ℝ E] (hφ : IsEmbeddedChartAt M p φ ψ)
    (hfinite : ∀ᶠ x in 𝓝[M] p, g x ≠ ⊤ ∧ g x ≠ ⊥)
    (hsmooth : ContDiffAt ℝ 2 (fun t => (g (φ t)).toReal) 0)
    (hinner : ∀ v ∈ convexSubdiff g p, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in 𝓝[M] p, ∃ w ∈ convexSubdiff g x, ‖w - v‖ < ε)
    (hsharp : vectorSpan ℝ (convexSubdiff g p) = (fderiv ℝ φ 0).rangeᗮ) :
    IsPartlySmoothAt g M p := by
  refine ⟨hφ.mem, hfinite, ⟨E, _, _, inferInstance, φ, ψ, hφ, hsmooth⟩, hinner, ?_, by
    rw [hφ.regularNormalConeAt_eq, hsharp]⟩
  intro x v u hx hv hsub
  obtain ⟨hp, hb⟩ := hfinite.self_of_nhdsWithin hφ.mem
  refine ⟨hp, hb, fun y => ?_⟩
  have hg : Tendsto (fun k => (g (x k)).toReal) atTop (𝓝 (g p).toReal) := by
    have ht := hsmooth.continuousAt.tendsto.comp (hφ.inverse.comp hx)
    rw [hφ.center] at ht
    refine ht.congr' ?_
    filter_upwards [hx.eventually hφ.right_inv] with k hk
    simp only [Function.comp_apply, hk]
  rw [← EReal.coe_toReal hp hb, ← EReal.coe_add]
  refine le_of_tendsto (EReal.tendsto_coe.mpr
    (hg.add (hv.inner ((tendsto_nhdsWithin_iff.mp hx).1.const_sub y)))) ?_
  filter_upwards [hsub] with k hk
  rw [EReal.coe_add, EReal.coe_toReal hk.1 hk.2.1]
  exact hk.2.2 y

theorem IsEmbeddedChartAt.affine {T : Submodule ℝ H}
    (hM : ∀ᶠ x in 𝓝 p, x ∈ M ↔ x - p ∈ T) :
    IsEmbeddedChartAt M p (fun t : T => p + (t : H))
      (fun x => T.orthogonalProjectionOnto (x - p)) := by
  have hd : HasFDerivAt (fun t : T => p + (t : H)) T.subtypeL 0 :=
    T.subtypeL.hasFDerivAt.const_add p
  refine ⟨by simp, contDiffAt_const.add T.subtypeL.contDiff.contDiffAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd.fderiv]
    exact T.subtype_injective
  · have ht : Tendsto (fun t : T => p + (t : H)) (𝓝 0) (𝓝 p) := by
      simpa using hd.continuousAt.tendsto
    filter_upwards [ht.eventually hM] with t ht
    exact ht.mpr (by simp)
  · have hc : Continuous (fun x => T.orthogonalProjectionOnto (x - p)) := by fun_prop
    simpa using (hc.tendsto p).mono_left (nhdsWithin_le_nhds (s := M))
  · exact .of_forall fun t => by simp
  · filter_upwards [hM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxM
    rw [T.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (hx.mp hxM), add_sub_cancel]

theorem IsPartlySmoothAt.of_affine {T : Submodule ℝ H}
    (hM : ∀ᶠ x in 𝓝 p, x ∈ M ↔ x - p ∈ T) (hfinite : g p ≠ ⊤) (hbot : g p ≠ ⊥)
    (a : H) (ha : ∀ᶠ x in 𝓝[M] p, g x = g p + (⟪a, x - p⟫ : ℝ))
    (hsub : ∀ᶠ x in 𝓝[M] p, convexSubdiff g x = convexSubdiff g p)
    (hsharp : vectorSpan ℝ (convexSubdiff g p) = Tᗮ) : IsPartlySmoothAt g M p := by
  have hc := IsEmbeddedChartAt.affine hM
  refine of_chart hc ?_ ?_ ?_ ?_
  · filter_upwards [ha] with x hx
    rw [hx, ← EReal.coe_toReal hfinite hbot, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · have hs : ContDiffAt ℝ 2 (fun t : T => (g p).toReal + ⟪a, (t : H)⟫) 0 :=
      contDiffAt_const.add (contDiffAt_const.inner ℝ T.subtypeL.contDiff.contDiffAt)
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hc.tendsto.eventually ha] with t ht
    rw [ht, add_sub_cancel_left, EReal.toReal_add hfinite hbot (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _), EReal.toReal_coe]
  · intro v hv ε hε
    filter_upwards [hsub] with x hx
    exact ⟨v, hx.symm ▸ hv, by simpa⟩
  · have hd : HasFDerivAt (fun t : T => p + (t : H)) T.subtypeL 0 :=
      T.subtypeL.hasFDerivAt.const_add p
    rw [hd.fderiv, hsharp]
    exact congrArg Submodule.orthogonal T.range_subtype.symm

omit [FiniteDimensional ℝ H] in
private theorem exists_inner_pos_of_intrinsicInterior {C : Set H} {u d : H}
    (hu : u ∈ intrinsicInterior ℝ C) (hd : d ∈ vectorSpan ℝ C) (hn : ‖d‖ = 1) :
    ∃ a ∈ C, 0 < ⟪a - u, d⟫ := by
  obtain ⟨huC, hri⟩ := mem_intrinsicInterior_iff_nhdsWithin.mp hu
  have hline : Tendsto (fun t : ℝ => t • d + u) (𝓝[>] 0) (𝓝[↑(affineSpan ℝ C)] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun t => ?_⟩
    · have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using (ht.smul_const d).add_const u
    · rw [← direction_affineSpan] at hd
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ C).direction.smul_mem t hd) (subset_affineSpan ℝ C huC)
  obtain ⟨t, ht, hmem⟩ := (eventually_mem_nhdsWithin.and (hline.eventually hri)).exists
  refine ⟨t • d + u, hmem, ?_⟩
  simpa only [add_sub_cancel_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one] using (show 0 < t from ht)

omit [FiniteDimensional ℝ H] in
private theorem inner_normalized_sub_le {x y v w : H} (hv : v ∈ convexSubdiff g x)
    (hw : w ∈ convexSubdiff g y) (a : H) (hn : ‖‖x - y‖⁻¹ • (x - y)‖ = 1) :
    ⟪a - v, ‖x - y‖⁻¹ • (x - y)⟫ ≤ ‖w - a‖ := by
  have hmono : ⟪w - v, ‖x - y‖⁻¹ • (x - y)⟫ ≤ 0 := by
    rw [real_inner_smul_right, inner_sub_left]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have h₁ := hv.2.2 y
    have h₂ := hw.2.2 x
    rw [← neg_sub x y, inner_neg_right] at h₁
    rw [← EReal.coe_toReal hv.1 hv.2.1, ← EReal.coe_toReal hw.1 hw.2.1,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁ h₂
    linarith only [h₁, h₂]
  rw [← sub_add_sub_cancel a w v, inner_add_left]
  refine (add_le_of_nonpos_right hmono).trans ((real_inner_le_norm _ _).trans ?_)
  rw [hn, mul_one, norm_sub_rev]

theorem IsPartlySmoothAt.identifies (h : IsPartlySmoothAt g M p) {z v : ℕ → H} {u : H}
    (hz : Tendsto z atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 u))
    (hsub : ∀ᶠ k in atTop, v k ∈ convexSubdiff g (z k))
    (hu : u ∈ intrinsicInterior ℝ (convexSubdiff g p)) : ∀ᶠ k in atTop, z k ∈ M := by
  by_contra hbad
  obtain ⟨E, _, _, _, φ, ψ, hφ, -⟩ := h.chart
  obtain ⟨t, ht, hproj⟩ := hφ.exists_localProjection
  obtain ⟨n, hn, hn'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hbad).and_eventually (hz.eventually hproj))
  let y (i : ℕ) := φ (t (z i))
  let q (i : ℕ) := ‖z i - y i‖⁻¹ • (z i - y i)
  have hq (i : ℕ) : ‖q (n i)‖ = 1 := by
    refine norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr fun he => ?_)
    exact (hn' i).1 (he.symm ▸ (hn' i).2.1)
  obtain ⟨d, hd, j, hj, hlim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq
    (fun i => show q (n i) ∈ Metric.sphere (0 : H) 1 by simpa using hq i)
  let k := n ∘ j
  have hk : Tendsto k atTop atTop := hn.comp hj.tendsto_atTop
  have hnormal : d ∈ vectorSpan ℝ (convexSubdiff g p) := by
    change d ∈ (vectorSpan ℝ (convexSubdiff g p) : Set H)
    rw [h.sharp, hφ.regularNormalConeAt_eq, SetLike.mem_coe, Submodule.mem_orthogonal']
    rintro _ ⟨b, rfl⟩
    have hdφ := (hφ.smooth.continuousAt_fderiv (by norm_num)).tendsto.comp
      (ht.comp (hz.comp hk))
    refine tendsto_nhds_unique_of_eventuallyEq (hlim.inner (hdφ.eval_const b))
      tendsto_const_nhds (.of_forall fun i => ?_)
    have horth := (hn' (j i)).2.2.2
    exact (Submodule.mem_orthogonal' _ _).mp
      (Submodule.smul_mem _ (‖z (k i) - y (k i)‖⁻¹) horth) _ ⟨b, rfl⟩
  obtain ⟨a, ha, hpos⟩ := exists_inner_pos_of_intrinsicInterior hu hnormal (by simpa using hd)
  obtain ⟨ε, hε, hlt⟩ := exists_between hpos
  have hy : Tendsto (y ∘ k) atTop (𝓝[M] p) := hφ.tendsto.comp (ht.comp (hz.comp hk))
  have hgt := ((tendsto_const_nhds.sub (hv.comp hk)).inner hlim).eventually_const_lt hlt
  obtain ⟨i, hi, hvi, w, hw, hw'⟩ := (hgt.and ((hk.eventually hsub).and
    (hy.eventually (h.inner a ha ε hε)))).exists
  exact (not_lt_of_ge (inner_normalized_sub_le hvi hw a (hq (j i)))) (hw'.trans hi)

end Optimlib
