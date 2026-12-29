module

public import Optimlib.Convex.Differentiability
public import Optimlib.Convex.SubdiffMax

@[expose] public section

set_option autoImplicit false

open Filter Function Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

theorem exists_eq_ciSup_of_compact {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] {f : A → ℝ} (hf : Continuous f) : ∃ a, f a = ⨆ b, f b :=
  (isCompact_range hf).sSup_mem (range_nonempty _)

variable {A : Type*} [MetricSpace A] [CompactSpace A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : A → H → ℝ} {g : A → H → H}
  (hc : ∀ a, ConvexOn ℝ univ (f a)) (hd : ∀ a x, HasGradientAt (f a) (g a x) x)
  (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))

include hc hd hf in
private theorem active_gradient_mem_convexSubdiff_ciSup {x : H} {a : A}
    (ha : f a x = ⨆ b, f b x) :
    g a x ∈ convexSubdiff (fun y => ↑(⨆ b, f b y)) x := by
  apply convexSubdiff_subset_of_le_of_eq
    (fun y => le_ciSup (isCompact_range (hf.uncurry_right y)).bddAbove a) ha
  rw [(hasGradientAt_iff_convexSubdiff_coe_eq_singleton (hc a)).mp (hd a x)]
  exact mem_singleton_self _

variable [Nonempty A]

include hc hd hf hg

private theorem exists_active_gradient_dominating (x d : H) :
    ∃ a, f a x = (⨆ b, f b x) ∧
      ∀ u ∈ convexSubdiff (fun y => ↑(⨆ b, f b y)) x, ⟪u, d⟫ ≤ ⟪g a x, d⟫ := by
  choose p hp using fun y => exists_eq_ciSup_of_compact (hf.uncurry_right y)
  let z (t : ℝ) := x + t • d
  have hz : Tendsto z (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))
  have hm : ∀ᶠ t in 𝓝[>] 0, p (z t) ∈ univ := Eventually.of_forall fun _ => mem_univ _
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_mapClusterPt_of_frequently hm.frequently
  obtain ⟨φ, hφ, ht⟩ := ha.exists_seq_tendsto
  have hpair := hφ.prodMk_nhds (hz.comp ht)
  refine ⟨a, le_antisymm (le_ciSup (isCompact_range (hf.uncurry_right x)).bddAbove a)
    (ciSup_le fun b => ?_), fun u hu => ?_⟩
  · apply le_of_tendsto_of_tendsto (((hf.uncurry_left b).tendsto x).comp (hz.comp ht))
      ((hf.tendsto (a, x)).comp hpair)
    exact Eventually.of_forall fun n =>
      (le_ciSup (isCompact_range (hf.uncurry_right (z (φ n)))).bddAbove b).trans_eq (hp _).symm
  · apply ge_of_tendsto (((hg.tendsto (a, x)).comp hpair).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := d)))
    filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
    change ⟪u, d⟫ ≤ ⟪g (p (z (φ n))) (z (φ n)), d⟫
    apply le_of_mul_le_mul_left _ (show 0 < φ n from hn)
    have h₁ := mem_convexSubdiff_coe_iff.mp hu (z (φ n))
    have h₂ := mem_convexSubdiff_coe_iff.mp
      (active_gradient_mem_convexSubdiff_ciSup hc hd hf (hp (z (φ n)))) x
    rw [show z (φ n) - x = φ n • d from add_sub_cancel_left _ _, real_inner_smul_right] at h₁
    rw [show x - z (φ n) = -(φ n • d) from sub_add_cancel_left _ _, inner_neg_right,
      real_inner_smul_right] at h₂
    linarith only [h₁, h₂]

theorem hasRightDerivative_ciSup_of_compact (x d : H) :
    ∃ a, f a x = (⨆ b, f b x) ∧
      IsMaxOn (fun b => ⟪g b x, d⟫) {b | f b x = ⨆ c, f c x} a ∧
      HasRightDerivative (fun y => ⨆ b, f b y) x d ⟪g a x, d⟫ := by
  obtain ⟨a, ha, hm⟩ := exists_active_gradient_dominating hc hd hf hg x d
  refine ⟨a, ha, fun b hb => hm _ (active_gradient_mem_convexSubdiff_ciSup hc hd hf hb), ?_⟩
  have hs : supportFunction (convexSubdiff (fun y => ↑(⨆ b, f b y)) x) d =
      (⟪g a x, d⟫ : EReal) := by
    refine le_antisymm (supportFunction_le_coe_iff.mpr hm) ?_
    rw [real_inner_comm]
    exact inner_le_supportFunction (active_gradient_mem_convexSubdiff_ciSup hc hd hf ha) d
  have h := hasRightDerivative_support_convexSubdiff
    (convexOn_ciSup_of_bddAbove hc fun y => (isCompact_range (hf.uncurry_right y)).bddAbove) x d
  rwa [hs, EReal.toReal_coe] at h

theorem convexSubdiff_ciSup_of_compact (x : H) :
    convexSubdiff (fun y => ↑(⨆ b, f b y)) x =
      convexHull ℝ ((fun a => g a x) '' {a | f a x = ⨆ b, f b x}) := by
  refine Subset.antisymm (fun u hu => ?_) (convexHull_min ?_ (convex_convexSubdiff _ _))
  · let S := {a | f a x = ⨆ b, f b x}
    have hne : S.Nonempty := exists_eq_ciSup_of_compact (hf.uncurry_right x)
    have hS : IsCompact S := (isClosed_eq (hf.uncurry_right x) continuous_const).isCompact
    apply (mem_iff_forall_inner_le_supportFunction
      (convexHull_nonempty_iff.mpr (hne.image (fun a => g a x))) (convex_convexHull _ _)
      (isCompact_convexHull (hS.image (hg.uncurry_right x))).isClosed).mpr
    intro d
    obtain ⟨a, ha, hm⟩ := exists_active_gradient_dominating hc hd hf hg x d
    have hmem : g a x ∈ (fun b => g b x) '' S := ⟨a, ha, rfl⟩
    refine le_trans ?_ (inner_le_supportFunction (subset_convexHull ℝ _ hmem) d)
    rw [real_inner_comm u, real_inner_comm (g a x), EReal.coe_le_coe_iff]
    exact hm u hu
  · rintro _ ⟨a, ha, rfl⟩
    exact active_gradient_mem_convexSubdiff_ciSup hc hd hf ha

theorem hasGradientAt_ciSup_of_active_eq {x u : H}
    (hu : ∀ a, f a x = (⨆ b, f b x) → g a x = u) :
    HasGradientAt (fun y => ⨆ b, f b y) u x := by
  apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton
    (convexOn_ciSup_of_bddAbove hc fun y => (isCompact_range (hf.uncurry_right y)).bddAbove)).mpr
  have he : (fun a => g a x) '' {a | f a x = ⨆ b, f b x} = {u} := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_compact (hf.uncurry_right x)
    refine eq_singleton_iff_unique_mem.mpr ⟨⟨a, ha, hu a ha⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hu b hb
  rw [convexSubdiff_ciSup_of_compact hc hd hf hg, he, convexHull_singleton]

theorem hasGradientAt_ciSup_of_unique {x : H} {a : A}
    (ha : ∀ b, f b x = (⨆ c, f c x) → b = a) :
    HasGradientAt (fun y => ⨆ b, f b y) (g a x) x := by
  apply hasGradientAt_ciSup_of_active_eq hc hd hf hg
  intro b hb
  rw [ha b hb]

end Optimlib
