module

public import Optimlib.Analysis.Semismooth
public import Optimlib.Convex.DirectionalDerivative
public import Optimlib.Convex.SubdiffInterior

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {x d u : H}

private theorem convexDirectionalDeriv_le_inner (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f) {t : ℝ} (ht : 0 < t) (hu : u ∈ convexSubdiff f (x + t • d)) :
    convexDirectionalDeriv f x d ≤ (⟪u, d⟫ : EReal) := by
  refine (convexDirectionalDeriv_le_div f x d ht).trans ?_
  have h := (mem_convexSubdiff_iff_on_domain hf hu.1).mp hu x hx
  rw [sub_add_cancel_left, inner_neg_right, real_inner_smul_right] at h
  rw [← hf.coe_toReal hu.1, ← hf.coe_toReal hx, ← EReal.coe_sub, ← EReal.coe_div,
    EReal.coe_le_coe_iff, div_le_iff₀ ht]
  linarith

private theorem tendsto_add_smul_right (x d : H) :
    Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using
    (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))

variable [FiniteDimensional ℝ H]

theorem exists_mem_convexSubdiff_eq_convexDirectionalDeriv (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) (d : H) :
    ∃ u ∈ convexSubdiff f x, (⟪u, d⟫ : EReal) = convexDirectionalDeriv f x d := by
  classical
  let z (t : ℝ) := x + t • d
  have hz : Tendsto z (𝓝[>] 0) (𝓝 x) := tendsto_add_smul_right x d
  have hex (t : ℝ) (h : z t ∈ interior (effectiveDomain f)) :=
    convexSubdiff_nonempty_of_mem_intrinsicInterior hf hc (interior_subset_intrinsicInterior h)
  let u (t : ℝ) := if h : z t ∈ interior (effectiveDomain f) then (hex t h).choose else 0
  have hm : ∀ᶠ t in 𝓝[>] 0, u t ∈ convexSubdiff f (z t) := by
    filter_upwards [hz.eventually (isOpen_interior.mem_nhds hx)] with t ht
    rw [show u t = (hex t ht).choose from dite_eq_left ht]
    exact (hex t ht).choose_spec
  obtain ⟨C, hC⟩ := eventually_norm_le_convexSubdiff hf hc hx
  have hb : ∀ᶠ t in 𝓝[>] 0, u t ∈ Metric.closedBall (0 : H) C := by
    filter_upwards [hm, hz.eventually hC] with t h ht
    simpa only [Metric.mem_closedBall, dist_zero_right] using ht _ h
  obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : H) C).exists_mapClusterPt_of_frequently
    hb.frequently
  obtain ⟨φ, hφ, ht⟩ := hv.exists_seq_tendsto
  have hvx := mem_convexSubdiff_of_tendsto hf hc hx (hz.comp ht) hφ (ht.eventually hm)
  refine ⟨v, hvx, le_antisymm
    ((mem_convexSubdiff_iff_le_convexDirectionalDeriv hf (interior_subset hx)).mp hvx d) ?_⟩
  apply ge_of_tendsto (EReal.tendsto_coe.mpr (hφ.inner (𝕜 := ℝ) (tendsto_const_nhds (x := d))))
  filter_upwards [ht.eventually self_mem_nhdsWithin, ht.eventually hm] with n hn hun
  exact convexDirectionalDeriv_le_inner hf (interior_subset hx) hn hun

theorem convexDirectionalDeriv_eq_supportFunction (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) (d : H) :
    convexDirectionalDeriv f x d = supportFunction (convexSubdiff f x) d := by
  obtain ⟨u, hu, he⟩ := exists_mem_convexSubdiff_eq_convexDirectionalDeriv hf hc hx d
  unfold supportFunction
  refine le_antisymm ?_ (iSup₂_le fun v hv => ?_)
  · rw [← he, real_inner_comm]
    exact le_iSup₂ (f := fun v _ => (⟪d, v⟫ : EReal)) u hu
  · rw [real_inner_comm]
    exact (mem_convexSubdiff_iff_le_convexDirectionalDeriv hf (interior_subset hx)).mp hv d

theorem convexDirectionalDeriv_finite (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) (d : H) :
    convexDirectionalDeriv f x d ≠ ⊤ ∧ convexDirectionalDeriv f x d ≠ ⊥ := by
  obtain ⟨_, _, he⟩ := exists_mem_convexSubdiff_eq_convexDirectionalDeriv hf hc hx d
  rw [← he]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

theorem inner_le_convexDirectionalDeriv_toReal (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f))
    (hu : u ∈ convexSubdiff f x) (d : H) :
    ⟪u, d⟫ ≤ (convexDirectionalDeriv f x d).toReal := by
  have h := (mem_convexSubdiff_iff_le_convexDirectionalDeriv hf (interior_subset hx)).mp hu d
  exact EReal.coe_le_coe_iff.mp
    (h.trans (EReal.le_coe_toReal (convexDirectionalDeriv_finite hf hc hx d).1))

theorem convexDirectionalDeriv_toReal_smul (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f))
    {a : ℝ} (ha : 0 ≤ a) (d : H) :
    (convexDirectionalDeriv f x (a • d)).toReal = a * (convexDirectionalDeriv f x d).toReal := by
  obtain ⟨u, hu, he⟩ := exists_mem_convexSubdiff_eq_convexDirectionalDeriv hf hc hx (a • d)
  obtain ⟨v, hv, he'⟩ := exists_mem_convexSubdiff_eq_convexDirectionalDeriv hf hc hx d
  apply le_antisymm
  · rw [← he, EReal.toReal_coe, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_convexDirectionalDeriv_toReal hf hc hx hu d) ha
  · rw [← he', EReal.toReal_coe, ← real_inner_smul_right]
    exact inner_le_convexDirectionalDeriv_toReal hf hc hx hv _

theorem convexDirectionalDeriv_toReal_add_le (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) (d e : H) :
    (convexDirectionalDeriv f x (d + e)).toReal ≤
      (convexDirectionalDeriv f x d).toReal + (convexDirectionalDeriv f x e).toReal := by
  obtain ⟨u, hu, he⟩ := exists_mem_convexSubdiff_eq_convexDirectionalDeriv hf hc hx (d + e)
  rw [← he, EReal.toReal_coe, inner_add_right]
  exact add_le_add (inner_le_convexDirectionalDeriv_toReal hf hc hx hu d)
    (inner_le_convexDirectionalDeriv_toReal hf hc hx hu e)

theorem continuous_convexDirectionalDeriv_toReal (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) :
    Continuous (fun d => (convexDirectionalDeriv f x d).toReal) := by
  have h : ConvexOn ℝ univ (fun d => (convexDirectionalDeriv f x d).toReal) := by
    refine ⟨convex_univ, fun d _ e _ a b ha hb _ => ?_⟩
    simpa only [convexDirectionalDeriv_toReal_smul hf hc hx ha,
      convexDirectionalDeriv_toReal_smul hf hc hx hb, smul_eq_mul] using
      convexDirectionalDeriv_toReal_add_le hf hc hx (a • d) (b • e)
  exact continuousOn_univ.mp (h.continuousOn isOpen_univ)

theorem hasRightDerivative_convexDirectionalDeriv (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ interior (effectiveDomain f)) (d : H) :
    HasRightDerivative (fun z => (f z).toReal) x d (convexDirectionalDeriv f x d).toReal := by
  obtain ⟨ht, hb⟩ := convexDirectionalDeriv_finite hf hc hx d
  apply ((EReal.tendsto_toReal ht hb).comp
    (tendsto_convexDirectionalDeriv hf hc (interior_subset hx) d)).congr'
  filter_upwards [(tendsto_add_smul_right x d).eventually (mem_interior_iff_mem_nhds.mp hx)]
    with t ht
  simp only [Function.comp_apply, smul_eq_mul, ← div_eq_inv_mul]
  rw [← hf.coe_toReal ht, ← hf.coe_toReal (interior_subset hx), ← EReal.coe_sub,
    ← EReal.coe_div, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]

variable {f : H → ℝ}

theorem exists_mem_convexSubdiff_coe_eq_support (hc : ConvexOn ℝ univ f) (x d : H) :
    ∃ u ∈ convexSubdiff (fun z => (f z : EReal)) x,
      (⟪u, d⟫ : EReal) = supportFunction (convexSubdiff (fun z => (f z : EReal)) x) d := by
  have hf := isProperFunction_coe f
  have he := convex_realEpigraph_coe_iff.mpr hc
  have hx : x ∈ interior (effectiveDomain (fun z => (f z : EReal))) := by simp
  rw [← convexDirectionalDeriv_eq_supportFunction hf he hx d]
  exact exists_mem_convexSubdiff_eq_convexDirectionalDeriv hf he hx d

theorem supportFunction_convexSubdiff_coe_finite (hc : ConvexOn ℝ univ f) (x d : H) :
    supportFunction (convexSubdiff (fun z => (f z : EReal)) x) d ≠ ⊤ ∧
    supportFunction (convexSubdiff (fun z => (f z : EReal)) x) d ≠ ⊥ := by
  obtain ⟨_, _, he⟩ := exists_mem_convexSubdiff_coe_eq_support hc x d
  rw [← he]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

theorem hasRightDerivative_support_convexSubdiff (hc : ConvexOn ℝ univ f) (x d : H) :
    HasRightDerivative f x d
      (supportFunction (convexSubdiff (fun z => (f z : EReal)) x) d).toReal := by
  have hf := isProperFunction_coe f
  have he := convex_realEpigraph_coe_iff.mpr hc
  have hx : x ∈ interior (effectiveDomain (fun z => (f z : EReal))) := by simp
  rw [← convexDirectionalDeriv_eq_supportFunction hf he hx d]
  simpa only [EReal.toReal_coe] using hasRightDerivative_convexDirectionalDeriv hf he hx d

end Optimlib
