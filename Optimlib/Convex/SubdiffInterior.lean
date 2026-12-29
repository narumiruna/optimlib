module

public import Optimlib.Convex.SubdiffBasic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {x u : H} {K : ℝ≥0}

theorem norm_le_of_mem_convexSubdiff (hf : IsProperFunction f) {s : Set H}
    (hs : s ∈ 𝓝 x) (hdom : s ⊆ effectiveDomain f)
    (hL : LipschitzOnWith K (fun y => (f y).toReal) s) (hu : u ∈ convexSubdiff f x) :
    ‖u‖ ≤ K := by
  by_cases h : u = 0
  · simp [h]
  have ht : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    simpa only [zero_smul, add_zero] using hcont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨t, ht₀, hyt⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ht.eventually hs)).exists
  have ht' : 0 < t := ht₀
  have hx := mem_of_mem_nhds hs
  have hsub := (mem_convexSubdiff_iff_on_domain hf (hdom hx)).mp hu _ (hdom hyt)
  have hdist := hL.dist_le_mul _ hyt _ hx
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.le]
    at hdist
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsub
  apply le_of_mul_le_mul_right _ (mul_pos ht' (norm_pos_iff.mpr h))
  linarith only [hsub, (le_abs_self _).trans hdist]

theorem norm_le_of_mem_convexSubdiff_coe {g : H → ℝ} (hL : LipschitzWith K g)
    (hu : u ∈ convexSubdiff (fun y => (g y : EReal)) x) : ‖u‖ ≤ K := by
  refine norm_le_of_mem_convexSubdiff (isProperFunction_coe g) univ_mem (by simp) ?_ hu
  simpa using (hL.lipschitzOnWith (s := univ))

variable [FiniteDimensional ℝ H]

theorem eventually_norm_le_convexSubdiff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hx : x ∈ interior (effectiveDomain f)) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 x, ∀ u ∈ convexSubdiff f z, ‖u‖ ≤ C := by
  obtain ⟨K, s, hs, hL⟩ :=
    ((convex_realEpigraph_iff_on_domain hf).mp hc).locallyLipschitzOn_interior hx
  rw [isOpen_interior.nhdsWithin_eq hx] at hs
  refine ⟨K, ?_⟩
  filter_upwards [isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.mpr (inter_mem hs (mem_interior_iff_mem_nhds.mp hx)))] with z hz
  exact fun _ hu => norm_le_of_mem_convexSubdiff hf (mem_interior_iff_mem_nhds.mp hz)
    inter_subset_right (hL.mono inter_subset_left) hu

theorem isCompact_convexSubdiff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hx : x ∈ interior (effectiveDomain f)) : IsCompact (convexSubdiff f x) := by
  obtain ⟨C, hC⟩ := eventually_norm_le_convexSubdiff hf hc hx
  refine (isCompact_closedBall (0 : H) C).of_isClosed_subset (isClosed_convexSubdiff _ _) ?_
  exact fun u hu => by simpa [Metric.mem_closedBall] using hC.self_of_nhds u hu

theorem mem_convexSubdiff_of_tendsto (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hx : x ∈ interior (effectiveDomain f)) {ι : Type*} {l : Filter ι} [l.NeBot]
    {z u : ι → H} {v : H} (hz : Tendsto z l (𝓝 x)) (hu : Tendsto u l (𝓝 v))
    (hm : ∀ᶠ i in l, u i ∈ convexSubdiff f (z i)) : v ∈ convexSubdiff f x := by
  apply subgradient_of_support_on_domain hf (interior_subset hx)
  intro y hy
  have hcont := ((convex_realEpigraph_iff_on_domain hf).mp hc).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hx)
  refine le_of_tendsto ((hcont.tendsto.comp hz).add
    (hu.inner (𝕜 := ℝ) (tendsto_const_nhds.sub hz))) ?_
  filter_upwards [hm] with i hi
  exact (mem_convexSubdiff_iff_on_domain hf hi.1).mp hi y hy

theorem lipschitzWith_iff_norm_le_convexSubdiff {g : H → ℝ} (hc : ConvexOn ℝ univ g) :
    LipschitzWith K g ↔ ∀ x, ∀ u ∈ convexSubdiff (fun y => (g y : EReal)) x, ‖u‖ ≤ K := by
  refine ⟨fun h _ _ => norm_le_of_mem_convexSubdiff_coe h, fun h => ?_⟩
  have bound (x y : H) : g x - g y ≤ K * dist x y := by
    obtain ⟨u, hu⟩ := convexSubdiff_coe_nonempty hc x
    have hsub := mem_convexSubdiff_coe_iff.mp hu y
    have hinner := (abs_real_inner_le_norm u (y - x)).trans
      (mul_le_mul_of_nonneg_right (h x u hu) (norm_nonneg _))
    rw [dist_comm, dist_eq_norm]
    linarith [(abs_le.mp hinner).1]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound x y, by rw [dist_comm]; exact bound y x⟩

end Optimlib
