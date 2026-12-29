import Optimlib

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.MovingKink

noncomputable section

def z (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

def g (x : ℝ) : EReal := ↑|x|

def moving (n : ℕ) (x : ℝ) : EReal := ↑|x - z n|

theorem z_tendsto : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem moving_epi : EpiConverges moving g := by
  have h {x : ℝ} {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 x)) :
      Tendsto (fun n => moving n (X n)) atTop (𝓝 (g x)) := by
    simpa only [moving, g, sub_zero] using EReal.tendsto_coe.mpr (hX.sub z_tendsto).abs
  exact epiConverges_iff.mpr ⟨fun _ _ hX => (h hX).liminf_eq.ge,
    fun _ => ⟨_, tendsto_const_nhds, (h tendsto_const_nhds).limsup_eq.le⟩⟩

private theorem moving_convex (n : ℕ) : Convex ℝ (realEpigraph (moving n)) := by
  apply convex_realEpigraph_coe_iff.mpr
  simpa only [Real.dist_eq] using convexOn_dist (z n) convex_univ

private theorem moving_lsc (n : ℕ) : LowerSemicontinuous (moving n) :=
  (EReal.continuous_coe_iff.mpr (continuous_id.sub continuous_const).abs).lowerSemicontinuous

private theorem g_convex : Convex ℝ (realEpigraph g) := by
  apply convex_realEpigraph_coe_iff.mpr
  simpa only [Real.dist_eq, sub_zero] using convexOn_dist (0 : ℝ) convex_univ

theorem moving_graph :
    GraphConverges (fun n => convexSubdiff (moving n)) (convexSubdiff g) :=
  ((epiConverges_iff_graphConverges_convexSubdiff (fun _ => isProperFunction_coe _)
    moving_convex moving_lsc (isProperFunction_coe _) g_convex
    moving_epi.lowerSemicontinuous).mp moving_epi).1

theorem prox_limits {t : ℝ} (ht : 0 < t) {x : ℝ} {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => prox (moving n) t (X n)) atTop (𝓝 (prox g t x)) ∧
    Tendsto (fun n => moreauEnvelope (moving n) t (X n)) atTop (𝓝 (moreauEnvelope g t x)) ∧
    Tendsto (fun n => moving n (prox (moving n) t (X n))) atTop (𝓝 (g (prox g t x))) :=
  moving_epi.tendsto_prox_moreauEnvelope (fun _ => isProperFunction_coe _)
    moving_convex moving_lsc (isProperFunction_coe _) g_convex ht hX

private theorem zero_in_interior : (0 : ℝ) ∈ interior (convexSubdiff g 0) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with v hv
  have hm : ‖v‖ ≤ 1 := by simpa using hv
  refine mem_convexSubdiff_coe_iff.mpr fun y => ?_
  simp only [abs_zero, zero_add, sub_zero, ← Real.norm_eq_abs]
  exact (real_inner_le_norm v y).trans (mul_le_of_le_one_left (norm_nonneg _) hm)

theorem zero_in_ri : (0 : ℝ) ∈ intrinsicInterior ℝ (convexSubdiff g 0) :=
  interior_subset_intrinsicInterior zero_in_interior

theorem partly_smooth : IsPartlySmoothAt g {0} 0 := by
  refine IsPartlySmoothAt.of_affine (T := ⊥) (.of_forall fun _ => by simp)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _) 0 (by simp [nhdsWithin_singleton])
    (by simp [nhdsWithin_singleton]) ?_
  rw [← direction_affineSpan, affineSpan_eq_top_of_nonempty_interior
    ⟨0, interior_mono (subset_convexHull ℝ _) zero_in_interior⟩,
    AffineSubspace.direction_top, Submodule.bot_orthogonal_eq_top]

theorem zero_anchor {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => prox (moving n) t 0) atTop (𝓝 0) ∧
    Tendsto (fun n => moreauEnvelope (moving n) t 0) atTop (𝓝 0) := by
  have hf : IsProperFunction g := isProperFunction_coe _
  have hp : prox g t 0 = 0 := by
    rw [prox_eq_iff hf g_convex moving_epi.lowerSemicontinuous ht, sub_self, smul_zero]
    exact intrinsicInterior_subset zero_in_ri
  have he : moreauEnvelope g t 0 = 0 := by
    rw [moreauEnvelope_eq hf g_convex moving_epi.lowerSemicontinuous ht, hp]
    simp [g, halfSquaredDist]
  obtain ⟨h₁, h₂, -⟩ := prox_limits ht (tendsto_const_nhds (x := 0))
  simpa only [hp, he] using And.intro h₁ h₂

theorem moving_points :
    Tendsto (fun n => (z n, (0 : ℝ))) atTop (𝓝 (0, 0)) ∧
    (∀ n, (0 : ℝ) ∈ convexSubdiff (moving n) (z n)) ∧
    Tendsto (fun n => moving n (z n)) atTop (𝓝 (g 0)) := by
  refine ⟨z_tendsto.prodMk_nhds tendsto_const_nhds, fun n => ?_, ?_⟩
  · apply mem_convexSubdiff_coe_iff.mpr
    simp [abs_nonneg]
  · simp only [moving, g, sub_self]
    exact tendsto_const_nhds

theorem moving_anchor : HasSubdiffValueAnchor moving g := by
  obtain ⟨h, hs, hv⟩ := moving_points
  exact ⟨0, 0, z, fun _ => 0, intrinsicInterior_subset zero_in_ri, hs, h.fst_nhds, h.snd_nhds, hv⟩

theorem never_identified :
    (∀ n, z n ∉ ({0} : Set ℝ)) ∧ ¬ (∀ᶠ n in atTop, z n ∈ ({0} : Set ℝ)) := by
  have hn (n : ℕ) : z n ∉ ({0} : Set ℝ) := by
    rw [mem_singleton_iff]
    unfold z
    positivity
  exact ⟨hn, fun h => h.exists.elim fun n hmem => hn n hmem⟩

theorem fixed_excludes_zero_limit {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) :
    ¬ (∀ᶠ n in atTop, v n ∈ convexSubdiff g (z n)) :=
  fun hs => never_identified.2 (partly_smooth.identifies z_tendsto hv hs zero_in_ri)

end

end Optimlib.Examples.MovingKink

#print axioms Optimlib.epiConverges_iff
#print axioms Optimlib.epiConverges_iff_graphConverges_convexSubdiff
#print axioms Optimlib.EpiConverges.tendsto_prox_moreauEnvelope
#print axioms Optimlib.IsPartlySmoothAt.of_affine
#print axioms Optimlib.IsPartlySmoothAt.identifies
#print axioms Optimlib.HasSubdiffValueAnchor
#print axioms Optimlib.prox_eq_iff
#print axioms Optimlib.moreauEnvelope_eq
#print axioms Optimlib.Examples.MovingKink.z
#print axioms Optimlib.Examples.MovingKink.g
#print axioms Optimlib.Examples.MovingKink.moving
#print axioms Optimlib.Examples.MovingKink.z_tendsto
#print axioms Optimlib.Examples.MovingKink.moving_epi
#print axioms Optimlib.Examples.MovingKink.moving_graph
#print axioms Optimlib.Examples.MovingKink.prox_limits
#print axioms Optimlib.Examples.MovingKink.zero_in_ri
#print axioms Optimlib.Examples.MovingKink.partly_smooth
#print axioms Optimlib.Examples.MovingKink.zero_anchor
#print axioms Optimlib.Examples.MovingKink.moving_points
#print axioms Optimlib.Examples.MovingKink.moving_anchor
#print axioms Optimlib.Examples.MovingKink.never_identified
#print axioms Optimlib.Examples.MovingKink.fixed_excludes_zero_limit
