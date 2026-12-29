import Optimlib

set_option autoImplicit false

open Set Filter Topology
open scoped NNReal

namespace Optimlib.Examples.SubdiffInterior

theorem nonfinite (x : ℝ) :
    convexSubdiff (convexIndicator ∅) x = ∅ ∧
      convexSubdiff (fun _ : ℝ => (⊥ : EReal)) x = ∅ := by
  constructor <;> apply convexSubdiff_eq_empty_of_not_finite <;> simp [convexIndicator]

theorem constant_zero (x : ℝ) : convexSubdiff (fun _ : ℝ => (0 : EReal)) x = {0} := by
  have hc : ConvexOn ℝ univ (fun _ : ℝ => (0 : ℝ)) := convexOn_const 0 convex_univ
  have hb := (lipschitzWith_iff_norm_le_convexSubdiff (K := 0) hc).mp (LipschitzWith.const _)
  ext u
  constructor
  · intro hu
    simpa using hb x u hu
  · rintro rfl
    exact mem_convexSubdiff_coe_iff.mpr fun _ => by simp

theorem open_interval (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let f := convexIndicator (Ioo (0 : ℝ) 1)
    (convexSubdiff f x).Nonempty ∧ IsCompact (convexSubdiff f x) ∧
      (∃ C : ℝ, ∀ᶠ z in 𝓝 x, ∀ u ∈ convexSubdiff f z, ‖u‖ ≤ C) := by
  intro f
  have hp : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr ⟨x, hx⟩
  have hc : Convex ℝ (realEpigraph f) := convex_realEpigraph_convexIndicator (convex_Ioo _ _)
  have hi : x ∈ interior (effectiveDomain f) := by simpa [f, isOpen_Ioo.interior_eq]
  exact ⟨convexSubdiff_nonempty_of_mem_intrinsicInterior hp hc (interior_subset_intrinsicInterior hi),
    isCompact_convexSubdiff hp hc hi, eventually_norm_le_convexSubdiff hp hc hi⟩

theorem singleton_unbounded :
    let f := convexIndicator ({0} : Set ℝ)
    (0 : ℝ) ∈ intrinsicInterior ℝ (effectiveDomain f) ∧
      (convexSubdiff f 0).Nonempty ∧ ¬ IsCompact (convexSubdiff f 0) := by
  intro f
  have hi : (0 : ℝ) ∈ intrinsicInterior ℝ (effectiveDomain f) := by
    simp [f, intrinsicInterior_singleton]
  refine ⟨hi, convexSubdiff_nonempty_of_mem_intrinsicInterior
    (isProperFunction_convexIndicator_iff.mpr (singleton_nonempty _))
    (convex_realEpigraph_convexIndicator (convex_singleton _)) hi, ?_⟩
  have he : convexSubdiff f 0 = univ := by
    ext u
    simp [f, mem_convexSubdiff_convexIndicator_iff]
  rw [he]
  exact noncompact_univ ℝ

theorem subspace_continuity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (S : Submodule ℝ H) :
    let f := convexIndicator (S : Set H)
    (convexSubdiff f 0).Nonempty ∧
    ContinuousOn (fun x => (f x).toReal) (intrinsicInterior ℝ (S : Set H)) ∧
    LocallyLipschitzOn (intrinsicInterior ℝ (S : Set H)) (fun x => (f x).toReal) := by
  intro f
  have hp : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr ⟨0, S.zero_mem⟩
  have hc := convex_realEpigraph_convexIndicator S.convex
  have h : affineSpan ℝ (S : Set H) ≤ S.toAffineSubspace := affineSpan_le.mpr (Subset.refl _)
  refine ⟨convexSubdiff_nonempty_of_mem_intrinsicInterior hp hc ?_, ?_, ?_⟩
  · rw [effectiveDomain_convexIndicator]
    exact mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨S.zero_mem,
      mem_of_superset self_mem_nhdsWithin h⟩
  · simpa [f] using continuousOn_toReal_intrinsicInterior hp hc
  · simpa [f] using locallyLipschitzOn_toReal_intrinsicInterior hp hc

theorem sharp_abs (K : ℝ≥0) :
    (∀ x, ∀ u ∈ convexSubdiff (fun y : ℝ => (↑|y| : EReal)) x, ‖u‖ ≤ K) ↔ 1 ≤ K := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  rw [← lipschitzWith_iff_norm_le_convexSubdiff hc]
  constructor
  · intro h
    simpa using h.dist_le_mul 1 0
  · exact fun h => LipschitzWith.id.norm.weaken h

theorem square_unbounded (K : ℝ≥0) :
    ¬ ∀ x, ∀ u ∈ convexSubdiff (fun y : ℝ => (↑(y ^ 2) : EReal)) x, ‖u‖ ≤ K := by
  intro h
  have hu : 2 * ((K : ℝ) + 1) ∈
      convexSubdiff (fun y : ℝ => (↑(y ^ 2) : EReal)) ((K : ℝ) + 1) := by
    rw [mem_convexSubdiff_coe_iff]
    intro y
    rw [Real.inner_apply]
    nlinarith [sq_nonneg (y - (K + 1 : ℝ))]
  have hb := h _ _ hu
  rw [Real.norm_eq_abs] at hb
  linarith [(le_abs_self _).trans hb, K.coe_nonneg]

end Optimlib.Examples.SubdiffInterior

#print axioms Optimlib.realEpigraph_convexIndicator
#print axioms Optimlib.convex_realEpigraph_convexIndicator
#print axioms Optimlib.convex_realEpigraph_iff_on_domain
#print axioms Optimlib.subgradient_of_support_on_domain
#print axioms Optimlib.convex_effectiveDomain
#print axioms Optimlib.mem_convexSubdiff_iff_on_domain
#print axioms Optimlib.locallyLipschitzOn_toReal_intrinsicInterior
#print axioms Optimlib.continuousOn_toReal_intrinsicInterior
#print axioms Optimlib.isProperFunction_coe
#print axioms Optimlib.effectiveDomain_coe
#print axioms Optimlib.convex_realEpigraph_coe_iff
#print axioms Optimlib.mem_convexSubdiff_coe_iff
#print axioms Optimlib.convexSubdiff_eq_empty_of_not_finite
#print axioms Optimlib.convexSubdiff_eq_iInter
#print axioms Optimlib.convex_convexSubdiff
#print axioms Optimlib.isClosed_convexSubdiff
#print axioms Optimlib.convexSubdiff_nonempty_of_mem_intrinsicInterior
#print axioms Optimlib.convexSubdiff_coe_nonempty
#print axioms Optimlib.norm_le_of_mem_convexSubdiff
#print axioms Optimlib.norm_le_of_mem_convexSubdiff_coe
#print axioms Optimlib.eventually_norm_le_convexSubdiff
#print axioms Optimlib.isCompact_convexSubdiff
#print axioms Optimlib.mem_convexSubdiff_of_tendsto
#print axioms Optimlib.lipschitzWith_iff_norm_le_convexSubdiff
#print axioms Optimlib.Examples.SubdiffInterior.nonfinite
#print axioms Optimlib.Examples.SubdiffInterior.constant_zero
#print axioms Optimlib.Examples.SubdiffInterior.open_interval
#print axioms Optimlib.Examples.SubdiffInterior.singleton_unbounded
#print axioms Optimlib.Examples.SubdiffInterior.subspace_continuity
#print axioms Optimlib.Examples.SubdiffInterior.sharp_abs
#print axioms Optimlib.Examples.SubdiffInterior.square_unbounded
