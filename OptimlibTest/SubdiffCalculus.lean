/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Strictness of the limiting sum rule and failure without qualification -/

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace Pointwise

namespace Optimlib.Examples.SubdiffCalculus

noncomputable def up (x : ℝ) : EReal := ↑|x|
noncomputable def down (x : ℝ) : EReal := ↑(-|x|)

/-- A horizontal normal to the epigraph of `|x|` at the origin must vanish. -/
theorem corner_qualification : horizonSubdiff up 0 ∩ -horizonSubdiff down 0 = {0} := by
  have hc : Convex ℝ (realEpigraph up) := by
    simpa only [up, realEpigraph, mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
      using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · rintro v ⟨⟨_, _, hv⟩, _⟩
    have h := (mem_limitingNormalConeAt_iff_of_convex (convex_lpEpigraph hc) |>.mp hv).2
      (WithLp.toLp 2 (v, |v|)) (mem_lpEpigraph.mpr le_rfl)
    rw [WithLp.prod_inner_apply] at h
    change ⟪v, v - 0⟫ + ⟪(0 : ℝ), |v| - (up 0).toReal⟫ ≤ 0 at h
    simpa only [mem_singleton_iff, sub_zero, inner_zero_left, add_zero, real_inner_self_nonpos]
      using h
  · have hz (f : ℝ → EReal) (h : f 0 = 0) : 0 ∈ horizonSubdiff f 0 := by
      rw [mem_horizonSubdiff_iff, h]
      refine ⟨EReal.zero_ne_top, EReal.zero_ne_bot, regularNormalConeAt_subset_limitingNormalConeAt
        _ _ (zero_mem_regularNormalConeAt_iff.mpr ?_)⟩
      simp [h]
    rw [mem_inter_iff, Set.mem_neg, neg_zero]
    exact ⟨hz up (by simp [up]), hz down (by simp [down])⟩

/-- Both functions have limiting slope `1`, for the downward corner by approach from the left. -/
theorem two_mem_sum : 2 ∈ limitingSubdiff up 0 + limitingSubdiff down 0 := by
  have hu : 1 ∈ regularSubdiff up 0 := by
    refine mem_regularSubdiff_iff_eventually.mpr
      ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun ε hε => .of_forall fun y => ?_⟩
    rw [up, up, ← EReal.coe_add, EReal.coe_le_coe_iff, abs_zero, Real.inner_apply]
    linarith [le_abs_self y, mul_nonneg hε.le (norm_nonneg (y - 0))]
  refine mem_add.mpr ⟨1, regularSubdiff_subset_limitingSubdiff _ _ hu, 1, ?_, by norm_num⟩
  have ht : Tendsto id (𝓝[<] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hc : Continuous down := continuous_coe_real_ereal.comp continuous_id.abs.neg
  refine mem_limitingSubdiff_of_tendsto (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht
    ((hc.tendsto _).comp ht) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine regularSubdiff_subset_limitingSubdiff _ _ (mem_regularSubdiff_iff_eventually.mpr
    ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun ε hε => ?_⟩)
  filter_upwards [Iio_mem_nhds (show x < 0 from hx)] with y hy
  rw [id_eq, down, down, ← EReal.coe_add, EReal.coe_le_coe_iff, abs_of_neg hx,
    abs_of_neg hy, Real.inner_apply]
  linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- The sum is identically zero, hence has only the zero limiting subgradient. -/
theorem corner_sum_zero : limitingSubdiff (up + down) 0 = {0} := by
  have he : up + down = convexIndicator (univ : Set ℝ) := by
    funext x
    rw [Pi.add_apply, up, down, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
      convexIndicator_of_mem (mem_univ x)]
  rw [he, limitingSubdiff_convexIndicator, limitingNormalConeAt_of_mem_interior (by simp)]

/-- The qualified rule can be strict: the separate limiting slopes need not occur together. -/
theorem corner_sum_strict : limitingSubdiff (up + down) 0 ⊂
    limitingSubdiff up 0 + limitingSubdiff down 0 := by
  have hu : IsProperFunction up := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hd : IsProperFunction down := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hcu : Continuous up := continuous_coe_real_ereal.comp continuous_id.abs
  have hcd : Continuous down := continuous_coe_real_ereal.comp continuous_id.abs.neg
  have h := limitingSubdiff_add_subset hu hd hcu.lowerSemicontinuous hcd.lowerSemicontinuous
    (EReal.coe_ne_top _) (EReal.coe_ne_top _) corner_qualification
  exact (ssubset_iff_of_subset h).mpr ⟨2, two_mem_sum, by norm_num [corner_sum_zero]⟩

/-! ## A closed convex epigraph and its tangent axis -/

private abbrev Plane := WithLp 2 (ℝ × ℝ)

def bowl : Set Plane := {p | p.fst ^ 2 ≤ p.snd}
def axis : Set Plane := {p | p.snd = 0}

/-- A normal to the quadratic epigraph cannot have a positive horizontal component:
test it at `(t,t²)` and let `t` decrease to zero. -/
theorem bowl_normal_fst {u : Plane} (hu : u ∈ limitingNormalConeAt bowl 0) : u.fst ≤ 0 := by
  have hc : Convex ℝ bowl := by
    have he : bowl = lpEpigraph (fun x : ℝ => ↑(x ^ 2 : ℝ)) := by
      ext p
      exact EReal.coe_le_coe_iff.symm
    rw [he]
    apply convex_lpEpigraph
    simpa only [realEpigraph, mem_univ, true_and, EReal.coe_le_coe_iff]
      using (Even.convexOn_pow (𝕜 := ℝ) even_two).convex_epigraph
  obtain ⟨t, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hlim : Tendsto (fun n => u.fst + u.snd * t n) atTop (𝓝 u.fst) := by
    simpa using (ht.const_mul u.snd).const_add u.fst
  refine le_of_tendsto hlim (.of_forall fun n => ?_)
  have h := (mem_limitingNormalConeAt_iff_of_convex hc |>.mp hu).2
    (WithLp.toLp 2 (t n, t n ^ 2)) (by simp [bowl])
  rw [sub_zero, WithLp.prod_inner_apply] at h
  change ⟪u.fst, t n⟫ + ⟪u.snd, t n ^ 2⟫ ≤ 0 at h
  rw [Real.inner_apply, Real.inner_apply] at h
  exact le_of_mul_le_mul_right (by linarith) (hp n)

/-- The intersection is a singleton, so `(1,0)` is a normal. It cannot split into
normals of the factors even though both sets are closed. -/
theorem tangent_axis_failure :
    IsClosed bowl ∧ IsClosed axis ∧
    limitingNormalConeAt bowl 0 ∩ -limitingNormalConeAt axis 0 ≠ {0} ∧
    ¬ limitingNormalConeAt (bowl ∩ axis) 0 ⊆
      limitingNormalConeAt bowl 0 + limitingNormalConeAt axis 0 := by
  have hb : IsClosed bowl := isClosed_le ((WithLp.continuous_fst 2 ℝ ℝ).pow 2)
    (WithLp.continuous_snd 2 ℝ ℝ)
  have ha : IsClosed axis := isClosed_eq (WithLp.continuous_snd 2 ℝ ℝ) continuous_const
  have hx : (0 : Plane) ∈ bowl ∩ axis := ⟨by simp [bowl], rfl⟩
  have hc : Convex ℝ axis := by
    intro u hu w hw a b _ _ _
    change a • u.snd + b • w.snd = (0 : ℝ)
    rw [show u.snd = 0 from hu, show w.snd = 0 from hw, smul_zero, smul_zero, zero_add]
  have he : WithLp.toLp 2 (1, (0 : ℝ)) ∈ limitingNormalConeAt (bowl ∩ axis) 0 := by
    refine regularNormalConeAt_subset_limitingNormalConeAt _ _
      (mem_regularNormalConeAt_of_inner_nonpos hx fun p hp => ?_)
    have hp₁ : p.fst = 0 := (sq_nonpos_iff _).mp ((show p.fst ^ 2 ≤ p.snd from hp.1).trans_eq hp.2)
    rw [sub_zero, WithLp.prod_inner_apply]
    change ⟪(1 : ℝ), p.fst⟫ + ⟪(0 : ℝ), p.snd⟫ ≤ 0
    simp [hp₁]
  suffices h : ¬ limitingNormalConeAt (bowl ∩ axis) 0 ⊆
      limitingNormalConeAt bowl 0 + limitingNormalConeAt axis 0 from
    ⟨hb, ha, fun hq => h (limitingNormalConeAt_inter_subset (hb.isLocallyClosed.isLocallyClosedAt hx.1)
      (ha.isLocallyClosed.isLocallyClosedAt hx.2) hq), h⟩
  intro h
  obtain ⟨u, hu, w, hw, hsum⟩ := mem_add.mp (h he)
  have hle := (mem_limitingNormalConeAt_iff_of_convex hc |>.mp hw).2
    (WithLp.toLp 2 (1, (0 : ℝ))) rfl
  rw [sub_zero, WithLp.prod_inner_apply] at hle
  change ⟪w.fst, (1 : ℝ)⟫ + ⟪w.snd, (0 : ℝ)⟫ ≤ 0 at hle
  rw [Real.inner_apply, inner_zero_right] at hle
  have hs : u.fst + w.fst = 1 := congrArg WithLp.fst hsum
  linarith [bowl_normal_fst hu]

/-- The same example violates the sum rule for proper lower semicontinuous indicators
when the horizon qualification is omitted. -/
theorem indicator_failure :
    let f := convexIndicator bowl
    let g := convexIndicator axis
    IsProperFunction f ∧ IsProperFunction g ∧ LowerSemicontinuous f ∧ LowerSemicontinuous g ∧
    (0 : Plane) ∈ effectiveDomain f ∩ effectiveDomain g ∧
    horizonSubdiff f 0 ∩ -horizonSubdiff g 0 ≠ {0} ∧
    ¬ limitingSubdiff (f + g) 0 ⊆ limitingSubdiff f 0 + limitingSubdiff g 0 := by
  intro f g
  obtain ⟨hb, ha, hq, hn⟩ := tangent_axis_failure
  have hl (S : Set Plane) (hS : IsClosed S) : LowerSemicontinuous (convexIndicator S) := by
    have he : realEpigraph (convexIndicator S) = S ×ˢ Ici (0 : ℝ) := by
      ext p
      by_cases hp : p.1 ∈ S <;> simp [mem_realEpigraph, hp]
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact hS.prod isClosed_Ici
  have hx : (0 : Plane) ∈ bowl ∩ axis := ⟨by simp [bowl], rfl⟩
  have he : f + g = convexIndicator (bowl ∩ axis) := by
    funext p
    by_cases hp : p ∈ bowl <;> by_cases hp' : p ∈ axis <;> simp [f, g, hp, hp']
  refine ⟨isProperFunction_convexIndicator_iff.mpr ⟨0, hx.1⟩,
    isProperFunction_convexIndicator_iff.mpr ⟨0, hx.2⟩, hl _ hb, hl _ ha, ?_, ?_, ?_⟩
  · simpa only [f, g, effectiveDomain_convexIndicator] using hx
  · simpa only [f, g, horizonSubdiff_convexIndicator] using hq
  · rw [he]
    simpa only [f, g, limitingSubdiff_convexIndicator] using hn

end Optimlib.Examples.SubdiffCalculus

#print axioms Optimlib.limitingNormalConeAt_inter_subset
#print axioms Optimlib.limitingSubdiff_add_subset
#print axioms Optimlib.Examples.SubdiffCalculus.up
#print axioms Optimlib.Examples.SubdiffCalculus.down
#print axioms Optimlib.Examples.SubdiffCalculus.corner_qualification
#print axioms Optimlib.Examples.SubdiffCalculus.two_mem_sum
#print axioms Optimlib.Examples.SubdiffCalculus.corner_sum_zero
#print axioms Optimlib.Examples.SubdiffCalculus.corner_sum_strict
#print axioms Optimlib.Examples.SubdiffCalculus.bowl
#print axioms Optimlib.Examples.SubdiffCalculus.axis
#print axioms Optimlib.Examples.SubdiffCalculus.bowl_normal_fst
#print axioms Optimlib.Examples.SubdiffCalculus.tangent_axis_failure
#print axioms Optimlib.Examples.SubdiffCalculus.indicator_failure
