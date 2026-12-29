/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Relative interior, indicator sums and a failed chain rule at a vertical tangent -/

set_option autoImplicit false

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.SubdiffRelative

private theorem ri_Icc {a b : ℝ} (h : a < b) :
    intrinsicInterior ℝ (Icc a b) = Ioo a b := by
  have hspan := (convex_Icc (𝕜 := ℝ) a b).interior_nonempty_iff_affineSpan_eq_top.mp
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr h)
  rw [← interior_Icc]
  refine Subset.antisymm (fun x hx => ?_) interior_subset_intrinsicInterior
  have hn := (mem_intrinsicInterior_iff_nhdsWithin.mp hx).2
  rw [hspan, show (↑(⊤ : AffineSubspace ℝ ℝ) : Set ℝ) = univ from rfl, nhdsWithin_univ] at hn
  exact mem_interior_iff_mem_nhds.mpr hn

/-- Project a rectangle to its first coordinate. Both orders give the open unit interval. -/
theorem rectangle_projection :
    let C := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2
    let L := ContinuousLinearMap.fst ℝ ℝ ℝ
    intrinsicInterior ℝ (L '' C) = L '' intrinsicInterior ℝ C ∧
      L '' intrinsicInterior ℝ C = Ioo 0 1 := by
  intro C L
  have h := intrinsicInterior_image_linear L
    (show Convex ℝ C from (convex_Icc _ _).prod (convex_Icc _ _))
  have hL : L '' C = Icc 0 1 := fst_image_prod _ ⟨0, by norm_num⟩
  exact ⟨h, by rw [← h, hL, ri_Icc zero_lt_one]⟩

/-- Intervals touching only at a common endpoint violate the intersection formula. -/
theorem touching_intervals :
    let C := Icc (-1 : ℝ) 0
    let D := Icc (0 : ℝ) 1
    intrinsicInterior ℝ (C ∩ D) = {0} ∧
      intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D = ∅ := by
  intro C D
  have h : C ∩ D = {0} := by norm_num [C, D, Icc_inter_Icc]
  refine ⟨by rw [h, intrinsicInterior_singleton], ?_⟩
  rw [ri_Icc (show (-1 : ℝ) < 0 by norm_num), ri_Icc zero_lt_one, Ioo_inter_Ioo]
  norm_num

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate axis on which coordinate `i` vanishes. -/
noncomputable def axis (i : Fin 2) : Submodule ℝ Plane := (EuclideanSpace.proj i).ker

private theorem axis_zero_ri (i : Fin 2) :
    (0 : Plane) ∈ intrinsicInterior ℝ (axis i : Set Plane) := by
  have h : affineSpan ℝ (axis i : Set Plane) ≤ (axis i).toAffineSubspace :=
    affineSpan_le.mpr (Subset.refl _)
  exact mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨(axis i).zero_mem,
    mem_of_superset self_mem_nhdsWithin h⟩

/-- Neither axis has an ambient continuity point of the indicator in its domain. -/
theorem axis_indicator_discontinuous (i : Fin 2) :
    ∀ x ∈ effectiveDomain (convexIndicator (axis i : Set Plane)),
      ¬ ContinuousAt (convexIndicator (axis i : Set Plane)) x := by
  intro x hx hc
  have hi : x ∈ interior (axis i : Set Plane) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc.eventually_ne (mem_effectiveDomain.mp hx)] with y hy
    exact (effectiveDomain_convexIndicator (axis i : Set Plane)) ▸ mem_effectiveDomain.mpr hy
  have hall := (axis i).eq_top_of_nonempty_interior ⟨x, hi⟩
  have h : EuclideanSpace.single i 1 ∈ axis i := by rw [hall]; exact Submodule.mem_top
  change (EuclideanSpace.single i (1 : ℝ)) i = 0 at h
  simp [EuclideanSpace.single] at h

/-- A transverse intersection has a relative interior even when it is a singleton. -/
theorem axes_intersection :
    let U := (axis 0 : Set Plane)
    let V := (axis 1 : Set Plane)
    intrinsicInterior ℝ (U ∩ V) = intrinsicInterior ℝ U ∩ intrinsicInterior ℝ V ∧
      intrinsicInterior ℝ (U ∩ V) = {0} := by
  intro U V
  have h : U ∩ V = {0} := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      apply mem_singleton_iff.mpr
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hx
      · exact hy
    · rintro rfl
      exact ⟨(axis 0).zero_mem, (axis 1).zero_mem⟩
  exact ⟨intrinsicInterior_inter (axis 0).convex (axis 1).convex
    ⟨0, axis_zero_ri 0, axis_zero_ri 1⟩, by rw [h, intrinsicInterior_singleton]⟩

private theorem indicator_convex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} (h : Convex ℝ C) : Convex ℝ (realEpigraph (convexIndicator C)) := by
  have he : realEpigraph (convexIndicator C) = C ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    by_cases hx : x ∈ C <;> simp [mem_realEpigraph, hx]
  rw [he]
  exact h.prod (convex_Ici _)

/-- Relative interior gives the exact split despite the two discontinuities. -/
theorem axis_indicator_split :
    let f := convexIndicator (axis 0 : Set Plane)
    let g := convexIndicator (axis 1 : Set Plane)
    convexSubdiff (f + g) 0 = convexSubdiff f 0 + convexSubdiff g 0 := by
  dsimp only
  exact convexSubdiff_add_of_ri
    (isProperFunction_convexIndicator_iff.mpr ⟨0, (axis 0).zero_mem⟩)
    (isProperFunction_convexIndicator_iff.mpr ⟨0, (axis 1).zero_mem⟩)
    (indicator_convex (axis 0).convex) (indicator_convex (axis 1).convex)
    (by simp) (by simp) ⟨0, by simpa using axis_zero_ri 0, by simpa using axis_zero_ri 1⟩

/-- The map `x ↦ -2x` used to check the sign of the adjoint. -/
noncomputable def scale : ℝ →L[ℝ] ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- The unit-slope objective, finite on the whole real line. -/
noncomputable def value (x : ℝ) : EReal := ↑x

private theorem value_proper : IsProperFunction value :=
  ⟨fun x => EReal.coe_ne_bot x, 0, EReal.coe_ne_top _⟩

private theorem value_convex : Convex ℝ (realEpigraph value) := by
  simpa [realEpigraph, value] using (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph

private theorem value_ri (x : ℝ) : x ∈ intrinsicInterior ℝ (effectiveDomain value) := by
  apply interior_subset_intrinsicInterior
  simp [effectiveDomain, value]

private theorem value_adjoint (x : ℝ) : scale.adjoint '' convexSubdiff value x = {-2} := by
  have hs : convexSubdiff value x = {1} := by
    ext u
    change u ∈ convexSubdiff (fun y : ℝ => (↑(id y) : EReal)) x ↔ _
    rw [mem_convexSubdiff_coe_iff (f := id), mem_singleton_iff]
    simp only [id_eq, Real.inner_apply]
    constructor
    · intro h
      linarith [h (x + 1), h (x - 1)]
    · rintro rfl y
      simp
  have ha : scale.adjoint 1 = -2 := by
    simp [scale]
  rw [hs, image_singleton, ha]

/-- Pulling back the unit slope along `x ↦ -2x` reverses its sign and doubles its size. -/
theorem negative_scale_slope (x : ℝ) :
    convexSubdiff (value ∘ scale) x = {-2} := by
  rw [convexSubdiff_comp_linear_of_ri scale value_proper value_convex
    (EReal.coe_ne_top _) ⟨0, value_ri _⟩, value_adjoint]

/-- The combined rule applies at the *endpoint* of a nonclosed domain. Its qualification
point is `1/2`, not the evaluation point `0`. -/
theorem half_open_sum_chain :
    convexSubdiff (convexIndicator (Ico 0 1) + value ∘ scale) 0 = Iic (-2) := by
  have h₀ : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hri : (1 / 2 : ℝ) ∈ intrinsicInterior ℝ (Ico 0 1) := by
    apply interior_subset_intrinsicInterior
    norm_num [interior_Ico]
  have hs : convexSubdiff (convexIndicator (Ico (0 : ℝ) 1)) 0 = Iic 0 := by
    ext u
    rw [mem_convexSubdiff_convexIndicator_iff, and_iff_right h₀, mem_Iic]
    simp only [sub_zero, Real.inner_apply]
    constructor
    · intro h
      linarith [h (1 / 2) (by norm_num)]
    · exact fun hu y hy => mul_nonpos_of_nonpos_of_nonneg hu hy.1
  rw [convexSubdiff_add_comp_of_ri scale (isProperFunction_convexIndicator_iff.mpr ⟨0, h₀⟩)
    value_proper (indicator_convex (convex_Ico _ _)) value_convex (by simp)
    (EReal.coe_ne_top _) ⟨1 / 2, by simpa using hri, value_ri _⟩, hs, value_adjoint, add_singleton]
  ext u
  simp only [mem_image, mem_Iic]
  constructor
  · rintro ⟨v, hv, rfl⟩
    linarith
  · intro hu
    exact ⟨u + 2, by linarith, by ring⟩

/-- Negative square root extended by infinity on the strictly negative half-line. -/
noncomputable def negRoot (x : ℝ) : EReal := if 0 ≤ x then ↑(-Real.sqrt x) else ⊤

private theorem negRoot_convex : Convex ℝ (realEpigraph negRoot) := by
  have hc : ConcaveOn ℝ (Ici 0) Real.sqrt := by
    refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
    have hs : ConvexOn ℝ univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow even_two
    have h := hs.2 (mem_univ (Real.sqrt x)) (mem_univ (Real.sqrt y)) ha hb hab
    dsimp only at h
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
    exact Real.le_sqrt_of_sq_le h
  have he : realEpigraph negRoot = {p : ℝ × ℝ | p.1 ∈ Ici 0 ∧ -Real.sqrt p.1 ≤ p.2} := by
    ext ⟨x, t⟩
    by_cases hx : 0 ≤ x <;> simp [mem_realEpigraph, negRoot, hx, -EReal.coe_neg]
  rw [he]
  exact hc.neg.convex_epigraph

/-- A supporting slope would satisfy `u t ≤ -1` for all positive `t`, even as `t → 0`. -/
theorem negRoot_no_slope : convexSubdiff negRoot 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  have hlim : Tendsto (fun t : ℝ => u * t) (𝓝[>] 0) (𝓝 (u * 0)) :=
    continuous_const.mul continuous_id |>.continuousWithinAt
  have h : u * 0 ≤ -1 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    have h := hu.2.2 (t ^ 2)
    rw [show negRoot 0 = 0 by simp [negRoot], zero_add, sub_zero, Real.inner_apply,
      negRoot, ite_eq_left (sq_nonneg _), Real.sqrt_sq ht₀.le, EReal.coe_le_coe_iff] at h
    apply le_of_mul_le_mul_right _ ht₀
    linarith
  norm_num at h

/-- The zero map meets the effective domain only at its endpoint. The composition has
zero as a subgradient there, whereas the adjoint image of the original subdifferential is empty. -/
theorem zero_map_chain_failure :
    let L : ℝ →L[ℝ] ℝ := 0
    IsProperFunction negRoot ∧ Convex ℝ (realEpigraph negRoot) ∧
    L 0 ∈ effectiveDomain negRoot ∧
    (¬ ∃ a, L a ∈ intrinsicInterior ℝ (effectiveDomain negRoot)) ∧
    0 ∈ convexSubdiff (negRoot ∘ L) 0 ∧ L.adjoint '' convexSubdiff negRoot (L 0) = ∅ := by
  intro L
  have hd : effectiveDomain negRoot = Ici 0 := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [mem_effectiveDomain, negRoot, hx, -EReal.coe_neg]
  have h₀ : L 0 ∈ effectiveDomain negRoot := by simp [hd, L]
  refine ⟨⟨fun x => ?_, L 0, h₀⟩, negRoot_convex, h₀, ?_, ?_, ?_⟩
  · unfold negRoot
    split <;> simp [-EReal.coe_neg]
  · rintro ⟨a, ha⟩
    have hri : (0 : ℝ) ∈ intrinsicInterior ℝ (Ici 0) := by simpa [L, hd] using ha
    obtain ⟨z, hz, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hri
      (show (1 : ℝ) ∈ Ici 0 by simp)
    obtain ⟨r, s, hr, hs, _, he⟩ := hseg
    rw [smul_eq_mul, smul_eq_mul, mul_one] at he
    exact (add_pos_of_pos_of_nonneg hr (mul_nonneg hs.le hz)).ne' he
  · simp [mem_convexSubdiff, L, negRoot]
  · rw [map_zero L, negRoot_no_slope, image_empty]

end Optimlib.Examples.SubdiffRelative

#print axioms Optimlib.mem_intrinsicInterior_iff_nhdsWithin
#print axioms Optimlib.exists_openSegment_of_mem_intrinsicInterior
#print axioms Optimlib.intrinsicInterior_image_linear
#print axioms Optimlib.intrinsicInterior_inter
#print axioms Optimlib.convexSubdiff_add_comp_of_ri
#print axioms Optimlib.convexSubdiff_add_of_ri
#print axioms Optimlib.convexSubdiff_comp_linear_of_ri
#print axioms Optimlib.Examples.SubdiffRelative.ri_Icc
#print axioms Optimlib.Examples.SubdiffRelative.rectangle_projection
#print axioms Optimlib.Examples.SubdiffRelative.touching_intervals
#print axioms Optimlib.Examples.SubdiffRelative.axis
#print axioms Optimlib.Examples.SubdiffRelative.axis_zero_ri
#print axioms Optimlib.Examples.SubdiffRelative.axis_indicator_discontinuous
#print axioms Optimlib.Examples.SubdiffRelative.axes_intersection
#print axioms Optimlib.Examples.SubdiffRelative.indicator_convex
#print axioms Optimlib.Examples.SubdiffRelative.axis_indicator_split
#print axioms Optimlib.Examples.SubdiffRelative.scale
#print axioms Optimlib.Examples.SubdiffRelative.value
#print axioms Optimlib.Examples.SubdiffRelative.value_proper
#print axioms Optimlib.Examples.SubdiffRelative.value_convex
#print axioms Optimlib.Examples.SubdiffRelative.value_ri
#print axioms Optimlib.Examples.SubdiffRelative.value_adjoint
#print axioms Optimlib.Examples.SubdiffRelative.negative_scale_slope
#print axioms Optimlib.Examples.SubdiffRelative.half_open_sum_chain
#print axioms Optimlib.Examples.SubdiffRelative.negRoot
#print axioms Optimlib.Examples.SubdiffRelative.negRoot_convex
#print axioms Optimlib.Examples.SubdiffRelative.negRoot_no_slope
#print axioms Optimlib.Examples.SubdiffRelative.zero_map_chain_failure
