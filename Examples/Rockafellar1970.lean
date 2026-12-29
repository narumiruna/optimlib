/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Distance to the unit interval

An application of R. T. Rockafellar, *Convex Analysis* (1970), §§9, 16, 19 and 24.
For `h = |·| □ δ[-1,1]`, the recession test gives an exact split. The same
model illustrates conjugacy, polyhedrality and maximal cyclic monotonicity.
-/

set_option autoImplicit false

open scoped Pointwise

namespace Optimlib.Examples.Rockafellar1970

/-- Cost of the displacement from the interval. -/
noncomputable def f : ℝ → EReal := fun x => ↑|x|

/-- Cost of selecting the point in the interval. -/
noncomputable def g : ℝ → EReal := convexIndicator (Set.Icc (-1) 1)

/-- Infimum of the displacement cost over feasible points. -/
noncomputable def h : ℝ → EReal := infimalConvolution f g

/-- The displacement cost is finite everywhere. -/
theorem proper_f : IsProperFunction f :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- Zero belongs to the indicator domain. -/
theorem proper_g : IsProperFunction g :=
  isProperFunction_convexIndicator_iff.mpr ⟨0, by norm_num⟩

/-- The support of the conjugate domain is the absolute value itself. -/
theorem recession_f (d : ℝ) : recessionFunction f d = ↑|d| := by
  have hp : IsPolyhedralSet (realEpigraph f) := isPolyhedralFunction_abs
  rw [recessionFunction_eq_supportFunction proper_f hp.convex
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hp.isClosed),
    show fenchelConjugate f = g from fenchelConjugate_abs, g,
    effectiveDomain_convexIndicator, ← fenchelConjugate_convexIndicator,
    fenchelConjugate_convexIndicator_Icc_neg_one_one]

/-- No nonzero ray fits in the interval: the indicator grows to `⊤`. -/
theorem recession_g (d : ℝ) (hd : d ≠ 0) : recessionFunction g d = ⊤ := by
  have hp : IsPolyhedralSet (realEpigraph g) := isPolyhedralFunction_convexIndicator_Icc_neg_one_one
  rw [recessionFunction_eq_supportFunction proper_g hp.convex
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hp.isClosed), g,
    fenchelConjugate_convexIndicator_Icc_neg_one_one]
  by_contra hfin
  obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hfin)
  apply hr.not_ge
  unfold supportFunction
  refine le_iSup₂_of_le (r / d) (show r / d ∈ effectiveDomain f from EReal.coe_ne_top _) ?_
  rw [Real.inner_apply, mul_div_cancel₀ _ hd]

/-- Opposite directions give strictly positive combined growth. -/
theorem opposite_growth (d : ℝ) (hd : d ≠ 0) :
    0 < recessionFunction f d + recessionFunction g (-d) := by
  rw [recession_f, recession_g (-d) (neg_ne_zero.mpr hd), EReal.coe_add_top]
  exact EReal.zero_ne_top.lt_top

/-- The epigraph sum is exact. Each total has a closest point in the interval. -/
theorem exact_split :
    IsProperFunction h ∧ realEpigraph h = realEpigraph f + realEpigraph g ∧
    ∀ x, ∃ z ∈ Set.Icc (-1 : ℝ) 1, h x = ↑|x - z| := by
  have hf : IsPolyhedralSet (realEpigraph f) := isPolyhedralFunction_abs
  have hg : IsPolyhedralSet (realEpigraph g) := isPolyhedralFunction_convexIndicator_Icc_neg_one_one
  obtain ⟨hp, _, _, he, hsplit⟩ := infimalConvolution_of_recessionFunction proper_f proper_g
    hf.convex hg.convex (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hf.isClosed)
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hg.isClosed) opposite_growth
  refine ⟨hp, he, fun x => ?_⟩
  have hx : x ∈ effectiveDomain (infimalConvolution f g) := by
    rw [effectiveDomain_infimalConvolution proper_f proper_g, g, effectiveDomain_convexIndicator]
    exact Set.mem_add.mpr ⟨x, EReal.coe_ne_top _, 0, by norm_num, add_zero _⟩
  obtain ⟨y, hy⟩ := hsplit x hx
  have hne : f y + g (x - y) ≠ ⊤ := by rw [← hy]; exact hx
  have hz : x - y ∈ effectiveDomain g :=
    ((EReal.add_ne_top_iff_ne_top₂ (proper_f.ne_bot y) (proper_g.ne_bot _)).mp hne).2
  rw [g, effectiveDomain_convexIndicator] at hz
  refine ⟨x - y, hz, ?_⟩
  rw [h, hy, g, convexIndicator_of_mem hz, add_zero, sub_sub_cancel]
  rfl

/-- The nearest point can be chosen as `x` inside the interval or the closer endpoint outside. -/
theorem h_eq (x : ℝ) : h x = ↑(max 0 (|x| - 1)) := by
  have hub (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : h x ≤ ↑|x - z| := by
    have hu := infimalConvolution_le_add f g (x - z) z
    rw [sub_add_cancel, g, convexIndicator_of_mem hz, add_zero] at hu
    exact hu
  apply le_antisymm
  · by_cases hx : |x| ≤ 1
    · rw [max_eq_left (sub_nonpos.mpr hx)]
      simpa only [sub_self, abs_zero] using hub x (abs_le.mp hx)
    rw [max_eq_right (sub_nonneg.mpr (not_le.mp hx).le)]
    rcases lt_abs.mp (not_le.mp hx) with hpos | hneg
    · rw [abs_of_pos (zero_lt_one.trans hpos)]
      simpa only [abs_of_pos (sub_pos.mpr hpos)] using hub 1 (by norm_num)
    · rw [abs_of_neg (by linarith : x < 0)]
      refine (hub (-1) (by norm_num)).trans (EReal.coe_le_coe ?_)
      rw [abs_of_neg (by linarith : x - -1 < 0)]
      linarith
  · obtain ⟨z, hz, he⟩ := exact_split.2.2 x
    rw [he, EReal.coe_le_coe_iff]
    exact max_le (abs_nonneg _) ((sub_le_sub_left (abs_le.mpr hz) _).trans
      (abs_sub_abs_le_abs_sub x z))

/-- The split `2 + 1` attains the value two at three. -/
theorem h_three : h (2 + 1) = f 2 + g 1 ∧ h 3 = (↑(2 : ℝ) : EReal) := by
  norm_num [h_eq, f, g, convexIndicator]

/-- Conjugation exchanges the two terms and replaces infimal convolution by addition. -/
theorem h_conjugate (u : ℝ) :
    fenchelConjugate h u = ↑|u| + convexIndicator (Set.Icc (-1) 1) u := by
  rw [h, fenchelConjugate_infimalConvolution proper_f proper_g,
    show fenchelConjugate f = g from fenchelConjugate_abs,
    show fenchelConjugate g = f from fenchelConjugate_convexIndicator_Icc_neg_one_one,
    Pi.add_apply, add_comm]
  rfl

/-- At the right endpoint, Fenchel–Young equality singles out the slopes in `[0,1]`. -/
theorem h_subdiff_one : convexSubdiff h 1 = Set.Icc 0 1 := by
  ext u
  rw [← fenchelYoung_eq_iff exact_split.1, show h 1 = 0 by norm_num [h_eq], zero_add,
    h_conjugate, Real.inner_apply, mul_one]
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · rw [convexIndicator_of_mem hu, add_zero, EReal.coe_eq_coe_iff, eq_comm, abs_eq_self,
      Set.mem_Icc, and_iff_left hu.2]
  · have hu' : u ∉ Set.Icc (0 : ℝ) 1 := fun hx => hu (Set.Icc_subset_Icc_left (by norm_num) hx)
    simp only [convexIndicator_of_notMem hu, EReal.coe_add_top, EReal.coe_ne_top, hu']

/-- The exact epigraph sum is a linear image of a product of polyhedra. -/
theorem h_polyhedral : IsPolyhedralFunction h := by
  let L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
  have hf : IsPolyhedralSet (realEpigraph f) := isPolyhedralFunction_abs
  have hg : IsPolyhedralSet (realEpigraph g) := isPolyhedralFunction_convexIndicator_Icc_neg_one_one
  rw [IsPolyhedralFunction, exact_split.2.1, ← Set.add_image_prod]
  exact (hf.prod hg).image L

/-- Polyhedrality gives a finite union of polyhedra for the slope graph. -/
theorem h_subdiff_graph : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff h)) :=
  h_polyhedral.convexSubdiff_graph exact_split.1

/-- The complete subdifferential graph, not just its slice at one, is maximal. -/
theorem h_maximal : IsMaximalCyclicallyMonotoneGraph (convexSubdiff h) :=
  isMaximalCyclicallyMonotoneGraph_convexSubdiff exact_split.1
    (IsPolyhedralSet.convex h_polyhedral) (IsPolyhedralSet.isClosed h_polyhedral)

end Optimlib.Examples.Rockafellar1970

#print axioms Optimlib.Examples.Rockafellar1970.f
#print axioms Optimlib.Examples.Rockafellar1970.g
#print axioms Optimlib.Examples.Rockafellar1970.h
#print axioms Optimlib.Examples.Rockafellar1970.proper_f
#print axioms Optimlib.Examples.Rockafellar1970.proper_g
#print axioms Optimlib.Examples.Rockafellar1970.recession_f
#print axioms Optimlib.Examples.Rockafellar1970.recession_g
#print axioms Optimlib.Examples.Rockafellar1970.opposite_growth
#print axioms Optimlib.Examples.Rockafellar1970.exact_split
#print axioms Optimlib.Examples.Rockafellar1970.h_eq
#print axioms Optimlib.Examples.Rockafellar1970.h_three
#print axioms Optimlib.Examples.Rockafellar1970.h_conjugate
#print axioms Optimlib.Examples.Rockafellar1970.h_subdiff_one
#print axioms Optimlib.Examples.Rockafellar1970.h_polyhedral
#print axioms Optimlib.Examples.Rockafellar1970.h_subdiff_graph
#print axioms Optimlib.Examples.Rockafellar1970.h_maximal
