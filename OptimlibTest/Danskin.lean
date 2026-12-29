import Optimlib

set_option autoImplicit false

open Function Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.Danskin

abbrev Slope := ↥(Icc (-1 : ℝ) 1)

local instance : Nonempty Slope := ⟨⟨1, by norm_num⟩⟩

noncomputable def line (a : Slope) (x : ℝ) := a.val * x

private theorem line_convex (a : Slope) : ConvexOn ℝ univ (line a) :=
  (LinearMap.mul ℝ ℝ a.val).convexOn convex_univ

private theorem line_gradient (a : Slope) (x : ℝ) : HasGradientAt (line a) a.val x := by
  unfold line
  simpa using ((hasDerivAt_id' x).const_mul a.val).hasGradientAt

private theorem line_continuous : Continuous (uncurry line) := by
  unfold uncurry line
  fun_prop

private theorem slope_continuous : Continuous (uncurry (fun (a : Slope) (_ : ℝ) => a.val)) :=
  continuous_subtypeVal.comp continuous_fst

theorem value_abs (x : ℝ) : (⨆ a, line a x) = |x| := by
  have hb := (isCompact_range (line_continuous.uncurry_right x)).bddAbove
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · refine (le_abs_self _).trans ?_
    rw [line, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr a.property)
  rw [abs_eq_max_neg]
  exact max_le (by simpa [line] using le_ciSup hb ⟨1, by norm_num⟩)
    (by simpa [line] using le_ciSup hb ⟨-1, by norm_num⟩)

theorem attained_abs (x : ℝ) : ∃ a : Slope, a.val * x = |x| := by
  rw [← value_abs]
  exact exists_eq_ciSup_of_compact (line_continuous.uncurry_right x)

theorem abs_right (d : ℝ) : HasRightDerivative (fun x : ℝ => |x|) 0 d |d| := by
  obtain ⟨a, _, hm, h⟩ := hasRightDerivative_ciSup_of_compact line_convex line_gradient
    line_continuous slope_continuous 0 d
  obtain ⟨b, hb⟩ := attained_abs d
  have he : ⟪a.val, d⟫ = |d| := by
    rw [Real.inner_apply]
    have hbdd := (isCompact_range (line_continuous.uncurry_right d)).bddAbove
    refine le_antisymm ((le_ciSup hbdd a).trans_eq (value_abs d)) ?_
    rw [← hb, ← Real.inner_apply, ← Real.inner_apply]
    exact hm (show b ∈ {c | line c 0 = ⨆ e, line e 0} by simp [line])
  simpa only [value_abs, he] using h

theorem abs_subdiff : convexSubdiff (fun x : ℝ => ↑|x|) 0 = Icc (-1) 1 := by
  have h := convexSubdiff_ciSup_of_compact line_convex line_gradient line_continuous
    slope_continuous 0
  have he : {a | line a 0 = ⨆ b, line b 0} = univ := by ext; simp [line]
  rw [he, image_univ, Subtype.range_coe, (convex_Icc _ _).convexHull_eq] at h
  simpa only [value_abs] using h

theorem abs_support (d : ℝ) : supportFunction (Icc (-1) 1) d = ↑|d| := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  obtain ⟨_, _, he⟩ := exists_mem_convexSubdiff_coe_eq_support hc 0 d
  have h := hasRightDerivative_support_convexSubdiff hc 0 d
  rw [← he, EReal.toReal_coe] at h
  rw [abs_subdiff] at he
  rw [← he, tendsto_nhds_unique h (abs_right d)]

theorem abs_finite_max : Icc (-1 : ℝ) 1 = convexHull ℝ ({-1, 1} : Set ℝ) := by
  let a : Slope := ⟨-1, by norm_num⟩
  let b : Slope := ⟨1, by norm_num⟩
  have h := convexSubdiff_max (line_convex a) (line_convex b) 0
  have he (x : ℝ) : max (line a x) (line b x) = |x| := by
    simp [line, a, b, abs_eq_max_neg, max_comm]
  simp_rw [he] at h
  rw [abs_subdiff, (hasGradientAt_iff_convexSubdiff_coe_eq_singleton (line_convex a)).mp
    (line_gradient a 0), (hasGradientAt_iff_convexSubdiff_coe_eq_singleton (line_convex b)).mp
    (line_gradient b 0)] at h
  simp only [line, mul_zero, lt_self_iff_false, ite_false, singleton_union] at h
  exact h

theorem abs_unique_gradient : HasGradientAt (fun x : ℝ => |x|) 1 1 := by
  have h := hasGradientAt_ciSup_of_unique line_convex line_gradient line_continuous
    slope_continuous (x := 1) (a := ⟨1, by norm_num⟩) (by
      intro b hb
      apply Subtype.ext
      rw [value_abs] at hb
      simpa [line] using hb)
  simpa only [value_abs] using h

theorem abs_not_differentiable : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  intro hd
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x|) := convexOn_norm convex_univ
  have h := (hasGradientAt_iff_convexSubdiff_coe_eq_singleton hc).mp hd.hasGradientAt
  rw [abs_subdiff] at h
  have hsub := (eq_singleton_iff_unique_mem.mp h).2
  exact neg_ne_self.mpr one_ne_zero ((hsub (-1) (by norm_num)).trans (hsub 1 (by norm_num)).symm)

theorem multiple_maximizers :
    let f := fun (a : Slope) (x : ℝ) => a.val ^ 2 * x ^ 2
    (¬ ∃! a, f a 0 = ⨆ b, f b 0) ∧ HasGradientAt (fun y => ⨆ a, f a y) 0 0 := by
  intro f
  constructor
  · rintro ⟨a, _, ha⟩
    have h := (ha ⟨0, by norm_num⟩ (by simp [f])).trans (ha ⟨1, by norm_num⟩ (by simp [f])).symm
    exact zero_ne_one (congrArg Subtype.val h)
  · let g := fun (a : Slope) (x : ℝ) => a.val ^ 2 * (2 * x)
    have hc (a : Slope) : ConvexOn ℝ univ (f a) :=
      (Even.convexOn_pow even_two).smul (sq_nonneg a.val)
    have hd (a : Slope) (x : ℝ) : HasGradientAt (f a) (g a x) x := by
      simpa [f, g] using (((hasDerivAt_id' x).pow 2).const_mul (a.val ^ 2)).hasGradientAt
    exact hasGradientAt_ciSup_of_active_eq hc hd (by unfold uncurry f; fun_prop)
      (by unfold uncurry g; fun_prop) (by simp [g])

abbrev OpenParam := ↥(Ioo (0 : ℝ) 1)

noncomputable def shift (a : OpenParam) (x : ℝ) := x + a.val

theorem shift_regular :
    (∀ a, ConvexOn ℝ univ (shift a)) ∧ (∀ a x, HasGradientAt (shift a) 1 x) ∧
    Continuous (uncurry shift) ∧ Continuous (uncurry (fun (_ : OpenParam) (_ : ℝ) => (1 : ℝ))) := by
  refine ⟨fun a => (convexOn_id convex_univ).add_const a.val, fun a x => ?_, ?_, continuous_const⟩
  · unfold shift
    simpa using ((hasDerivAt_id' x).add_const a.val).hasGradientAt
  · unfold uncurry shift
    fun_prop

theorem shift_sup (x : ℝ) : (⨆ a, shift a x) = x + 1 := by
  have he : range (fun a => shift a x) = Ioo x (x + 1) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨lt_add_of_pos_right x a.property.1, add_lt_add_right a.property.2 x⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨y - x, sub_pos.mpr h₁, by linarith⟩, add_sub_cancel _ _⟩
  rw [iSup, he, csSup_Ioo (lt_add_one _)]

theorem open_param_failure (x : ℝ) :
    let S := {a | shift a x = ⨆ b, shift b x}
    let D := convexSubdiff (fun y => ↑(⨆ b, shift b y)) x
    S = ∅ ∧ D = {1} ∧ D ≠ convexHull ℝ ((fun _ : OpenParam => (1 : ℝ)) '' S) := by
  intro S D
  have he : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    exact (add_lt_add_right a.property.2 x).ne ((show shift a x = ⨆ b, shift b x from ha).trans
      (shift_sup x))
  have hd : D = {1} := by
    unfold D
    simp_rw [shift_sup]
    apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton
      (show ConvexOn ℝ univ (fun y : ℝ => y + 1) from (convexOn_id convex_univ).add_const 1)).mp
    simpa using ((hasDerivAt_id' x).add_const 1).hasGradientAt
  exact ⟨he, hd, by simp [he, hd]⟩

end Optimlib.Examples.Danskin

#print axioms Optimlib.exists_eq_ciSup_of_compact
#print axioms Optimlib.hasRightDerivative_ciSup_of_compact
#print axioms Optimlib.convexSubdiff_ciSup_of_compact
#print axioms Optimlib.hasGradientAt_ciSup_of_active_eq
#print axioms Optimlib.hasGradientAt_ciSup_of_unique
#print axioms Optimlib.Examples.Danskin.value_abs
#print axioms Optimlib.Examples.Danskin.attained_abs
#print axioms Optimlib.Examples.Danskin.abs_right
#print axioms Optimlib.Examples.Danskin.abs_subdiff
#print axioms Optimlib.Examples.Danskin.abs_support
#print axioms Optimlib.Examples.Danskin.abs_finite_max
#print axioms Optimlib.Examples.Danskin.abs_unique_gradient
#print axioms Optimlib.Examples.Danskin.abs_not_differentiable
#print axioms Optimlib.Examples.Danskin.multiple_maximizers
#print axioms Optimlib.Examples.Danskin.shift_regular
#print axioms Optimlib.Examples.Danskin.shift_sup
#print axioms Optimlib.Examples.Danskin.open_param_failure
