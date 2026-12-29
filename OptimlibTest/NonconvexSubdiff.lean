/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! Tests of regular, limiting and horizon subgradients, including a downward corner. -/

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.NonconvexSubdiff

/-- The minimum of the two lines with slopes `1` and `-1`. -/
noncomputable def negAbs (x : ℝ) : EReal := ((-|x| : ℝ) : EReal)

/-- At a contact point, a regular subgradient must coincide with the upper line's slope. -/
theorem slope_of_upper_line {x v c : ℝ} (hc : ∀ y : ℝ, -|y| ≤ c * y) (hx : -|x| = c * x)
    (hv : v ∈ regularSubdiff negAbs x) : v = c := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |v - c| / 2
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((mem_regularSubdiff_iff_eventually.mp hv).2.2 ε (half_pos hp))
  have ht (d : ℝ) (hd : |d| < r) : v * d - ε * |d| ≤ c * d := by
    have h' := h (y := x + d) (by rwa [Real.dist_eq, add_sub_cancel_left])
    simp only [negAbs, Real.inner_apply, add_sub_cancel_left, Real.norm_eq_abs,
      ← EReal.coe_add, EReal.coe_le_coe_iff, hx] at h'
    linarith [hc (x + d)]
  obtain ⟨d, hd, hdr⟩ := exists_between hr
  have hpos := ht d (by rwa [abs_of_pos hd])
  have hneg := ht (-d) (by rwa [abs_neg, abs_of_pos hd])
  rw [abs_of_pos hd] at hpos
  rw [abs_neg, abs_of_pos hd] at hneg
  apply (half_lt_self hp).not_ge
  change |v - c| ≤ ε
  exact abs_le.mpr ⟨le_of_mul_le_mul_right (by linarith) hd,
    le_of_mul_le_mul_right (by linarith) hd⟩

theorem slope_right {x v : ℝ} (hx : 0 ≤ x) (h : v ∈ regularSubdiff negAbs x) : v = -1 :=
  slope_of_upper_line (fun y => by simpa using neg_le_neg (le_abs_self y))
    (by rw [abs_of_nonneg hx, neg_one_mul]) h

theorem slope_left {x v : ℝ} (hx : x ≤ 0) (h : v ∈ regularSubdiff negAbs x) : v = 1 :=
  slope_of_upper_line (fun y => by simpa using neg_le_neg (neg_le_abs y))
    (by rw [abs_of_nonpos hx, neg_neg, one_mul]) h

/-- Both upper lines touch at zero, so no slope satisfies the regular lower estimate. -/
theorem negAbs_regular_zero : regularSubdiff negAbs 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun v h => ?_
  linarith [slope_left le_rfl h, slope_right le_rfl h]

theorem negAbs_regular_right {x : ℝ} (hx : 0 < x) : regularSubdiff negAbs x = {-1} := by
  ext v
  refine ⟨slope_right hx.le, ?_⟩
  rintro (rfl : v = -1)
  refine mem_regularSubdiff_iff_eventually.mpr
    ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun ε hε => ?_⟩
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [negAbs, negAbs, ← EReal.coe_add, EReal.coe_le_coe_iff,
    abs_of_pos hx, abs_of_pos hy, Real.inner_apply]
  linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

theorem negAbs_regular_left {x : ℝ} (hx : x < 0) : regularSubdiff negAbs x = {1} := by
  ext v
  refine ⟨slope_left hx.le, ?_⟩
  rintro (rfl : v = 1)
  refine mem_regularSubdiff_iff_eventually.mpr
    ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun ε hε => ?_⟩
  filter_upwards [Iio_mem_nhds hx] with y hy
  rw [negAbs, negAbs, ← EReal.coe_add, EReal.coe_le_coe_iff,
    abs_of_neg hx, abs_of_neg hy, Real.inner_apply]
  linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- The two one-sided sequences realize exactly the endpoints, not their convex hull. -/
theorem negAbs_limiting_zero : limitingSubdiff negAbs 0 = {-1, 1} := by
  obtain ⟨t, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hc : Continuous negAbs := continuous_coe_real_ereal.comp continuous_id.abs.neg
  ext v
  rw [mem_limitingSubdiff_iff_exists_tendsto]
  constructor
  · rintro ⟨_, _, y, w, _, _, hw, h⟩
    refine (isClosed_singleton.insert (-1 : ℝ)).mem_of_tendsto hw (.of_forall fun n => ?_)
    rcases le_total 0 (y n) with h' | h'
    · exact Or.inl (slope_right h' (h n))
    · exact Or.inr (slope_left h' (h n))
  · intro h
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, ?_⟩
    rcases (show v = -1 ∨ v = 1 from h) with rfl | rfl
    · exact ⟨t, _, ht, (hc.tendsto _).comp ht, tendsto_const_nhds,
        fun n => by rw [negAbs_regular_right (hp n)]; rfl⟩
    · have hn : Tendsto (fun n => -t n) atTop (𝓝 0) := by simpa using ht.neg
      exact ⟨_, _, hn, (hc.tendsto _).comp hn, tendsto_const_nhds,
        fun n => by rw [negAbs_regular_left (neg_neg_of_pos (hp n))]; rfl⟩

theorem negAbs_not_interval : (0 : ℝ) ∈ Icc (-1) 1 ∧ (0 : ℝ) ∉ limitingSubdiff negAbs 0 := by
  norm_num [negAbs_limiting_zero]

/-- Tilting the nonconvex function by the identity translates the regular and limiting sets. -/
theorem tilted_corner : regularSubdiff (fun y => negAbs y + (y : EReal)) 1 = {0} ∧
    limitingSubdiff (fun y => negAbs y + (y : EReal)) 0 = {0, 2} := by
  rw [regularSubdiff_add_differentiableAt negAbs (g := fun y => y) differentiableAt_id,
    limitingSubdiff_add_contDiffAt negAbs (g := fun y => y) contDiffAt_id,
    negAbs_regular_right one_pos, negAbs_limiting_zero]
  norm_num [gradient_eq_deriv', image_insert_eq]

/-- Unlike the downward corner, the convex upward corner has the whole interval. -/
theorem abs_corner :
    regularSubdiff (fun y : ℝ => ↑|y|) 0 = Icc (-1) 1 ∧
    limitingSubdiff (fun y : ℝ => ↑|y|) 0 = Icc (-1) 1 := by
  have hf : IsProperFunction (fun y : ℝ => ↑|y|) :=
    ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph (fun y : ℝ => ↑|y|)) := by
    simpa only [realEpigraph, mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
      using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph
  rw [regularSubdiff_eq_convexSubdiff hf hc, limitingSubdiff_eq_convexSubdiff hf hc, and_self]
  ext v
  simp only [mem_convexSubdiff, abs_zero, EReal.coe_zero, and_iff_right EReal.zero_ne_top,
    and_iff_right EReal.zero_ne_bot, sub_zero, Real.inner_apply, zero_add, EReal.coe_le_coe_iff,
    mem_Icc]
  constructor
  · intro h
    exact ⟨by simpa [neg_le] using h (-1), by simpa using h 1⟩
  · intro h y
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr h)

/-- An isolated feasible point has horizontal normals that need not support the whole set. -/
theorem two_point_indicator :
    let f := convexIndicator ({0, 1} : Set ℝ)
    1 ∈ regularSubdiff f 0 ∧ 1 ∈ limitingSubdiff f 0 ∧ 1 ∈ horizonSubdiff f 0 ∧
      1 ∉ convexSubdiff f 0 ∧ horizonSubdiff f 2 = ∅ := by
  intro f
  have he : ({0, 1} : Set ℝ) =ᶠ[𝓝 0] {0} := by
    rw [eventuallyEqSet_iff]
    filter_upwards [eventually_ne_nhds (zero_ne_one : (0 : ℝ) ≠ 1)] with y hy
    simp [hy]
  have hr : (1 : ℝ) ∈ regularNormalConeAt {0, 1} 0 := by
    rw [regularNormalConeAt_congr he, mem_regularNormalConeAt_iff_of_convex (convex_singleton _)]
    simp
  have hl := regularNormalConeAt_subset_limitingNormalConeAt _ _ hr
  dsimp only [f]
  rw [regularSubdiff_convexIndicator, limitingSubdiff_convexIndicator,
    horizonSubdiff_convexIndicator]
  refine ⟨hr, hl, hl, ?_, ?_⟩
  · intro h
    have h' := (mem_convexSubdiff_convexIndicator_iff.mp h).2 1 (by simp)
    norm_num [Real.inner_apply] at h'
  · ext v
    norm_num [mem_horizonSubdiff_iff, convexIndicator]

/-- Local optimality suffices for zero even when another point has a smaller value. -/
theorem nonglobal_min :
    let f := fun x : ℝ => if x < 1 then ((x ^ 2 : ℝ) : EReal) else -1
    0 ∈ regularSubdiff f 0 ∧ 0 ∈ limitingSubdiff f 0 ∧ ¬ IsMinOn f univ 0 := by
  intro f
  have hm : IsLocalMin f 0 := by
    change ∀ᶠ x in 𝓝 0, f 0 ≤ f x
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    simp only [f, ite_eq_left (show x < 1 from hx), ite_eq_left zero_lt_one, EReal.coe_le_coe_iff]
    simpa using sq_nonneg x
  have ht : f 0 ≠ ⊤ := by simp [f]
  have hb : f 0 ≠ ⊥ := by simp [f]
  refine ⟨zero_mem_regularSubdiff_of_isLocalMin ht hb hm,
    zero_mem_limitingSubdiff_of_isLocalMin ht hb hm, fun h => ?_⟩
  have h' := isMinOn_univ_iff.mp h 1
  norm_num [f] at h'
  exact zero_lt_one.not_ge h'

/-- Negative vertical components can be normalized, but cannot occur above the graph. -/
theorem scaled_and_slack :
    let f := fun x : ℝ => (x : EReal)
    1 ∈ regularSubdiff f 0 ∧ WithLp.toLp 2 ((2 : ℝ), (-2 : ℝ)) ∉
      regularNormalConeAt (lpEpigraph f) (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) := by
  intro f
  have h : WithLp.toLp 2 ((2 : ℝ), (-2 : ℝ)) ∈ regularNormalConeAt (lpEpigraph f)
      (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
    refine mem_regularNormalConeAt_of_inner_nonpos (mem_lpEpigraph.mpr le_rfl) fun p hp => ?_
    have hle : p.fst ≤ p.snd := EReal.coe_le_coe_iff.mp hp
    rw [WithLp.prod_inner_apply]
    change ⟪(2 : ℝ), p.fst - 0⟫ + ⟪(-2 : ℝ), p.snd - 0⟫ ≤ 0
    rw [Real.inner_apply, Real.inner_apply]
    linarith
  constructor
  · simpa [smul_eq_mul] using
      mem_regularSubdiff_of_mem_regularNormalConeAt_lpEpigraph (by norm_num) h
  · intro hs
    have hh := eq_of_mem_regularNormalConeAt_lpEpigraph (by norm_num) hs
    norm_num [f] at hh

/-- A spike: the base value is finite but differs from every nearby value. -/
noncomputable def spike (x : ℝ) : EReal := if x = 0 then 1 else 0

theorem spike_regular_zero : regularSubdiff spike 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun v h => ?_
  have hl := (mem_regularSubdiff_iff_eventually.mp h).2.2 1 one_pos
  have hcont : Continuous (fun t : ℝ => 1 + (v * t - |t|)) := by fun_prop
  have hp := (hcont.tendsto 0).eventually_const_lt (u := 0) (by norm_num)
  obtain ⟨t, ht, hpos, hle⟩ := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0) |>.and
    ((hp.and hl).filter_mono nhdsWithin_le_nhds)).exists
  have hne : t ≠ 0 := ne_of_gt ht
  simp only [spike, ite_true, ite_eq_right hne, sub_zero, one_mul, Real.norm_eq_abs,
    Real.inner_apply, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonpos] at hle
  exact hpos.not_ge hle

/-- Without convergence of function values, zero would be a spurious limiting slope. -/
theorem spike_missing_values :
    (∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 0) ∧ ∀ n, 0 ∈ regularSubdiff spike (y n)) ∧
      limitingSubdiff spike 0 = ∅ := by
  constructor
  · obtain ⟨t, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    refine ⟨t, ht, fun n => ?_⟩
    have hne := (hp n).ne'
    refine zero_mem_regularSubdiff_of_isLocalMin (by simp [spike, hne])
      (by simp [spike, hne]) ?_
    change ∀ᶠ y in 𝓝 (t n), spike (t n) ≤ spike y
    filter_upwards [eventually_ne_nhds hne] with y hy
    simp [spike, hne, hy]
  · refine eq_empty_iff_forall_notMem.mpr fun v h => ?_
    obtain ⟨_, _, y, w, _, hf, _, hw⟩ := mem_limitingSubdiff_iff_exists_tendsto.mp h
    obtain ⟨n, hn⟩ := (hf.eventually_const_lt (show 0 < spike 0 by simp [spike])).exists
    have hy : y n = 0 := by
      by_contra hne
      simp [spike, hne] at hn
    have h' := hw n
    rw [hy, spike_regular_zero] at h'
    exact notMem_empty _ h'

/-- At value bottom, all real heights lie in the epigraph, but none is a graph height. -/
theorem bottom_excluded :
    let f := fun _ : ℝ => (⊥ : EReal)
    WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ lpEpigraph f ∧
      regularSubdiff f 0 = ∅ ∧ limitingSubdiff f 0 = ∅ ∧ horizonSubdiff f 0 = ∅ := by
  intro f
  simp [f, eq_empty_iff_forall_notMem, mem_regularSubdiff_iff, mem_limitingSubdiff_iff,
    mem_horizonSubdiff_iff]

end Optimlib.Examples.NonconvexSubdiff

#print axioms Optimlib.lpEpigraph
#print axioms Optimlib.mem_lpEpigraph
#print axioms Optimlib.isClosed_lpEpigraph
#print axioms Optimlib.regularSubdiff
#print axioms Optimlib.limitingSubdiff
#print axioms Optimlib.horizonSubdiff
#print axioms Optimlib.mem_regularSubdiff_iff
#print axioms Optimlib.mem_limitingSubdiff_iff
#print axioms Optimlib.mem_horizonSubdiff_iff
#print axioms Optimlib.regularSubdiff_subset_limitingSubdiff
#print axioms Optimlib.eq_of_mem_regularNormalConeAt_lpEpigraph
#print axioms Optimlib.mem_regularSubdiff_of_mem_regularNormalConeAt_lpEpigraph
#print axioms Optimlib.mem_limitingSubdiff_of_tendsto
#print axioms Optimlib.mem_limitingSubdiff_iff_exists_tendsto
#print axioms Optimlib.mem_regularSubdiff_iff_eventually
#print axioms Optimlib.zero_mem_regularSubdiff_of_isLocalMin
#print axioms Optimlib.zero_mem_limitingSubdiff_of_isLocalMin
#print axioms Optimlib.regularSubdiff_convexIndicator
#print axioms Optimlib.limitingSubdiff_convexIndicator
#print axioms Optimlib.horizonSubdiff_convexIndicator
#print axioms Optimlib.convex_lpEpigraph
#print axioms Optimlib.regularSubdiff_eq_convexSubdiff
#print axioms Optimlib.limitingSubdiff_eq_convexSubdiff
#print axioms Optimlib.regularSubdiff_add_differentiableAt
#print axioms Optimlib.limitingSubdiff_add_contDiffAt
#print axioms Optimlib.Examples.NonconvexSubdiff.negAbs
#print axioms Optimlib.Examples.NonconvexSubdiff.slope_of_upper_line
#print axioms Optimlib.Examples.NonconvexSubdiff.slope_right
#print axioms Optimlib.Examples.NonconvexSubdiff.slope_left
#print axioms Optimlib.Examples.NonconvexSubdiff.negAbs_regular_zero
#print axioms Optimlib.Examples.NonconvexSubdiff.negAbs_regular_right
#print axioms Optimlib.Examples.NonconvexSubdiff.negAbs_regular_left
#print axioms Optimlib.Examples.NonconvexSubdiff.negAbs_limiting_zero
#print axioms Optimlib.Examples.NonconvexSubdiff.negAbs_not_interval
#print axioms Optimlib.Examples.NonconvexSubdiff.tilted_corner
#print axioms Optimlib.Examples.NonconvexSubdiff.abs_corner
#print axioms Optimlib.Examples.NonconvexSubdiff.two_point_indicator
#print axioms Optimlib.Examples.NonconvexSubdiff.nonglobal_min
#print axioms Optimlib.Examples.NonconvexSubdiff.scaled_and_slack
#print axioms Optimlib.Examples.NonconvexSubdiff.spike
#print axioms Optimlib.Examples.NonconvexSubdiff.spike_regular_zero
#print axioms Optimlib.Examples.NonconvexSubdiff.spike_missing_values
#print axioms Optimlib.Examples.NonconvexSubdiff.bottom_excluded
