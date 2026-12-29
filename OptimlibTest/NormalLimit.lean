/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! Local truncation, extra normals at the cut, and a missing limit point. -/

set_option autoImplicit false

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.NormalLimit

/-- The half-open interval is locally closed at its included endpoint. -/
theorem halfOpen_local : IsLocallyClosedAt (Ico (0 : ℝ) 2) 0 := by
  exact (isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed).isLocallyClosedAt
    (show (0 : ℝ) ∈ Ici 0 ∩ Iio 2 by norm_num)

/-- A nonzero outward normal survives passage to the limit and compact truncation. -/
theorem halfOpen_cut : ∃ r : ℝ, 0 < r ∧ IsCompact (Ico (0 : ℝ) 2 ∩ Metric.closedBall 0 r) ∧
    regularNormalConeAt (Ico (0 : ℝ) 2 ∩ Metric.closedBall 0 r) 0 = regularNormalConeAt (Ico 0 2) 0 ∧
    (-1 : ℝ) ∈ limitingNormalConeAt (Ico (0 : ℝ) 2 ∩ Metric.closedBall 0 r) 0 := by
  obtain ⟨r, hr, hc⟩ := exists_isCompact_inter_closedBall halfOpen_local
  have hm : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  refine ⟨r, hr, hc, regularNormalConeAt_inter_closedBall _ hm, ?_⟩
  rw [limitingNormalConeAt_inter_closedBall _ hm]
  refine mem_limitingNormalConeAt_of_isLocallyClosedAt halfOpen_local tendsto_const_nhds
    (tendsto_id (x := 𝓝 (-1 : ℝ))) ?_
  filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with v hv
  apply regularNormalConeAt_subset_limitingNormalConeAt
  refine mem_regularNormalConeAt_of_inner_nonpos (by norm_num) fun y hy => ?_
  rw [Real.inner_apply, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hv) hy.1

/-- At the boundary of the cutting ball, an artificial positive normal appears. -/
theorem cut_boundary : (1 : ℝ) ∈ regularNormalConeAt (Ico 0 2 ∩ Metric.closedBall 0 1) 1 ∧
    (1 : ℝ) ∉ limitingNormalConeAt (Ico 0 2) 1 := by
  constructor
  · refine mem_regularNormalConeAt_of_inner_nonpos (by norm_num [Metric.mem_closedBall])
      fun y hy => ?_
    have hy' := hy.2
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy'
    rw [Real.inner_apply, one_mul, sub_nonpos]
    exact (le_abs_self _).trans hy'
  · have h : (1 : ℝ) ∈ interior (Ico 0 2) := by
      rw [mem_interior_iff_mem_nhds]
      exact mem_of_superset (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
        Ioo_subset_Ico_self
    simp [limitingNormalConeAt_of_mem_interior h]

/-- At the omitted endpoint, closing the regular graph alone would incorrectly include zero. -/
theorem omitted_endpoint :
    WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ closure (setValuedGraph (regularNormalConeAt (Ioo 0 1))) ∧
    (0 : ℝ) ∉ limitingNormalConeAt (Ioo 0 1) 0 := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine ⟨mem_closure_of_tendsto (((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp
    (ht.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))) ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with y hy
    exact zero_mem_regularNormalConeAt_iff.mpr hy
  · simp [mem_limitingNormalConeAt_iff]

end Optimlib.Examples.NormalLimit

#print axioms Optimlib.exists_isCompact_inter_closedBall
#print axioms Optimlib.smul_mem_regularNormalConeAt
#print axioms Optimlib.smul_mem_limitingNormalConeAt
#print axioms Optimlib.mem_limitingNormalConeAt_iff_mem_closure
#print axioms Optimlib.setValuedGraph_limitingNormalConeAt
#print axioms Optimlib.mem_limitingNormalConeAt_of_tendsto
#print axioms Optimlib.mem_limitingNormalConeAt_of_isLocallyClosedAt
#print axioms Optimlib.regularNormalConeAt_congr
#print axioms Optimlib.limitingNormalConeAt_congr
#print axioms Optimlib.regularNormalConeAt_inter_closedBall
#print axioms Optimlib.limitingNormalConeAt_inter_closedBall
#print axioms Optimlib.Examples.NormalLimit.halfOpen_local
#print axioms Optimlib.Examples.NormalLimit.halfOpen_cut
#print axioms Optimlib.Examples.NormalLimit.cut_boundary
#print axioms Optimlib.Examples.NormalLimit.omitted_endpoint
