import Optimlib

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples

theorem oneSidedPolar_unitInterval : oneSidedPolar (Icc (0 : ℝ) 1) = Iic 1 := by
  ext u
  rw [mem_oneSidedPolar, mem_Iic]
  constructor
  · intro h
    simpa [Real.inner_apply] using h 1 (right_mem_Icc.mpr zero_le_one)
  · intro hu x hx
    rw [Real.inner_apply]
    exact (mul_le_of_le_one_left hx.1 hu).trans hx.2

theorem oneSidedPolar_unitInterval_ne_polar :
    oneSidedPolar (Icc (0 : ℝ) 1) ≠ (innerₗ ℝ).polar (Icc 0 1) := by
  intro heq
  have h : (-2 : ℝ) ∈ oneSidedPolar (Icc 0 1) := by rw [oneSidedPolar_unitInterval]; norm_num
  rw [heq, LinearMap.polar_mem_iff] at h
  have hle := h 1 (right_mem_Icc.mpr zero_le_one)
  norm_num [Real.inner_apply] at hle

theorem oneSidedPolar_symmetricInterval :
    oneSidedPolar (Icc (-1 : ℝ) 1) = (innerₗ ℝ).polar (Icc (-1) 1) := by
  apply oneSidedPolar_eq_polar_of_symmetric
  intro x hx
  exact ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩

theorem oneSidedBipolar_singleton :
    oneSidedPolar (oneSidedPolar {(1 : ℝ)}) = Icc 0 1 := by
  rw [oneSidedPolar_oneSidedPolar, convexHull_pair, segment_eq_Icc zero_le_one,
    isClosed_Icc.closure_eq]

theorem oneSidedBipolar_halfOpenInterval :
    oneSidedPolar (oneSidedPolar (Ico (0 : ℝ) 1)) = Icc 0 1 := by
  rw [oneSidedPolar_oneSidedPolar, insert_eq_of_mem (left_mem_Ico.mpr zero_lt_one),
    (convex_Ico _ _).convexHull_eq, closure_Ico zero_ne_one]

theorem oneSidedPolar_nonneg :
    oneSidedPolar (ProperCone.nonneg ℝ ℝ : Set ℝ) = Iic 0 ∧
      (ProperCone.innerDual (ProperCone.nonneg ℝ ℝ : Set ℝ) : Set ℝ) = Ici 0 := by
  have hd : (ProperCone.innerDual (ProperCone.nonneg ℝ ℝ : Set ℝ) : Set ℝ) = Ici 0 := by
    ext u
    rw [SetLike.mem_coe, ProperCone.mem_innerDual, mem_Ici]
    constructor
    · intro h
      simpa [Real.inner_apply] using h (x := 1) (by simp)
    · intro hu x hx
      rw [Real.inner_apply]
      exact mul_nonneg hx hu
  rw [oneSidedPolar_eq_conePolar, conePolar_eq_neg_innerDual, hd]
  simp

theorem extendedGauge_unitInterval_one : extendedGauge (Icc (0 : ℝ) 1) 1 = 1 := by
  rw [extendedGauge_eq_supportFunction_oneSidedPolar (convex_Icc _ _) isClosed_Icc
    (left_mem_Icc.mpr zero_le_one), oneSidedPolar_unitInterval]
  refine le_antisymm (iSup₂_le fun u hu => ?_) ?_
  · simpa [Real.inner_apply] using (EReal.coe_le_coe (mem_Iic.mp hu))
  · simpa [supportFunction, Real.inner_apply] using
      le_iSup₂ (f := fun (u : ℝ) (_ : u ∈ Iic 1) => (u : EReal)) 1 (mem_Iic.mpr le_rfl)

theorem extendedGauge_unitInterval_neg_one :
    extendedGauge (Icc (0 : ℝ) 1) (-1) = ⊤ ∧ gauge (Icc (0 : ℝ) 1) (-1) = 0 := by
  have h (r : ℝ) (hr : 0 < r) : (-1 : ℝ) ∉ r • Icc (0 : ℝ) 1 := by
    rintro ⟨x, hx, he⟩
    change r * x = -1 at he
    exact neg_one_lt_zero.not_ge (he ▸ mul_nonneg hr.le hx.1)
  refine ⟨extendedGauge_eq_top_iff.mpr h, ?_⟩
  have hempty : {r ∈ Ioi (0 : ℝ) | (-1 : ℝ) ∈ r • Icc (0 : ℝ) 1} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun r hr => h r hr.1 hr.2
  rw [gauge_def, hempty, Real.sInf_empty]

theorem extendedGauge_unitInterval_zero : extendedGauge (Icc (0 : ℝ) 1) 0 = 0 :=
  extendedGauge_zero (left_mem_Icc.mpr zero_le_one)

theorem extendedGauge_singleton_one_at_zero :
    extendedGauge {(1 : ℝ)} 0 = ⊤ ∧ supportFunction (oneSidedPolar {(1 : ℝ)}) 0 = 0 := by
  refine ⟨extendedGauge_eq_top_iff.mpr ?_, le_antisymm (iSup₂_le fun _ _ => by simp) ?_⟩
  · intro r hr
    rintro ⟨x, hx, he⟩
    apply hr.ne'
    simpa [mem_singleton_iff.mp hx] using he
  · have h : (⟪(0 : ℝ), (0 : ℝ)⟫ : EReal) ≤ supportFunction (oneSidedPolar {(1 : ℝ)}) 0 :=
      le_iSup₂ (f := fun u _ => (⟪(0 : ℝ), u⟫ : EReal)) 0 (zero_mem_oneSidedPolar _)
    simpa using h

theorem extendedGauge_unitClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : extendedGauge (Metric.closedBall (0 : E) 1) x = (‖x‖ : EReal) := by
  rw [extendedGauge_eq_gauge (absorbent_nhds_zero (Metric.closedBall_mem_nhds _ zero_lt_one)),
    gauge_closedBall zero_le_one, div_one]

end Optimlib.Examples

#print axioms Optimlib.extendedGauge_le_of_mem
#print axioms Optimlib.extendedGauge_nonneg
#print axioms Optimlib.extendedGauge_eq_top_iff
#print axioms Optimlib.extendedGauge_zero
#print axioms Optimlib.extendedGauge_eq_gauge
#print axioms Optimlib.mem_oneSidedPolar
#print axioms Optimlib.zero_mem_oneSidedPolar
#print axioms Optimlib.isClosed_oneSidedPolar
#print axioms Optimlib.convex_oneSidedPolar
#print axioms Optimlib.oneSidedPolar_eq_polar_of_symmetric
#print axioms Optimlib.oneSidedPolar_eq_conePolar
#print axioms Optimlib.oneSidedPolar_oneSidedPolar
#print axioms Optimlib.extendedGauge_eq_supportFunction_oneSidedPolar
#print axioms Optimlib.Examples.oneSidedPolar_unitInterval
#print axioms Optimlib.Examples.oneSidedPolar_unitInterval_ne_polar
#print axioms Optimlib.Examples.oneSidedPolar_symmetricInterval
#print axioms Optimlib.Examples.oneSidedBipolar_singleton
#print axioms Optimlib.Examples.oneSidedBipolar_halfOpenInterval
#print axioms Optimlib.Examples.oneSidedPolar_nonneg
#print axioms Optimlib.Examples.extendedGauge_unitInterval_one
#print axioms Optimlib.Examples.extendedGauge_unitInterval_neg_one
#print axioms Optimlib.Examples.extendedGauge_unitInterval_zero
#print axioms Optimlib.Examples.extendedGauge_singleton_one_at_zero
#print axioms Optimlib.Examples.extendedGauge_unitClosedBall
