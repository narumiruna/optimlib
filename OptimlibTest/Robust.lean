/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- A zero radius retains precisely the nominal inequality. -/
theorem robustBall_zeroRadius {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a x : H) (b : ℝ) :
    WithLp.toLp 2 (b - ⟪a, x⟫, (0 : ℝ) • x) ∈ secondOrderCone H ↔ ⟪a, x⟫ ≤ b := by
  rw [← robustClosedBall_iff_soc a x b le_rfl, robustClosedBall_iff a x b le_rfl]
  simp

/-- A zero direction attains the maximum at the center even for positive radius. -/
theorem robustBall_zeroDirection (a : ℝ) :
    a ∈ Metric.closedBall a 3 ∧ supportFunction (Metric.closedBall a 3) 0 = 0 := by
  rw [supportFunction_closedBall _ _ (by norm_num)]
  norm_num

/-- For `a(u) = 1 - 2u` on the unit ball the largest coefficient is 3, not 1. -/
theorem robustAffineBall_scaled (b : ℝ) :
    (∀ u ∈ Metric.closedBall (0 : ℝ) 1, 2 * (1 - 2 * u) ≤ b) ↔ 6 ≤ b := by
  let A := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have ha : A.adjoint (2 : ℝ) = -4 := by
    apply ext_inner_left ℝ
    intro z
    rw [A.adjoint_inner_right]
    simp [A]
    ring
  have h := robustAffineBall_iff_soc (1 : ℝ) A 2 b zero_le_one
  rw [ha] at h
  simp [A, ← sub_eq_add_neg] at h ⊢
  rw [h]
  constructor <;> intro h' <;> linarith

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- For `(u,v) ↦ (v,0)`, using the map instead of its adjoint would accept bound zero. -/
theorem robustAffineBall_adjointDirection :
    let x : Plane := !₂[1, 0]
    let P : Plane →L[ℝ] Plane := (EuclideanSpace.proj 1).smulRight x
    (∀ z, P z = !₂[z 1, 0]) ∧ ‖P.adjoint x‖ = 1 ∧ ‖P x‖ = 0 ∧
      ∀ b : ℝ, (∀ u : Plane, ‖u‖ ≤ 1 → ⟪P u, x⟫ ≤ b) ↔ 1 ≤ b := by
  intro x P
  have hP (z : Plane) : P z = !₂[z 1, 0] := by
    ext j
    fin_cases j <;> simp [P, x]
  have ha : P.adjoint x = !₂[0, 1] := by
    apply ext_inner_left ℝ
    intro z
    rw [P.adjoint_inner_right, hP]
    simp [x, PiLp.inner_apply, Fin.sum_univ_two]
  have hn : ‖P.adjoint x‖ = 1 := by
    rw [ha, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two]
  refine ⟨hP, hn, ?_, fun b => ?_⟩
  · simp [P, x]
  · simpa [Metric.mem_closedBall, hn] using robustAffineBall_iff_soc 0 P x b zero_le_one

/-- A zero perturbation map leaves the nominal coefficient unchanged. -/
theorem robustAffineBall_zeroMap (a x b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ u ∈ Metric.closedBall 0 r, ⟪a + (0 : Plane →L[ℝ] ℝ) u, x⟫ ≤ b) ↔ ⟪a, x⟫ ≤ b := by
  rw [robustAffineBall_iff _ _ _ _ hr]
  simp

/-- A zero radius also recovers the nominal row, even for a rectangular map. -/
theorem robustAffineBall_zeroRadius (P : Plane →L[ℝ] ℝ) (a x b : ℝ) :
    (∀ u ∈ Metric.closedBall 0 0, ⟪a + P u, x⟫ ≤ b) ↔ ⟪a, x⟫ ≤ b := by
  rw [robustAffineBall_iff_soc _ _ _ _ le_rfl]
  simp

/-- With a negative radius the ball is empty but the SOC constraint can fail. -/
theorem robustAffineBall_negativeRadius :
    let P := ContinuousLinearMap.id ℝ ℝ
    (∀ u ∈ Metric.closedBall 0 (-1), ⟪0 + P u, (1 : ℝ)⟫ ≤ -2) ∧
      WithLp.toLp 2 (-2 - ⟪(0 : ℝ), (1 : ℝ)⟫, (-1 : ℝ) • P.adjoint 1) ∉ secondOrderCone ℝ := by
  intro P
  constructor
  · rw [Metric.closedBall_eq_empty.mpr (by norm_num)]
    simp
  · norm_num [P]

/-- The perturbation `(3,4)` uses the entire radius 5 and attains the bound 28. -/
theorem robustBall_worstDirection :
    let a : Plane := !₂[1, 0]
    let x : Plane := !₂[3, 4]
    a + x ∈ Metric.closedBall a 5 ∧ ⟪a + x, x⟫ = 28 ∧
      supportFunction (Metric.closedBall a 5) x = ((28 : ℝ) : EReal) := by
  intro a x
  have hx : ‖x‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [x, Fin.sum_univ_two]
  obtain ⟨hm, heq⟩ := closedBall_worstCoefficient a x (show (0 : ℝ) ≤ 5 by norm_num)
  have hn : (5 : ℝ) • NormedSpace.normalize x = x := by rw [← hx, NormedSpace.norm_smul_normalize]
  rw [hn] at hm heq
  refine ⟨hm, ?_, ?_⟩
  · rw [heq, hx]
    norm_num [a, x, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  · rw [supportFunction_closedBall _ _ (by norm_num), hx]
    norm_num [a, x, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

/-- Minimizing `-x` under `z*x ≤ 4` for every `z ∈ [0,2]` gives value `-2` in both models. -/
theorem robustBall_socp_value :
    let a := fun _ : Unit => (1 : ℝ)
    let r := fun _ : Unit => (1 : ℝ)
    let b := fun _ : Unit => (4 : ℝ)
    optimalValue (fun x => -x) (robustFeasible (fun i => Metric.closedBall (a i) (r i)) b) =
      ((-2 : ℝ) : EReal) ∧
    optimalValue (fun x => -x) (ballSOCPFeasible a r b) = ((-2 : ℝ) : EReal) := by
  intro a r b
  rw [← robustClosedBall_optimalValue a b (show ∀ i, 0 ≤ r i from fun _ => zero_le_one)]
  apply and_self_iff.mpr
  have h : (2 : ℝ) ∈ minimizers (fun x => -x)
      (robustFeasible (fun i => Metric.closedBall (a i) (r i)) b) := by
    constructor
    · intro i
      rw [robustClosedBall_iff _ _ _ zero_le_one]
      norm_num [a, r, b, Real.inner_apply]
    · intro x hx
      have h := hx () 2 (by norm_num [a, r, Metric.mem_closedBall, Real.dist_eq])
      simp only [b, Real.inner_apply] at h
      change -(2 : ℝ) ≤ -x
      linarith
  simpa using (mem_minimizers_iff_optimalValue.mp h).2

/-- Both samples lie inside the ball and pass, but the omitted coefficient 1 fails. -/
theorem robustBall_sampleFeasible_notRobust :
    ({-1, 0} : Set ℝ) ⊆ Metric.closedBall 0 1 ∧
    (∀ z ∈ ({-1, 0} : Set ℝ), ⟪z, (1 : ℝ)⟫ ≤ 0) ∧
    ¬ (∀ z ∈ Metric.closedBall (0 : ℝ) 1, ⟪z, (1 : ℝ)⟫ ≤ 0) := by
  rw [robustClosedBall_iff _ _ _ zero_le_one, Set.pair_subset_iff]
  norm_num [Real.inner_apply, Metric.mem_closedBall]

theorem robustBox_zeroWidths (a x : Plane) (b : ℝ) :
    (∀ z ∈ coefficientBox a 0, ⟪z, x⟫ ≤ b) ↔ ⟪a, x⟫ ≤ b := by
  rw [robustBox_iff _ _ _ (by simp)]
  simp

/-- The lower and upper endpoints are both needed for a mixed-sign direction. -/
theorem robustBox_worstDirection :
    let a : Plane := !₂[1, 2]
    let r : Plane := !₂[2, 1]
    let x : Plane := !₂[-2, 3]
    boxWorstCoefficient a r x = !₂[-1, 3] ∧
      supportFunction (coefficientBox a r) x = ((11 : ℝ) : EReal) := by
  intro a r x
  have hr : ∀ j, 0 ≤ r j := by norm_num [r, Fin.forall_fin_two]
  constructor
  · ext j
    fin_cases j <;> norm_num [a, r, x, boxWorstCoefficient]
  · rw [supportFunction_coefficientBox _ _ hr]
    norm_num [a, r, x, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]

/-- No choice of LP auxiliaries can reduce the tight bound 11 to 10. -/
theorem robustBox_lp_threshold :
    let a := fun _ : Unit => (!₂[1, 2] : Plane)
    let r := fun _ : Unit => (!₂[2, 1] : Plane)
    let x : Plane := !₂[-2, 3]
    (∃ t, (x, t) ∈ boxLPFeasible a r (fun _ => 11)) ∧
    ¬ (∃ t, (x, t) ∈ boxLPFeasible a r (fun _ => 10)) := by
  intro a r x
  have hr : ∀ i j, 0 ≤ r i j := by norm_num [r, Fin.forall_fin_two]
  have h (b : ℝ) : (∃ t, (x, t) ∈ boxLPFeasible a r (fun _ => b)) ↔ 11 ≤ b := by
    rw [← mem_robustFeasible_box_iff a _ hr, mem_robustFeasible_iff]
    simp only [a, r, x, robustBox_worstDirection.2, EReal.coe_le_coe_iff, forall_const]
  rw [h, h]
  norm_num

/-- The corner giving the largest row value also certifies the lifted LP optimum. -/
theorem robustBox_lp_value :
    let a := fun _ : Unit => (!₂[1, 2] : Plane)
    let r := fun _ : Unit => (!₂[2, 1] : Plane)
    let b := fun _ : Unit => (11 : ℝ)
    let f := fun x : Plane => -⟪!₂[-1, 3], x⟫
    optimalValue (fun p => f p.1) (boxLPFeasible a r b) = ((-11 : ℝ) : EReal) := by
  intro a r b f
  have hr : ∀ i j, 0 ≤ r i j := by norm_num [r, Fin.forall_fin_two]
  rw [← robustBox_optimalValue a b hr f]
  let x : Plane := !₂[-2, 3]
  have heq : f x = -11 := by
    norm_num [f, x, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  have h : x ∈ minimizers f (robustFeasible (fun i => coefficientBox (a i) (r i)) b) := by
    constructor
    · exact (mem_robustFeasible_box_iff a b hr x).mpr robustBox_lp_threshold.1
    · intro y hy
      have hz : (!₂[-1, 3] : Plane) ∈ coefficientBox (a ()) (r ()) := by
        norm_num [coefficientBox, a, r, Fin.forall_fin_two]
      rw [heq]
      exact neg_le_neg (hy () _ hz)
  rw [(mem_minimizers_iff_optimalValue.mp h).2, heq]

end Optimlib.Examples

#print axioms Optimlib.robustFeasible
#print axioms Optimlib.supportFunction_le_coe_iff
#print axioms Optimlib.mem_robustFeasible_iff
#print axioms Optimlib.robustAffine_iff_supportFunction_le
#print axioms Optimlib.closedBall_worstCoefficient
#print axioms Optimlib.supportFunction_closedBall
#print axioms Optimlib.robustClosedBall_iff
#print axioms Optimlib.robustAffineBall_iff
#print axioms Optimlib.affineBall_subset_halfspace_iff
#print axioms Optimlib.coefficientBox
#print axioms Optimlib.boxWorstCoefficient
#print axioms Optimlib.coefficientBox_worstCoefficient
#print axioms Optimlib.supportFunction_coefficientBox
#print axioms Optimlib.robustBox_iff
#print axioms Optimlib.boxLPFeasible
#print axioms Optimlib.mem_robustFeasible_box_iff
#print axioms Optimlib.robustFeasible_box
#print axioms Optimlib.robustBox_values
#print axioms Optimlib.robustBox_optimalValue
#print axioms Optimlib.robustClosedBall_iff_soc
#print axioms Optimlib.robustAffineBall_iff_soc
#print axioms Optimlib.ellipsoidSOCPFeasible
#print axioms Optimlib.robustFeasible_affineBall
#print axioms Optimlib.robustAffineBall_values
#print axioms Optimlib.robustAffineBall_optimalValue
#print axioms Optimlib.robustAffineBall_minimizers
#print axioms Optimlib.ballSOCPFeasible
#print axioms Optimlib.robustFeasible_closedBall
#print axioms Optimlib.robustClosedBall_values
#print axioms Optimlib.robustClosedBall_optimalValue
#print axioms Optimlib.Examples.robustBall_zeroRadius
#print axioms Optimlib.Examples.robustBall_zeroDirection
#print axioms Optimlib.Examples.robustAffineBall_scaled
#print axioms Optimlib.Examples.robustAffineBall_adjointDirection
#print axioms Optimlib.Examples.robustAffineBall_zeroMap
#print axioms Optimlib.Examples.robustAffineBall_zeroRadius
#print axioms Optimlib.Examples.robustAffineBall_negativeRadius
#print axioms Optimlib.Examples.robustBall_worstDirection
#print axioms Optimlib.Examples.robustBall_socp_value
#print axioms Optimlib.Examples.robustBall_sampleFeasible_notRobust
#print axioms Optimlib.Examples.robustBox_zeroWidths
#print axioms Optimlib.Examples.robustBox_worstDirection
#print axioms Optimlib.Examples.robustBox_lp_threshold
#print axioms Optimlib.Examples.robustBox_lp_value
