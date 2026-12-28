/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The QP multipliers `(1, 0)` recover the nearest point in the nonnegative orthant. -/
theorem qp_nearestPoint_orthant :
    let z : V := !₂[-1, 2]
    let p : V := !₂[0, 2]
    coneProjection (nonnegOrthant (Fin 2)) z = p := by
  intro z p
  let a (i : Fin 2) : V := EuclideanSpace.single i (-1)
  let d : Empty → V := 0
  have hc : QPCertificate (.id ℝ V) z a 0 d 0 p ![1, 0] 0 := by
    constructor
    · rw [mem_qpFeasible_iff]
      refine ⟨fun i => ?_, fun j => nomatch j⟩
      fin_cases i <;> norm_num [a, p, EuclideanSpace.inner_single_left]
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [a, p, EuclideanSpace.inner_single_left]
    · ext i
      fin_cases i <;> norm_num [a, p, z, Fin.sum_univ_two]
  have heq : qpFeasible a 0 d 0 = (nonnegOrthant (Fin 2) : Set V) := by
    ext x
    change x ∈ qpFeasible a 0 d 0 ↔ x ∈ nonnegOrthant (Fin 2)
    rw [mem_qpFeasible_iff, mem_nonnegOrthant]
    simp [a, EuclideanSpace.inner_single_left]
  have hm := hc.mem_minimizers (fun _ _ => rfl) (fun _ => real_inner_self_nonneg)
  rw [heq, minimizers_quadraticObjective_id] at hm
  exact (mem_minimizers_iff_coneProjection _ _ _).mp hm

/-- A nonzero rank-one Hessian admits distinct minimizers on the line `x₀ = 1`.
The equality multiplier is negative. -/
theorem qp_singular_multiple_minimizers :
    let u : V := !₂[1, 0]
    let v : V := !₂[1, 1]
    let Q := InnerProductSpace.rankOne ℝ u u
    let S : Set V := {x | x 0 = 1}
    Q ≠ 0 ∧ ¬ Function.Injective Q ∧ u ≠ v ∧
      u ∈ minimizers (quadraticObjective Q 0) S ∧ v ∈ minimizers (quadraticObjective Q 0) S := by
  intro u v Q S
  have hu (x : V) : ⟪u, x⟫ = x 0 := by
    norm_num [u, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  have hQ (x : V) : Q x = x 0 • u := by rw [InnerProductSpace.rankOne_apply, hu]
  have huv : u ≠ v := by
    intro h
    have h₁ := congrArg (fun x : V => x 1) h
    norm_num [u, v] at h₁
  have hm (x : V) (hx : x 0 = 1) : x ∈ minimizers (quadraticObjective Q 0) S := by
    let a : Empty → V := 0
    let d : Unit → V := fun _ => u
    have hc : QPCertificate Q 0 a 0 d 1 x 0 (-1) := by
      refine ⟨mem_qpFeasible_iff.mpr ⟨fun i => Empty.elim i, fun _ => (hu x).trans hx⟩,
        fun i => Empty.elim i, fun i => Empty.elim i, ?_⟩
      simp [hQ, hx, d]
    have heq : qpFeasible a 0 d 1 = S := by
      ext y
      simp [mem_qpFeasible_iff, d, hu, S]
    rw [← heq]
    apply hc.mem_minimizers (InnerProductSpace.isSymmetric_rankOne_self u)
    intro y
    rw [hQ, real_inner_smul_left, hu]
    exact mul_self_nonneg _
  refine ⟨?_, fun hi => huv (hi ?_), huv, hm u rfl, hm v rfl⟩
  · simp only [Q, ne_eq, InnerProductSpace.rankOne_eq_zero, or_self]
    intro h
    have h₀ := congrArg (fun x : V => x 0) h
    norm_num [u] at h₀
  · rw [hQ, hQ]
    rfl

/-- In the nearest-point QP for `z = 1` on `x ≥ 0`, the negative multiplier `-1`
gives stationarity and complementarity at the nonoptimal point zero. -/
theorem qp_wrong_sign_multiplier :
    let Q := ContinuousLinearMap.id ℝ ℝ
    let a : Unit → ℝ := fun _ => -1
    let d : Empty → ℝ := 0
    let μ : Unit → ℝ := fun _ => -1
    0 ∈ qpFeasible a 0 d 0 ∧ (∀ i, μ i * (⟪a i, (0 : ℝ)⟫ - 0) = 0) ∧
      Q 0 - 1 + ∑ i, μ i • a i = 0 ∧ ¬ QPCertificate Q 1 a 0 d 0 0 μ 0 ∧
      0 ∉ minimizers (quadraticObjective Q 1) (qpFeasible a 0 d 0) := by
  intro Q a d μ
  refine ⟨by simp [mem_qpFeasible_iff], by simp, by norm_num [μ, a], ?_, ?_⟩
  · intro hc
    exact (not_le_of_gt neg_one_lt_zero) (hc.nonneg ())
  · intro hm
    have h := isMinOn_iff.mp hm.2 1 (by norm_num [mem_qpFeasible_iff, a, Real.inner_apply])
    norm_num [quadraticObjective, Q, Real.inner_apply] at h

end Optimlib.Examples

#print axioms Optimlib.convexOn_quadraticObjective
#print axioms Optimlib.minimizers_quadraticObjective_id
#print axioms Optimlib.qpFeasible
#print axioms Optimlib.mem_qpFeasible_iff
#print axioms Optimlib.QPCertificate
#print axioms Optimlib.QPCertificate.kkt
#print axioms Optimlib.QPCertificate.mem_minimizers
#print axioms Optimlib.Examples.qp_nearestPoint_orthant
#print axioms Optimlib.Examples.qp_singular_multiple_minimizers
#print axioms Optimlib.Examples.qp_wrong_sign_multiplier
