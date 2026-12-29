import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.ConjugatePower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem unitBall_indicator_conjugate [FiniteDimensional ℝ H] (p : VectorNorm H) :
    fenchelConjugate (convexIndicator {x | p x ≤ 1}) = fun u => (dualNorm p u : EReal) := by
  rw [fenchelConjugate_convexIndicator]
  exact funext (supportFunction_unitBall_eq_dualNorm p)

theorem abs_conjugate_via_dualNorm :
    fenchelConjugate (fun x : ℝ => (↑|x| : EReal)) = convexIndicator (Set.Icc (-1) 1) := by
  have h := fenchelConjugate_vectorNorm (VectorNorm.euclidean ℝ)
  rw [dualNorm_euclidean] at h
  have he : {u | VectorNorm.euclidean ℝ u ≤ 1} = Set.Icc (-1) 1 := by
    ext u
    change |u| ≤ 1 ↔ -1 ≤ u ∧ u ≤ 1
    exact abs_le
  rw [he] at h
  exact h

theorem norm_endpoint :
    fenchelConjugate (fun x : ℝ => (↑|x| : EReal)) (-1) = 0 ∧
    fenchelConjugate (fun x : ℝ => (↑|x| : EReal)) 2 = ⊤ := by
  constructor
  · rw [abs_conjugate_via_dualNorm]
    norm_num
  · rw [fenchelConjugate_abs]
    norm_num

theorem quadratic_factor :
    fenchelConjugate (fun x : ℝ => ↑(‖x‖ ^ 2 : ℝ)) 2 = 1 ∧
    fenchelConjugate (fun x : ℝ => ↑(‖x‖ ^ 2 / 2 : ℝ)) 2 = (↑(2 : ℝ) : EReal) := by
  rw [fenchelConjugate_normSq, fenchelConjugate_halfNormSq]
  norm_num [Real.norm_eq_abs]

theorem halfNormSq_via_young [FiniteDimensional ℝ H] :
    fenchelConjugate (fun x : H => ↑(‖x‖ ^ 2 / 2 : ℝ)) =
      fun u => ↑(‖u‖ ^ 2 / 2 : ℝ) := by
  have h := fenchelConjugate_vectorNorm_rpow_div (VectorNorm.euclidean H)
    Real.HolderConjugate.two_two
  simp only [dualNorm_euclidean, Real.rpow_two] at h
  exact h

theorem cubic_l1_conjugate {ι : Type*} [Fintype ι] :
    fenchelConjugate (fun x : EuclideanSpace ℝ ι => ↑((∑ i, |x i|) ^ 3 / 3 : ℝ)) =
      fun u => ↑(‖u.ofLp‖ ^ (3 / 2 : ℝ) / (3 / 2) : ℝ) := by
  have hrs : Real.HolderConjugate 3 (3 / 2) := Real.holderConjugate_iff.mpr (by norm_num)
  have h := fenchelConjugate_vectorNorm_rpow_div (VectorNorm.l1 ι) hrs
  rw [dualNorm_l1] at h
  have he (a : ℝ) : a ^ (3 : ℝ) = a ^ 3 := by simp
  simp only [he] at h
  exact h

theorem cubic_not_self_conjugate :
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1
    fenchelConjugate (fun x : EuclideanSpace ℝ (Fin 1) => ↑((∑ i, |x i|) ^ 3 / 3 : ℝ)) u ≠
      ↑((∑ i, |u i|) ^ 3 / 3 : ℝ) := by
  intro u
  rw [cubic_l1_conjugate, Ne, EReal.coe_eq_coe_iff]
  norm_num [u, pi_norm_const]

end Optimlib.Examples.ConjugatePower

#print axioms Optimlib.fenchelConjugate_normSq
#print axioms Optimlib.fenchelConjugate_halfNormSq
#print axioms Optimlib.fenchelConjugate_vectorNorm
#print axioms Optimlib.fenchelConjugate_vectorNorm_rpow_div
#print axioms Optimlib.Examples.ConjugatePower.unitBall_indicator_conjugate
#print axioms Optimlib.Examples.ConjugatePower.abs_conjugate_via_dualNorm
#print axioms Optimlib.Examples.ConjugatePower.norm_endpoint
#print axioms Optimlib.Examples.ConjugatePower.quadratic_factor
#print axioms Optimlib.Examples.ConjugatePower.halfNormSq_via_young
#print axioms Optimlib.Examples.ConjugatePower.cubic_l1_conjugate
#print axioms Optimlib.Examples.ConjugatePower.cubic_not_self_conjugate
