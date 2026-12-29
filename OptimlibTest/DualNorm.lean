import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.DualNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem euclidean_support_unitBall (u : H) :
    supportFunction {x : H | ‖x‖ ≤ 1} u = (‖u‖ : EReal) := by
  have h := supportFunction_unitBall_eq_dualNorm (VectorNorm.euclidean H) u
  rw [dualNorm_euclidean] at h
  exact h

theorem support_dual_unitBall (p : VectorNorm H) (x : H) :
    supportFunction {u | dualNorm p u ≤ 1} x = (p x : EReal) := by
  rw [supportFunction_unitBall_eq_dualNorm, dualNorm_dualNorm]

variable {ι : Type*} [Fintype ι]

theorem l1_linfty_bound (u x : EuclideanSpace ℝ ι) :
    |⟪u, x⟫| ≤ ‖u.ofLp‖ * ∑ i, |x i| := by
  have h := abs_inner_le_dualNorm_mul (VectorNorm.l1 ι) u x
  rw [dualNorm_l1] at h
  exact h

theorem linfty_attains_l1 (u : EuclideanSpace ℝ ι) :
    ∃ x : EuclideanSpace ℝ ι, ‖x.ofLp‖ ≤ 1 ∧ ⟪u, x⟫ = ∑ i, |u i| := by
  have h := exists_inner_eq_dualNorm (VectorNorm.linfty ι) u
  rw [dualNorm_linfty] at h
  exact h

theorem l1_not_self_dual :
    dualNorm (VectorNorm.l1 (Fin 2)) ≠ VectorNorm.l1 (Fin 2) := by
  rw [dualNorm_l1]
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 1
  have he : ‖x.ofLp‖ = ∑ i, |x i| := DFunLike.congr_fun h x
  norm_num [x, pi_norm_const] at he

theorem zero_dimension_attainment_without_sphere :
    (∃ x : EuclideanSpace ℝ (Fin 0), ‖x.ofLp‖ ≤ 1 ∧ ⟪0, x⟫ = 0) ∧
    ¬ ∃ x : EuclideanSpace ℝ (Fin 0), ‖x.ofLp‖ = 1 := by
  refine ⟨by simpa using linfty_attains_l1 (0 : EuclideanSpace ℝ (Fin 0)), ?_⟩
  rintro ⟨x, hx⟩
  rw [Subsingleton.elim x.ofLp 0, norm_zero] at hx
  exact zero_ne_one hx

end Optimlib.Examples.DualNorm

#print axioms Optimlib.VectorNorm
#print axioms Optimlib.VectorNorm.ext
#print axioms Optimlib.VectorNorm.isCompact_unitBall
#print axioms Optimlib.VectorNorm.euclidean
#print axioms Optimlib.dualNorm
#print axioms Optimlib.dualNorm_le_iff
#print axioms Optimlib.exists_inner_eq_dualNorm
#print axioms Optimlib.supportFunction_unitBall_eq_dualNorm
#print axioms Optimlib.abs_inner_le_dualNorm_mul
#print axioms Optimlib.dualNorm_dualNorm
#print axioms Optimlib.dualNorm_euclidean
#print axioms Optimlib.VectorNorm.linfty
#print axioms Optimlib.VectorNorm.l1
#print axioms Optimlib.dualNorm_linfty
#print axioms Optimlib.dualNorm_l1
#print axioms Optimlib.Examples.DualNorm.euclidean_support_unitBall
#print axioms Optimlib.Examples.DualNorm.support_dual_unitBall
#print axioms Optimlib.Examples.DualNorm.l1_linfty_bound
#print axioms Optimlib.Examples.DualNorm.linfty_attains_l1
#print axioms Optimlib.Examples.DualNorm.l1_not_self_dual
#print axioms Optimlib.Examples.DualNorm.zero_dimension_attainment_without_sphere
