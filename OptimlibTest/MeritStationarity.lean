/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section MeritStationarity

local notation "H" => fun i : Fin 2 => EuclideanSpace ℝ (Fin i.val)
local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × H i))

/-- Two equal nonzero constants have positive merit and zero gradient everywhere.
Their zero derivatives violate (36). -/
theorem socFBMerit_stationary_nonzero (c z : X) (hc : c ≠ 0) :
    let F := fun _ : X => c
    gradient (fun w => ∑ i, socFBMerit (F w i) (F w i)) z = 0 ∧
      0 < ∑ i, socFBMerit (F z i) (F z i) ∧
      ¬ ColumnMonotoneAdjoints (fderiv ℝ F z) (fderiv ℝ F z) := by
  intro F
  refine ⟨(hasGradientAt_const z (∑ i, socFBMerit (c i) (c i))).gradient, ?_, ?_⟩
  · refine lt_of_le_of_ne (sum_socFBMerit_nonneg (F z) (F z)) (Ne.symm ?_)
    rw [ne_eq, sum_socFBMerit_eq_zero_iff]
    exact fun h => hc (PiLp.ext fun i => inner_self_eq_zero.mp (h i).2.2)
  · intro h
    have hn := h c (-c) (by simp [F])
    rw [inner_neg_right, neg_nonneg] at hn
    exact (real_inner_self_pos.mpr hc).not_ge hn

/-- The chain rule takes the adjoint of an arbitrary first map and subtracts the
second partial gradient for the negative identity. -/
theorem socFBMerit_gradient_adjoint_sub (A : X →L[ℝ] X) (z : X) :
    gradient (fun w : X => ∑ i, socFBMerit (A w i) ((-w) i)) z =
      A.adjoint (socFBGradXBlocks (A z) (-z)) - socFBGradYBlocks (A z) (-z) := by
  have h := hasGradientAt_sum_socFBMerit (E := H) (z := z)
    A.hasFDerivAt (hasFDerivAt_id z).neg
  have hg := h.gradient
  rw [map_neg, ContinuousLinearMap.adjoint_id] at hg
  exact hg

/-- For equal invertible maps on a scalar block and a planar block, every
nonzero input admits the inverse-derivative descent direction. -/
theorem socFBMerit_descent_diagonal (D : X ≃L[ℝ] X) (z : X) (hz : z ≠ 0) :
    ⟪-D.symm (socFBGradXBlocks (D z) (D z)),
      gradient (fun w => ∑ i, socFBMerit (D w i) (D w i)) z⟫ < 0 := by
  have hd : HasFDerivAt D (D : X →L[ℝ] X) z := D.toContinuousLinearMap.hasFDerivAt
  have hm : ColumnMonotoneAdjoints (D : X →L[ℝ] X) D := by
    intro u v h
    have huv : u = v := by
      apply ext_inner_right ℝ
      intro x
      obtain ⟨y, rfl⟩ := D.surjective x
      change ⟪u, D.toContinuousLinearMap y⟫ = ⟪v, D.toContinuousLinearMap y⟫
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
        sub_eq_zero.mp h]
    rw [huv]
    exact real_inner_self_nonneg
  apply inner_gradient_sum_socFBMerit_neg (E := H) hd hd hm
  rw [ne_eq, gradient_sum_socFBMerit_eq_zero_iff hd hd hm, sum_socFBMerit_eq_zero_iff]
  intro h
  have hzero : D z = 0 := PiLp.ext fun i => inner_self_eq_zero.mp (h i).2.2
  exact hz (D.map_eq_zero_iff.mp hzero)

end MeritStationarity

end Optimlib.Examples

#print axioms Optimlib.ColumnMonotoneAdjoints
#print axioms Optimlib.socFBGradXBlocks
#print axioms Optimlib.socFBGradYBlocks
#print axioms Optimlib.hasGradientAt_sum_socFBMerit
#print axioms Optimlib.gradient_sum_socFBMerit_eq_zero_iff
#print axioms Optimlib.inner_gradient_sum_socFBMerit_neg
#print axioms Optimlib.Examples.socFBMerit_stationary_nonzero
#print axioms Optimlib.Examples.socFBMerit_gradient_adjoint_sub
#print axioms Optimlib.Examples.socFBMerit_descent_diagonal
