/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- For `x₁ + x₂ = 2`, the nonnegative vector `(1, 1)` rules out a separating vector. -/
theorem farkas_primal_certificate :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => 1)
    let A := innerSL ℝ v
    (0 ≤ v ∧ A v = 2) ∧ ¬ ∃ y, 0 ≤ A.adjoint y ∧ ⟪(2 : ℝ), y⟫ < 0 := by
  intro v A
  have hv : 0 ≤ v ∧ A v = 2 := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    unfold A
    rw [innerSL_apply_apply, PiLp.inner_apply]
    norm_num [Real.inner_apply, v]
  exact ⟨hv, (xor_iff_iff_not.mp (farkas A 2)).mp ⟨v, hv⟩⟩

/-- For `x₁ + x₂ = -1`, the scalar `1` certifies infeasibility. -/
theorem farkas_dual_certificate :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => 1)
    let A := innerSL ℝ v
    (0 ≤ A.adjoint 1 ∧ ⟪(-1 : ℝ), (1 : ℝ)⟫ < 0) ∧ ¬ ∃ x, 0 ≤ x ∧ A x = -1 := by
  intro v A
  have hy : 0 ≤ A.adjoint 1 ∧ ⟪(-1 : ℝ), (1 : ℝ)⟫ < 0 := by
    constructor
    · unfold A
      rw [ContinuousLinearMap.adjoint_innerSL_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      exact fun _ => zero_le_one
    · norm_num [Real.inner_apply]
  exact ⟨hy, (xor_iff_not_iff'.mp (farkas A (-1))).mpr ⟨1, hy⟩⟩

/-- A weak inequality would make zero a spurious certificate, even for feasible systems. -/
theorem farkas_weak_certificate_counterexample {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    (∃ x, 0 ≤ x ∧ A x = 0) ∧ (∃ y, 0 ≤ A.adjoint y ∧ ⟪(0 : ℝ), y⟫ ≤ 0) :=
  ⟨⟨0, le_rfl, map_zero A⟩, ⟨0, by simp, by simp⟩⟩

end Optimlib.Examples

#print axioms Optimlib.isClosed_pointedCone_hull
#print axioms Optimlib.isClosed_of_fg_pointedCone
#print axioms Optimlib.isClosed_image_nonneg
#print axioms Optimlib.farkas_iff
#print axioms Optimlib.farkas
#print axioms Optimlib.Examples.farkas_primal_certificate
#print axioms Optimlib.Examples.farkas_dual_certificate
#print axioms Optimlib.Examples.farkas_weak_certificate_counterexample
