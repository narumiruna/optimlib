/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.QuadraticControl
public import Optimlib.Problem.QuadraticProgram
public import Optimlib.Problem.Reformulation
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Norm approximation, projection and regularized least squares

Squaring a residual norm preserves its minimizers. The values below distinguish
three distance scales, the constant in the quadratic objective and the factor
of two in the regularization convention.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y]

section Distance

variable (b : Y) (S : Set Y)

/-- Squaring is strictly increasing on the attainable distances. -/
theorem minimizers_sq_norm_sub :
    minimizers (fun y => ‖y - b‖ ^ 2) S = minimizers (fun y => ‖y - b‖) S := by
  apply minimizers_comp_strictMonoOn (φ := fun r => r ^ 2) (f := fun y => ‖y - b‖)
  rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h

theorem minimizers_norm_sub_eq_halfSquaredDist :
    minimizers (fun y => ‖y - b‖) S = minimizers (halfSquaredDist b) S := by
  rw [← minimizers_sq_norm_sub]
  exact (minimizers_comp_strictMonoOn (φ := fun r => r / 2) (f := fun y => ‖y - b‖ ^ 2)
    (S := S) fun _ _ _ _ h => div_lt_div_of_pos_right h two_pos).symm

variable [InnerProductSpace ℝ Y]

theorem minimizers_norm_sub_eq_quadraticObjective :
    minimizers (fun y => ‖y - b‖) S = minimizers (quadraticObjective (.id ℝ Y) b) S := by
  rw [minimizers_norm_sub_eq_halfSquaredDist, minimizers_quadraticObjective_id]

variable {S}

/-- The variational inequality certifies optimality for distance itself. -/
theorem mem_minimizers_norm_sub_iff (hc : Convex ℝ S) (p : Y) :
    p ∈ minimizers (fun y => ‖y - b‖) S ↔ p ∈ S ∧ ∀ w ∈ S, 0 ≤ ⟪p - b, w - p⟫ := by
  rw [minimizers_norm_sub_eq_halfSquaredDist, mem_minimizers_halfSquaredDist_iff hc]

theorem existsUnique_minimizer_norm_sub [CompleteSpace Y] (hne : S.Nonempty)
    (hcl : IsClosed S) (hc : Convex ℝ S) : ∃! p, p ∈ minimizers (fun y => ‖y - b‖) S := by
  rw [minimizers_norm_sub_eq_halfSquaredDist]
  exact existsUnique_nearestPoint hne hcl hc b

/-- At a nearest point all four values are finite, but the scales and offsets differ. -/
theorem optimalValues_of_mem_minimizers_norm_sub {b p : Y}
    (hp : p ∈ minimizers (fun y => ‖y - b‖) S) :
    optimalValue (fun y => ‖y - b‖) S = ↑‖p - b‖ ∧
    optimalValue (fun y => ‖y - b‖ ^ 2) S = ↑(‖p - b‖ ^ 2 : ℝ) ∧
    optimalValue (halfSquaredDist b) S = ↑(‖p - b‖ ^ 2 / 2 : ℝ) ∧
    optimalValue (quadraticObjective (.id ℝ Y) b) S = ↑(‖p - b‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 : ℝ) := by
  have hs : p ∈ minimizers (fun y => ‖y - b‖ ^ 2) S := by rwa [minimizers_sq_norm_sub]
  have hh : p ∈ minimizers (halfSquaredDist b) S := by
    rwa [← minimizers_norm_sub_eq_halfSquaredDist]
  have hq : p ∈ minimizers (quadraticObjective (.id ℝ Y) b) S := by
    rwa [minimizers_quadraticObjective_id]
  refine ⟨(mem_minimizers_iff_optimalValue.mp hp).2, (mem_minimizers_iff_optimalValue.mp hs).2,
    (mem_minimizers_iff_optimalValue.mp hh).2, ?_⟩
  rw [(mem_minimizers_iff_optimalValue.mp hq).2, EReal.coe_eq_coe_iff, norm_sub_sq_real,
    quadraticObjective, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, real_inner_comm b p]
  ring

end Distance

section FiniteRange

variable [NormedSpace ℝ U] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (A : U →L[ℝ] Y) (b : Y) [FiniteDimensional ℝ A.toLinearMap.range]

/-- Project onto the closed range and choose a preimage. The preimage need not be unique. -/
theorem minimizers_norm_residual_nonempty :
    (minimizers (fun x => ‖A x - b‖) univ).Nonempty := by
  let R := A.toLinearMap.range
  obtain ⟨y, hy, _⟩ := existsUnique_minimizer_norm_sub b ⟨0, R.zero_mem⟩
    R.isClosed_of_finiteDimensional R.convex
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy.1
  exact ⟨x, mem_univ x, isMinOn_iff.mpr fun z _ => hy.2 (A.toLinearMap.mem_range_self z)⟩

/-- For finite-dimensional range, a zero residual infimum gives an exact solution. -/
theorem optimalValue_norm_residual_eq_zero_iff :
    optimalValue (fun x => ‖A x - b‖) univ = 0 ↔ b ∈ A.toLinearMap.range := by
  obtain ⟨x, hx⟩ := minimizers_norm_residual_nonempty A b
  rw [(mem_minimizers_iff_optimalValue.mp hx).2, EReal.coe_eq_zero, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h => ⟨x, h⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h : ‖A x - b‖ ≤ ‖A z - b‖ := hx.2 (mem_univ z)
  rw [show A z = b from hz, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (h.antisymm (norm_nonneg _)))

end FiniteRange

section Regularization

variable [InnerProductSpace ℝ U] [InnerProductSpace ℝ Y] (A : U →L[ℝ] Y) (b : Y) (δ : ℝ)

/-- Regularized least squares without the factor `1/2`. -/
noncomputable def regularizedLeastSquares (x : U) : ℝ := ‖A x - b‖ ^ 2 + δ * ‖x‖ ^ 2

theorem regularizedLeastSquares_eq_two_mul_tikhonov (x : U) :
    regularizedLeastSquares A b δ x = 2 * tikhonov A b δ x := by
  unfold regularizedLeastSquares tikhonov quadraticTracking halfSquaredDist
  ring

theorem minimizers_regularizedLeastSquares (S : Set U) :
    minimizers (regularizedLeastSquares A b δ) S = minimizers (tikhonov A b δ) S := by
  have he : regularizedLeastSquares A b δ = (fun r => 2 * r) ∘ tikhonov A b δ :=
    funext (regularizedLeastSquares_eq_two_mul_tikhonov A b δ)
  rw [he]
  exact minimizers_comp_strictMonoOn fun _ _ _ _ h => mul_lt_mul_of_pos_left h two_pos

variable [CompleteSpace U] [CompleteSpace Y] {δ}

/-- The normal equation characterizes minimizers even at zero weight. -/
theorem mem_minimizers_regularizedLeastSquares_iff (hδ : 0 ≤ δ) (x : U) :
    x ∈ minimizers (regularizedLeastSquares A b δ) univ ↔
      A.adjoint (A x) + δ • x = A.adjoint b := by
  rw [minimizers_regularizedLeastSquares, mem_minimizers_tikhonov_iff A b hδ]

theorem existsUnique_regularizedLeastSquares (hδ : 0 < δ) :
    ∃! x, x ∈ minimizers (regularizedLeastSquares A b δ) univ := by
  rw [minimizers_regularizedLeastSquares]
  exact existsUnique_tikhonov A b hδ

end Regularization

section Matrix

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {δ : ℝ}

/-- Positive weight makes the normal matrix invertible without a rank assumption. -/
theorem isUnit_regularizedNormalMatrix (hδ : 0 < δ) : IsUnit (Aᵀ * A + δ • 1) := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self A) (PosDef.one.smul hδ)).isUnit

/-- The inverse formula in finite-dimensional Euclidean coordinates. -/
theorem minimizers_regularizedLeastSquares_matrix (b : EuclideanSpace ℝ m) (hδ : 0 < δ) :
    minimizers (regularizedLeastSquares A.toEuclideanLin.toContinuousLinearMap b δ) univ =
      {WithLp.toLp 2 ((Aᵀ * A + δ • 1)⁻¹ *ᵥ Aᵀ *ᵥ b.ofLp)} := by
  classical
  let _ := (isUnit_regularizedNormalMatrix A hδ).invertible
  let v := (Aᵀ * A + δ • 1)⁻¹ *ᵥ Aᵀ *ᵥ b.ofLp
  have hv : (Aᵀ * A + δ • 1) *ᵥ v = Aᵀ *ᵥ b.ofLp := by
    unfold v
    rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
  rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hv
  have hm : WithLp.toLp 2 v ∈
      minimizers (regularizedLeastSquares A.toEuclideanLin.toContinuousLinearMap b δ) univ := by
    rw [mem_minimizers_regularizedLeastSquares_iff _ _ hδ.le,
      ← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    exact (WithLp.ofLp_injective 2) hv
  exact eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ hx =>
    (existsUnique_regularizedLeastSquares _ _ hδ).unique hx hm⟩

end Matrix

end Optimlib
