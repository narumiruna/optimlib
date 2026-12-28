/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)
local notation "P" => coneProjection (secondOrderCone ℝ)
local notation "Ray" => EuclideanSpace ℝ (Fin 0)

theorem jordanProduct_boundary_pair :
    socJordanProduct (vec (1, 1)) (vec (1, -1)) = 0 := by
  apply WithLp.ofLp_injective
  norm_num [socJordanProduct, Real.inner_apply]

theorem jordanSquare_negative_scalar : socSquare (vec (-2, 1)) = vec (5, -4) := by
  apply WithLp.ofLp_injective
  norm_num [socSquare, socJordanProduct, Real.inner_apply]

/-- Squaring reverses the order of two negative spectral values. -/
theorem spectralSquare_reversed :
    let x := vec (-2, 1)
    let z := socSpectralMap (fun t => t ^ 2) x
    socLambdaMin x = -3 ∧ socLambdaMax x = -1 ∧ socLambdaMin z = 1 ∧ socLambdaMax z = 9 := by
  norm_num [socSpectralMap_sq, jordanSquare_negative_scalar, socLambdaMin, socLambdaMax,
    Real.norm_eq_abs]

/-- Two opposite spectral values coalesce on the scalar axis. -/
theorem spectralSquare_repeated :
    let z := socSpectralMap (fun t => t ^ 2) (vec (0, 1))
    z = socUnit ℝ ∧ socLambdaMin z = 1 ∧ socLambdaMax z = 1 := by
  have h : socSquare (vec (0, 1)) = socUnit ℝ := by
    apply WithLp.ofLp_injective
    norm_num [socSquare, socJordanProduct, Real.inner_apply, socUnit]
  simp [socSpectralMap_sq, h, socLambdaMin, socLambdaMax, socUnit]

/-- Spectral calculus on the scalar ray needs no unit vector. -/
theorem spectralMap_fin_zero (f : ℝ → ℝ) (z : WithLp 2 (ℝ × Ray)) :
    socSpectralMap f z = WithLp.toLp 2 (f z.fst, 0) :=
  socSpectralMap_of_snd_eq_zero _ _ (Subsingleton.elim _ _)

theorem projection_vector_axis : P (vec (0, 2)) = vec (1, 1) ∧ P (-vec (0, 2)) = vec (1, -1) := by
  constructor <;> rw [coneProjection_secondOrderCone_eq_socPosPart,
    socPosPart_of_middle (by norm_num [Real.norm_eq_abs]) (by norm_num [Real.norm_eq_abs])] <;>
    apply WithLp.ofLp_injective <;> norm_num [NormedSpace.normalize, Real.norm_eq_abs]

/-- Unequal magnitudes distinguish projection of the negative from negation of the projection. -/
theorem projection_asymmetric : P (vec (1, 3)) = vec (2, 2) ∧ P (-vec (1, 3)) = vec (1, -1) := by
  rw [coneProjection_secondOrderCone_eq_socPosPart, coneProjection_secondOrderCone_neg_eq_socNegPart]
  constructor <;> apply WithLp.ofLp_injective <;>
    norm_num [socPosPart, socNegPart, socSpectralMap, socLambdaMin, socLambdaMax, socFrameMin,
      socFrameMax, NormedSpace.normalize, Real.norm_eq_abs]

theorem projection_boundaries :
    P 0 = 0 ∧ P (vec (1, 1)) = vec (1, 1) ∧ P (vec (-1, 1)) = 0 := by
  simp only [coneProjection_secondOrderCone_eq_socPosPart]
  exact ⟨socPosPart_of_mem (by simp), socPosPart_of_mem (by simp),
    socPosPart_of_neg_mem (by simp)⟩

theorem jordanSqrt_square_neg_unit : socJordanSqrt (socSquare (-socUnit ℝ)) = socUnit ℝ := by
  rw [socJordanSqrt_socSquare, socPosPart, socNegPart,
    socSpectralMap_of_snd_eq_zero _ _ (by simp [socUnit]),
    socSpectralMap_of_snd_eq_zero _ _ (by simp [socUnit])]
  norm_num [socUnit]

theorem fb_complementary : socFischerBurmeister (vec (1, 1)) (vec (1, -1)) = 0 := by
  rw [socFischerBurmeister_eq_zero_iff]
  norm_num [WithLp.prod_inner_apply, Real.inner_apply]

theorem fb_noncomplementary : socFischerBurmeister (socUnit ℝ) (socUnit ℝ) ≠ 0 := by
  simp [socFischerBurmeister_eq_zero_iff, socUnit]

/-- Orthogonality does not suffice outside the cone. The sign of FB matters here. -/
theorem fb_negative_unit : socFischerBurmeister (-socUnit ℝ) 0 = (2 : ℝ) • socUnit ℝ := by
  rw [socFischerBurmeister, show socSquare (0 : V) = 0 by simp [socSquare, socJordanProduct],
    add_zero, jordanSqrt_square_neg_unit, add_zero, sub_neg_eq_add, two_smul]

theorem fb_fin_zero (a b : ℝ) :
    socFischerBurmeister (WithLp.toLp 2 (a, (0 : Ray))) (WithLp.toLp 2 (b, 0)) =
      WithLp.toLp 2 (Real.sqrt (a ^ 2 + b ^ 2) - a - b, 0) := by
  rw [socFischerBurmeister, socJordanSqrt, spectralMap_fin_zero]
  apply WithLp.ofLp_injective
  simp [sub_add_eq_sub_sub]

/-- The implicit projection and the explicit positive part give the same FB zero test. -/
theorem fb_projection_posPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x y : WithLp 2 (ℝ × E)) :
    (socFischerBurmeister x y = 0 ↔ coneProjection (secondOrderCone E) (x - y) = x) ∧
    (coneProjection (secondOrderCone E) (x - y) = x ↔ socPosPart (x - y) = x) := by
  exact ⟨socFischerBurmeister_eq_zero_iff_projection x y, by
    rw [coneProjection_secondOrderCone_eq_socPosPart]⟩

section Derivatives

theorem projection_deriv_interior (d : V) :
    HasDerivWithinAt (fun h : ℝ => P (socUnit ℝ + h • d)) d (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  simp [socProjectionDirectionalDeriv, socUnit]

theorem projection_deriv_negative_interior (d : V) :
    HasDerivWithinAt (fun h : ℝ => P (-socUnit ℝ + h • d)) 0 (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  norm_num [socProjectionDirectionalDeriv, socUnit]

theorem projection_deriv_origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (d : WithLp 2 (ℝ × E)) :
    HasDerivWithinAt (fun h : ℝ => coneProjection (secondOrderCone E) (h • d))
      (coneProjection (secondOrderCone E) d) (Set.Ici 0) 0 := by
  simpa [socProjectionDirectionalDeriv, coneProjection_secondOrderCone_eq_socPosPart] using
    hasDerivWithinAt_socProjection 0 d

theorem projection_deriv_zero_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : WithLp 2 (ℝ × E)) : socProjectionDirectionalDeriv x 0 = 0 := by
  have h := (hasDerivWithinAt_socProjection x 0).derivWithin (uniqueDiffWithinAt_Ici 0)
  simpa using h.symm

theorem projection_deriv_positive_boundary_out :
    HasDerivWithinAt (fun h : ℝ => P (vec (1, 1) + h • (-socUnit ℝ)))
      (vec (-1/2, -1/2)) (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  apply WithLp.ofLp_injective
  norm_num [socProjectionDirectionalDeriv, socUnit, socFrameMin, NormedSpace.normalize]

theorem projection_deriv_positive_boundary_in :
    HasDerivWithinAt (fun h : ℝ => P (vec (1, 1) + h • socUnit ℝ)) (socUnit ℝ) (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  norm_num [socProjectionDirectionalDeriv, socUnit, NormedSpace.normalize]

theorem projection_deriv_negative_boundary_in :
    HasDerivWithinAt (fun h : ℝ => P (vec (-1, 1) + h • socUnit ℝ))
      (vec (1/2, 1/2)) (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  apply WithLp.ofLp_injective
  norm_num [socProjectionDirectionalDeriv, socUnit, socFrameMax, NormedSpace.normalize]

theorem projection_deriv_negative_boundary_out :
    HasDerivWithinAt (fun h : ℝ => P (vec (-1, 1) + h • (-socUnit ℝ))) 0 (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  norm_num [socProjectionDirectionalDeriv, socUnit, NormedSpace.normalize]

-- Here the vector component is itself the Euclidean plane with the ℓ² norm.
local notation "pt" => (WithLp.toLp 2 : ℝ × V → WithLp 2 (ℝ × V))
local notation "P₃" => coneProjection (secondOrderCone V)

theorem projection_deriv_positive_tangent :
    HasDerivWithinAt (fun h : ℝ => P₃ (pt (1, vec (1, 0)) + h • pt (0, vec (0, 1))))
      (pt (0, vec (0, 1))) (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  norm_num [socProjectionDirectionalDeriv, NormedSpace.normalize, WithLp.prod_norm_eq_of_L2,
    WithLp.prod_inner_apply]

theorem projection_deriv_negative_tangent :
    HasDerivWithinAt (fun h : ℝ => P₃ (pt (-1, vec (1, 0)) + h • pt (0, vec (0, 1))))
      0 (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  norm_num [socProjectionDirectionalDeriv, NormedSpace.normalize, WithLp.prod_norm_eq_of_L2,
    WithLp.prod_inner_apply]

/-- In the middle region only the change in the normalized vector contributes. -/
theorem projection_deriv_transverse :
    HasDerivWithinAt (fun h : ℝ => P₃ (pt (0, vec (1, 0)) + h • pt (0, vec (0, 1))))
      (pt (0, vec (0, 1/2))) (Set.Ici 0) 0 := by
  apply (hasDerivWithinAt_socProjection _ _).congr_deriv
  apply WithLp.ofLp_injective
  norm_num [socProjectionDirectionalDeriv, NormedSpace.normalize, WithLp.prod_norm_eq_of_L2,
    WithLp.prod_inner_apply]
  apply WithLp.ofLp_injective
  norm_num

/-- Taking the scalar coordinate in dimension one recovers the right derivative of `max`. -/
theorem projection_deriv_fin_zero (t a : ℝ) :
    HasDerivWithinAt (fun h : ℝ => max (t + h * a) 0)
      (if 0 < t then a else if t < 0 then 0 else max a 0) (Set.Ici 0) 0 := by
  have h := hasDerivWithinAt_socProjection (WithLp.toLp 2 (t, (0 : Ray))) (WithLp.toLp 2 (a, 0))
  have hf := (WithLp.fstL 2 ℝ ℝ Ray).hasFDerivAt.comp_hasDerivWithinAt 0 h
  simpa [Function.comp_def, coneProjection_secondOrderCone_eq_socPosPart,
    socProjectionDirectionalDeriv, socPosPart, spectralMap_fin_zero, apply_ite WithLp.fst] using hf

end Derivatives

end Optimlib.Examples
