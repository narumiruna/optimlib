/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# The same spectral test on three concrete cones

Only the two projection results already proved for Lorentz cones and PSD
matrices are used to infer strong semismoothness of the positive parts.
-/

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib.Examples.SymmetricModels

section Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem soc_parts (x y : WithLp 2 (ℝ × E)) :
    socPosPart (x - y) = x ∧ socPosPart (-(x - y)) = y ↔
      (x, y) ∈ socComplementaritySet E := by
  have h := (socJordanProduct_isJordanProduct E).spectralParts_iff
    (z := x - y) (x := x) (y := y)
  rw [and_iff_right rfl, ← soc_mem_complementarity_iff,
    ← IsJordanProduct.coneProjection_squareCone, ← IsJordanProduct.coneProjection_squareCone,
    soc_coneProjection_squareCone, soc_coneProjection_squareCone] at h
  exact h

theorem soc_regular (x : WithLp 2 (ℝ × E)) : StronglySemismoothAt socPosPart x := by
  have he : coneProjection (secondOrderCone E) = socPosPart :=
    funext coneProjection_secondOrderCone_eq_socPosPart
  rw [← he]
  exact stronglySemismoothAt_socProjection x

theorem soc_degree (x : WithLp 2 (ℝ × E))
    (hx : x ∈ interior (secondOrderCone E : Set (WithLp 2 (ℝ × E)))) :
    (2 : ℝ) = 2 * ‖socUnit E‖ ^ 2 := by
  have hc := socLogBarrier_conicBarrier E
  rw [← soc_squareCone] at hc
  exact hc.degree_eq_of_spectralGradient (socJordanProduct_isJordanProduct E)
    (by rwa [soc_squareCone]) (gradient_socLogBarrier_eq_spectralMap hx)

theorem scalar_axis :
    (socJordanProduct_isJordanProduct ℝ).jordanTrace (socUnit ℝ) = 2 ∧
      (socJordanProduct_isJordanProduct (EuclideanSpace ℝ (Fin 0))).jordanTrace
        (socUnit (EuclideanSpace ℝ (Fin 0))) = 1 := by
  rw [soc_jordanTrace, soc_jordanTrace_scalar]
  norm_num [socUnit]

theorem lorentz_sign :
    socPosPart (WithLp.toLp 2 ((1 : ℝ), (3 : ℝ))) = WithLp.toLp 2 (2, 2) := by
  rw [socPosPart_of_middle] <;>
    norm_num [NormedSpace.normalize, WithLp.ext_iff, Prod.ext_iff]

end Lorentz

section MatrixPart

open SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psd_parts {x y : SymmetricMatrix ι} (hx : x ∈ positiveSemidefiniteCone ι)
    (hy : y ∈ positiveSemidefiniteCone ι) :
    (x - y).posPart = x ∧ (-(x - y)).posPart = y ↔ x.toMatrix * y.toMatrix = 0 := by
  have h := (jordanProduct_isJordanProduct ι).spectralParts_iff
    (z := x - y) (x := x) (y := y)
  rwa [and_iff_right rfl, squareCone_eq_positiveSemidefiniteCone, and_iff_right hx,
    and_iff_right hy, jordanProduct_eq_zero_iff_mul_eq_zero hx hy,
    spectralMap_posPart, spectralMap_posPart] at h

theorem psd_regular (X : SymmetricMatrix ι) :
    StronglySemismoothAt SymmetricMatrix.posPart X := by
  have he : coneProjection (positiveSemidefiniteCone ι) = SymmetricMatrix.posPart :=
    funext coneProjection_positiveSemidefiniteCone_eq_posPart
  rw [← he]
  exact stronglySemismoothAt_psdProjection X

/-- The negative eigenvalue is removed, not replaced by its magnitude. -/
theorem matrix_sign (Z : SymmetricMatrix (Fin 2))
    (hZ : Z.toMatrix = !![1, 3; 3, 1]) :
    Z.posPart.toMatrix = !![2, 2; 2, 2] ∧ (-Z).posPart.toMatrix = !![1, -1; -1, 1] := by
  let g (v : Fin 2 → ℝ) : SymmetricMatrix (Fin 2) :=
    ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
  let X := (2 : ℝ) • g ![1, 1]
  let Y := g ![1, -1]
  have hp : X ∈ positiveSemidefiniteCone (Fin 2) :=
    (Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hn : Y ∈ positiveSemidefiniteCone (Fin 2) := Matrix.posSemidef_vecMulVec_self_star _
  have hp' : X.toMatrix = !![2, 2; 2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, g, Matrix.vecMulVec_apply]
  have hn' : Y.toMatrix = !![1, -1; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y, g, Matrix.vecMulVec_apply]
  have he : Z = X - Y := by
    apply SymmetricMatrix.ext
    rw [hZ, toMatrix_sub, hp', hn']
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨h₁, h₂⟩ := (psd_parts hp hn).mpr (by
    rw [hp', hn']
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  rw [he, h₁, h₂, hp', hn']
  exact ⟨rfl, rfl⟩

end MatrixPart

theorem orthant_parts {ι : Type*} [Fintype ι] {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ nonnegOrthant ι) :
    (x - y)⁺ = x ∧ (-(x - y))⁺ = y ↔ ∀ i, x i * y i = 0 := by
  have h := (orthantJordanProduct_isJordanProduct ι).spectralParts_iff
    (z := x - y) (x := x) (y := y)
  rwa [and_iff_right rfl, ← IsJordanProduct.coneProjection_squareCone,
    ← IsJordanProduct.coneProjection_squareCone, orthant_coneProjection_squareCone,
    orthant_coneProjection_squareCone, orthant_squareCone, and_iff_right hx, and_iff_right hy,
    orthantJordanProduct_eq_zero_iff] at h

theorem product_only_fails :
    let x : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    orthantJordanProduct x 0 = 0 ∧ (x - 0)⁺ ≠ x := by
  intro x
  refine ⟨(orthantJordanProduct_eq_zero_iff _ _).mpr (by simp), ?_⟩
  intro he
  have h : 0 ≤ x := he ▸ posPart_nonneg (x - 0)
  have hn : (0 : ℝ) ≤ x 0 := h 0
  norm_num [x] at hn

end Optimlib.Examples.SymmetricModels

#print axioms Optimlib.IsJordanProduct.spectralParts_iff
#print axioms Optimlib.IsJordanProduct.inner_spectralMap_inv
#print axioms Optimlib.ConicBarrier.degree_eq_of_spectralGradient
#print axioms Optimlib.Examples.SymmetricModels.soc_parts
#print axioms Optimlib.Examples.SymmetricModels.soc_regular
#print axioms Optimlib.Examples.SymmetricModels.soc_degree
#print axioms Optimlib.Examples.SymmetricModels.scalar_axis
#print axioms Optimlib.Examples.SymmetricModels.lorentz_sign
#print axioms Optimlib.Examples.SymmetricModels.psd_parts
#print axioms Optimlib.Examples.SymmetricModels.psd_regular
#print axioms Optimlib.Examples.SymmetricModels.matrix_sign
#print axioms Optimlib.Examples.SymmetricModels.orthant_parts
#print axioms Optimlib.Examples.SymmetricModels.product_only_fails
