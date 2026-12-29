/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Transport in the PSD cone and loss of invertibility on its boundary
-/

set_option autoImplicit false

noncomputable section

namespace Optimlib.Examples.Homogeneity

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "J" => jordanProduct_isJordanProduct (Fin 2)

/-- A two-by-two diagonal matrix. -/
def diag (s t : ℝ) : S := ofMatrix _ (Matrix.isHermitian_diagonal ![s, t])

/-- The rank-one matrix with every entry equal to one. -/
def ones : S := ofMatrix _
  (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℝ))).isHermitian

theorem ones_mem : ones ∈ K := Matrix.posSemidef_vecMulVec_self_star _

/-- An indefinite multiplier still takes a nondiagonal square to a square. -/
theorem indefinite_image :
    let a := diag 1 (-2)
    a ∉ K ∧ -a ∉ K ∧ (J).quadraticRepresentation a ones ∈ K ∧
      ((J).quadraticRepresentation a ones).toMatrix = !![1, -2; -2, 4] := by
  intro a
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [a, diag, Matrix.posSemidef_diagonal_iff]
  · intro ha
    have hn := ((mem_positiveSemidefiniteCone _).mp ha).diag_nonneg (i := 0)
    norm_num [a, diag] at hn
  · have hm : ones ∈ (J).squareCone := by rw [squareCone_eq_positiveSemidefiniteCone]; exact ones_mem
    simpa only [squareCone_eq_positiveSemidefiniteCone] using
      (J).quadraticRepresentation_mem_squareCone a hm
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [toMatrix_quadraticRepresentation, a, diag, ones, Matrix.vecMulVec_apply]

/-- The transport from `diag(4,1)` to `[[5,4],[4,5]]` tests the order of the factors
on the boundary projector `diag(1,0)`. The two interior points do not commute. -/
theorem noncommuting_transport :
    let x := diag 4 1
    let y := 1 + (4 : ℝ) • ones
    x ∈ interior (K : Set S) ∧ y ∈ interior (K : Set S) ∧
    x.toMatrix * y.toMatrix ≠ y.toMatrix * x.toMatrix ∧
    ∃ A : S ≃ₗ[ℝ] S, A '' (K : Set S) = K ∧ A x = y ∧
      (A (diag 1 0)).toMatrix = !![1, 1 / 2; 1 / 2, 1 / 4] := by
  intro x y
  have hx : x ∈ interior (K : Set S) := by
    rw [mem_interior_positiveSemidefiniteCone_iff]
    norm_num [x, diag, Matrix.posDef_diagonal_iff]
  have hy : y ∈ interior (K : Set S) := by
    rw [mem_interior_positiveSemidefiniteCone_iff]
    exact Matrix.PosDef.one.add_posSemidef
      (((mem_positiveSemidefiniteCone _).mp ones_mem).smul (by norm_num : (0 : ℝ) ≤ 4))
  have hx' : x ∈ interior ((J).squareCone : Set S) := by
    rwa [squareCone_eq_positiveSemidefiniteCone]
  have hy' : y ∈ interior ((J).squareCone : Set S) := by
    rwa [squareCone_eq_positiveSemidefiniteCone]
  refine ⟨hx, hy, ?_, (J).squareConeEquiv hx' hy', ?_, (J).squareConeEquiv_apply_self hx' hy', ?_⟩
  · intro he
    have h := congrArg (fun A => A 0 1) he
    norm_num [x, y, diag, ones, Matrix.vecMulVec_apply] at h
  · simpa only [squareCone_eq_positiveSemidefiniteCone] using (J).squareConeEquiv_image hx' hy'
  have hr : (J).spectralMap Real.sqrt x = diag 2 1 := by
    rw [spectralMap_sqrt, sqrt_eq_iff (interior_subset hx)]
    refine ⟨by norm_num [diag, Matrix.posSemidef_diagonal_iff], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [x, diag, Matrix.diagonal_apply]
  have hs : (J).spectralMap Real.sqrt y = 1 + ones := by
    rw [spectralMap_sqrt, sqrt_eq_iff (interior_subset hy)]
    refine ⟨add_mem Matrix.PosSemidef.one ones_mem, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [y, ones, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  have hp : (J).quadraticRepresentation ((J).spectralMap Real.sqrt x) (diag (1 / 4) 0) =
      diag 1 0 := by
    rw [hr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [toMatrix_quadraticRepresentation, diag, Matrix.diagonal_apply]
  rw [(J).squareConeEquiv_apply, ← hp,
    ← mul_apply_eq_comp _ ((J).quadraticRepresentation ((J).spectralMap Real.sqrt x)),
    ((J).quadraticRepresentation_sqrt_inverse hx').1, one_apply_eq_self, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toMatrix_quadraticRepresentation, diag, ones, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- At `diag(1,0)` the square-root representation kills a nonzero projector. No
left inverse exists, and the image is a proper subset of the closed cone. -/
theorem singular_no_inverse :
    let x := diag 1 0
    let q := diag 0 1
    let A := (J).quadraticRepresentation ((J).spectralMap Real.sqrt x)
    x ∈ K ∧ x ∉ interior (K : Set S) ∧ q ≠ 0 ∧ A q = 0 ∧
      (∀ B : Module.End ℝ S, B * A ≠ 1) ∧ A '' (K : Set S) ⊂ (K : Set S) := by
  intro x q A
  have hx : x ∈ K := by norm_num [x, diag, Matrix.posSemidef_diagonal_iff]
  have hq : q ≠ 0 := by
    intro h
    have he := congrArg (fun z : S => z.toMatrix 1 1) h
    norm_num [q, diag] at he
  have hr : (J).spectralMap Real.sqrt x = x := by
    rw [spectralMap_sqrt, sqrt_eq_iff hx]
    refine ⟨hx, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [x, diag, Matrix.diagonal_apply]
  have hz : A q = 0 := by
    rw [show A = (J).quadraticRepresentation x from congrArg (J).quadraticRepresentation hr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [toMatrix_quadraticRepresentation, x, q, diag, Matrix.diagonal_apply]
  refine ⟨hx, ?_, hq, hz, ?_, ?_⟩
  · rw [mem_interior_positiveSemidefiniteCone_iff]
    norm_num [x, diag, Matrix.posDef_diagonal_iff]
  · intro B hB
    have he := LinearMap.congr_fun hB q
    rw [mul_apply_eq_comp, hz, map_zero, one_apply_eq_self] at he
    exact hq he.symm
  · have hsub := (J).quadraticRepresentation_image_subset ((J).spectralMap Real.sqrt x)
    rw [squareCone_eq_positiveSemidefiniteCone] at hsub
    refine (Set.ssubset_iff_of_subset hsub).mpr ⟨q, ?_, ?_⟩
    · norm_num [q, diag, Matrix.posSemidef_diagonal_iff]
    · rintro ⟨z, _, he⟩
      rw [hr] at he
      have hh := congrArg (fun u : S => u.toMatrix 1 1) he
      norm_num [toMatrix_quadraticRepresentation, x, q, diag] at hh

/-- No positive dimension hypothesis is needed for homogeneity. -/
theorem empty_transport :
    let h := jordanProduct_isJordanProduct (Fin 0)
    ∃ A : SymmetricMatrix (Fin 0) ≃ₗ[ℝ] SymmetricMatrix (Fin 0),
      A '' (h.squareCone : Set _) = h.squareCone ∧ A 0 = 0 := by
  intro h
  have he : (0 : SymmetricMatrix (Fin 0)) = 1 := by
    ext i j
    exact Fin.elim0 i
  have hm : (0 : SymmetricMatrix (Fin 0)) ∈ interior (h.squareCone : Set _) :=
    he.symm ▸ h.unit_mem_interior_squareCone
  exact h.squareCone_homogeneous hm hm

end Optimlib.Examples.Homogeneity

#print axioms Optimlib.IsJordanProduct.Primitive.finrank_quadraticRepresentation_le_one
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.subsingleton_support_of_finrank_le_one
#print axioms Optimlib.IsJordanProduct.Primitive.quadraticRepresentation_mem_squareCone
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_mem_squareCone
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_image_subset
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_sqrt_inverse
#print axioms Optimlib.IsJordanProduct.squareConeSqrtEquiv
#print axioms Optimlib.IsJordanProduct.squareConeSqrtEquiv_apply_unit
#print axioms Optimlib.IsJordanProduct.squareConeEquiv
#print axioms Optimlib.IsJordanProduct.squareConeEquiv_apply
#print axioms Optimlib.IsJordanProduct.squareConeEquiv_symm
#print axioms Optimlib.IsJordanProduct.squareConeEquiv_image
#print axioms Optimlib.IsJordanProduct.squareConeEquiv_apply_self
#print axioms Optimlib.IsJordanProduct.squareCone_homogeneous
#print axioms Optimlib.Examples.Homogeneity.diag
#print axioms Optimlib.Examples.Homogeneity.ones
#print axioms Optimlib.Examples.Homogeneity.ones_mem
#print axioms Optimlib.Examples.Homogeneity.indefinite_image
#print axioms Optimlib.Examples.Homogeneity.noncommuting_transport
#print axioms Optimlib.Examples.Homogeneity.singular_no_inverse
#print axioms Optimlib.Examples.Homogeneity.empty_transport
