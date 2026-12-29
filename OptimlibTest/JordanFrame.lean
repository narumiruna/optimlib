/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Operator identities and nontrivial Peirce subspaces
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.JordanFrame

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
private theorem J : IsJordanProduct (jordanProduct (ι := Fin 2)) 1 :=
  jordanProduct_isJordanProduct _

noncomputable def c : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 0])

noncomputable def flip : S :=
  ofMatrix !![0, 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem idempotent : jordanProduct c c = c := by
  apply SymmetricMatrix.ext
  rw [toMatrix_jordanProduct_self]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [c, Matrix.diagonal_apply, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem half : flip ∈ J.peirce c (1 / 2) ∧ flip ≠ 0 := by
  have he : flip.toMatrix = !![0, 1; 1, 0] := rfl
  refine ⟨J.mem_peirce.mpr ?_, fun h => ?_⟩
  · apply SymmetricMatrix.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [he, c, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · have := congrArg (fun x : S => x.toMatrix 0 1) h
    norm_num [he] at this

theorem separated :
    J.peirceZero c flip = 0 ∧ J.peirceHalf c flip = flip ∧ J.peirceOne c flip = 0 :=
  J.peirce_unique (Submodule.zero_mem _) half.1 (Submodule.zero_mem _) (by simp)

theorem square_leaves_half :
    jordanProduct flip flip = 1 ∧ J.peirceHalf c (jordanProduct flip flip) = 0 := by
  refine ⟨?_, J.peirceHalf_prod_eq_zero idempotent half.1 half.1⟩
  apply SymmetricMatrix.ext
  rw [toMatrix_jordanProduct_self]
  have he : flip.toMatrix = !![0, 1; 1, 0] := rfl
  rw [he, toMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem cyclic (z : S) :
    ⁅J.leftMul c, J.leftMul (jordanProduct flip z)⁆ +
      ⁅J.leftMul flip, J.leftMul (jordanProduct z c)⁆ +
      ⁅J.leftMul z, J.leftMul (jordanProduct c flip)⁆ = 0 :=
  J.cyclic_commutator _ _ _

theorem no_cancellation (x y : S) :
    ⟪jordanProduct x x + jordanProduct y y, (1 : S)⟫ = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
    (jordanProduct x x + jordanProduct y y = 0 ↔ x = 0 ∧ y = 0) := by
  constructor
  · simpa [Fin.sum_univ_two] using J.sum_squares_inner_unit Finset.univ ![x, y]
  · simpa [Fin.sum_univ_two, Fin.forall_fin_two] using J.sum_squares_eq_zero_iff Finset.univ ![x, y]

theorem frame_for_flip :
    ∃ (n : ℕ) (u : Fin n → S) (a : Fin n → ℝ), J.JordanFrame u ∧
      flip = ∑ i, a i • u i ∧ ∀ i, J.peirce (u i) 1 = Submodule.span ℝ {u i} := by
  obtain ⟨n, u, a, hu, he⟩ := J.exists_jordanFrame flip
  exact ⟨n, u, a, hu, he, fun i => (hu.primitive i).peirce_one_eq⟩

noncomputable def diag23 : S := (3 : ℝ) • (1 : S) - c

theorem diagonal : diag23.toMatrix = Matrix.diagonal ![(2 : ℝ), 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diag23, c, Matrix.one_apply, Matrix.diagonal_apply]

theorem flip_weight :
    J.quadraticRepresentation diag23 flip = (6 : ℝ) • flip ∧
    (J.leftMul diag23 * J.leftMul diag23) flip = (25 / 4 : ℝ) • flip ∧
    J.quadraticRepresentation diag23 ≠ J.leftMul diag23 * J.leftMul diag23 := by
  have hx : J.leftMul c flip = (1 / 2 : ℝ) • flip := J.mem_peirce.mp half.1
  have ha : J.leftMul diag23 = (3 : ℝ) • 1 - J.leftMul c := by
    rw [diag23, map_sub, map_smul, J.leftMul_unit]
  have hs : (J.leftMul diag23 * J.leftMul diag23) flip = (25 / 4 : ℝ) • flip := by
    simp only [ha, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, hx]
    module
  have hc : J.leftMul c c = c := idempotent
  have he : J.leftMul c 1 = c := J.unit_right c
  have hp : J.quadraticRepresentation diag23 flip = (6 : ℝ) • flip := by
    rw [J.quadraticRepresentation_eq, LinearMap.sub_apply, LinearMap.smul_apply, hs,
      ← J.leftMul_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      diag23, map_smul, map_sub, hc, he, J.leftMul_unit, hx]
    module
  refine ⟨hp, hs, fun h => ?_⟩
  rw [h, hs] at hp
  exact (by norm_num : (25 / 4 : ℝ) ≠ 6) (smul_left_injective ℝ half.2 hp)

theorem singular_negative :
    J.quadraticRepresentation (-c) flip = 0 ∧
    J.quadraticRepresentation (-c) * J.quadraticRepresentation flip *
      J.quadraticRepresentation (-c) = 0 := by
  have h : J.quadraticRepresentation (-c) flip = 0 := by
    rw [← neg_one_smul ℝ c, J.quadraticRepresentation_smul, LinearMap.smul_apply,
      J.quadraticRepresentation_idempotent idempotent, separated.2.2, smul_zero]
  refine ⟨h, ?_⟩
  rw [← J.fundamental_formula, h, IsJordanProduct.quadraticRepresentation,
    J.polarQuadratic_zero]

end Optimlib.Examples.JordanFrame

#print axioms Optimlib.IsJordanProduct.add_right
#print axioms Optimlib.IsJordanProduct.smul_right
#print axioms Optimlib.IsJordanProduct.leftMul
#print axioms Optimlib.IsJordanProduct.leftMul_apply
#print axioms Optimlib.IsJordanProduct.zero_left
#print axioms Optimlib.IsJordanProduct.zero_right
#print axioms Optimlib.IsJordanProduct.unit_left
#print axioms Optimlib.IsJordanProduct.leftMul_unit
#print axioms Optimlib.IsJordanProduct.leftMul_injective
#print axioms Optimlib.IsJordanProduct.leftMul_isSymmetric
#print axioms Optimlib.IsJordanProduct.sum_squares_inner_unit
#print axioms Optimlib.IsJordanProduct.sum_squares_eq_zero_iff
#print axioms Optimlib.IsJordanProduct.cyclic_commutator
#print axioms Optimlib.IsJordanProduct.peirce
#print axioms Optimlib.IsJordanProduct.mem_peirce
#print axioms Optimlib.IsJordanProduct.mem_peirce_zero
#print axioms Optimlib.IsJordanProduct.mem_peirce_one
#print axioms Optimlib.IsJordanProduct.peirce_orthogonal
#print axioms Optimlib.IsJordanProduct.peirce_commute
#print axioms Optimlib.IsJordanProduct.peirce_cubic_apply
#print axioms Optimlib.IsJordanProduct.peirce_cubic
#print axioms Optimlib.IsJordanProduct.peirceOne
#print axioms Optimlib.IsJordanProduct.peirceHalf
#print axioms Optimlib.IsJordanProduct.peirceZero
#print axioms Optimlib.IsJordanProduct.peirceOne_mem
#print axioms Optimlib.IsJordanProduct.peirceHalf_mem
#print axioms Optimlib.IsJordanProduct.peirceZero_mem
#print axioms Optimlib.IsJordanProduct.peirce_decomposition
#print axioms Optimlib.IsJordanProduct.peirce_unique
#print axioms Optimlib.IsJordanProduct.commute_of_mem_peirce
#print axioms Optimlib.IsJordanProduct.prod_mem_peirce
#print axioms Optimlib.IsJordanProduct.prod_peirce_zero_one
#print axioms Optimlib.IsJordanProduct.peirceHalf_prod_eq_zero
#print axioms Optimlib.IsJordanProduct.prod_peirce_half_half
#print axioms Optimlib.Examples.JordanFrame.J
#print axioms Optimlib.Examples.JordanFrame.c
#print axioms Optimlib.Examples.JordanFrame.flip
#print axioms Optimlib.Examples.JordanFrame.idempotent
#print axioms Optimlib.Examples.JordanFrame.half
#print axioms Optimlib.Examples.JordanFrame.separated
#print axioms Optimlib.Examples.JordanFrame.square_leaves_half
#print axioms Optimlib.Examples.JordanFrame.cyclic
#print axioms Optimlib.Examples.JordanFrame.no_cancellation
#print axioms Optimlib.IsJordanProduct.Primitive
#print axioms Optimlib.IsJordanProduct.JordanFrame
#print axioms Optimlib.IsJordanProduct.prod_eq_zero_of_orthogonal
#print axioms Optimlib.IsJordanProduct.peirce_one_le
#print axioms Optimlib.IsJordanProduct.primitive_of_peirce_one_le
#print axioms Optimlib.IsJordanProduct.peirceProd
#print axioms Optimlib.IsJordanProduct.peirceJordan
#print axioms Optimlib.IsJordanProduct.Primitive.eq_of_peirce_one
#print axioms Optimlib.IsJordanProduct.exists_primitive_split
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.refine
#print axioms Optimlib.IsJordanProduct.Primitive.peirce_one_eq
#print axioms Optimlib.IsJordanProduct.primitive_iff_peirce_one_eq
#print axioms Optimlib.IsJordanProduct.exists_jordanFrame
#print axioms Optimlib.IsJordanProduct.polarQuadratic
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_eq
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_unit
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_apply_unit
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_smul
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_isSymmetric
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_idempotent
#print axioms Optimlib.IsJordanProduct.polarQuadratic_comm
#print axioms Optimlib.IsJordanProduct.polarQuadratic_add
#print axioms Optimlib.IsJordanProduct.polarQuadratic_smul
#print axioms Optimlib.IsJordanProduct.polarQuadratic_identity
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_identity
#print axioms Optimlib.IsJordanProduct.polarQuadratic_weight
#print axioms Optimlib.IsJordanProduct.Primitive.quadraticRepresentation_apply
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.quadraticRepresentation_sum
#print axioms Optimlib.Examples.JordanFrame.frame_for_flip
#print axioms Optimlib.Examples.JordanFrame.diag23
#print axioms Optimlib.Examples.JordanFrame.diagonal
#print axioms Optimlib.Examples.JordanFrame.flip_weight
#print axioms Optimlib.IsJordanProduct.polarQuadratic_add_right
#print axioms Optimlib.IsJordanProduct.polarQuadratic_zero
#print axioms Optimlib.IsJordanProduct.polarQuadratic_zero_right
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.quadraticRepresentation_jointPeirce
#print axioms Optimlib.IsJordanProduct.SpectralIdempotents.quadraticRepresentation_mul
#print axioms Optimlib.IsJordanProduct.quadraticRepresentation_inverse
#print axioms Optimlib.IsJordanProduct.fundamental_formula
#print axioms Optimlib.Examples.JordanFrame.singular_negative
