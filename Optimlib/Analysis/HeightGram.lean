module

public import Optimlib.Analysis.RationalSubspace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

noncomputable def columnGram (z : α → ι → ℤ) : Matrix α α ℤ :=
  let Q : Matrix ι α ℤ := of fun i j => z j i
  Qᵀ * Q

theorem height_sq_le_det_columnGram {E : Submodule ℝ (ι → ℝ)} (z : α → ι → ℤ)
    (hz : Submodule.span ℝ (Set.range (integerPoint ∘ z)) = E)
    (hcard : Fintype.card α = finrank ℝ E) : height E ^ 2 ≤ (columnGram z).det := by
  have hE := isRational_of_span z hz
  let b : Basis α ℤ (integerLattice E) := (finBasis ℤ (integerLattice E)).reindex
    (Fintype.equivFinOfCardEq (hcard.trans hE.finrank_integerLattice.symm)).symm
  let c : α → integerLattice E := fun j => ⟨z j, mem_integerLattice.mpr (by
    rw [← hz]
    exact Submodule.subset_span ⟨j, rfl⟩)⟩
  let Q : Matrix ι α ℤ := of fun i j => z j i
  have hQ : basisMatrix b * b.toMatrix c = Q := by
    ext i j
    rw [Matrix.mul_apply]
    simpa only [basisMatrix, of_apply, Basis.toMatrix_apply, Submodule.coe_sum,
      Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
      using! congrArg (fun x : integerLattice E => x.val i) (b.sum_repr (c j))
  have hli : LinearIndependent ℝ (integerPoint ∘ z) := by
    rwa [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hz]
  have hinj : Function.Injective Q.mulVec := by
    apply mulVec_injective_iff.mpr
    apply LinearIndependent.of_comp ((Int.castAddHom ℝ).toIntLinearMap.compLeft ι)
    exact hli.restrict_scalars (fun x y h => by simpa using h)
  have hpos : 0 < (columnGram z).det := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using!
      (PosDef.conjTranspose_mul_self Q hinj).det_pos
  have heq : (columnGram z).det = gramDet b * (b.toMatrix c).det ^ 2 := by
    change (Qᵀ * Q).det = _
    rw [← hQ, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basisMatrix b)ᵀ,
      det_mul, det_transpose, det_mul, gramDet, sq, mul_left_comm]
  have hd : (b.toMatrix c).det ≠ 0 := by
    intro h
    simp [heq, h] at hpos
  rw [height_sq b, heq, Int.cast_le]
  exact le_mul_of_one_le_right (gramDet_pos b).le
    ((one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd))

end Optimlib.RationalSubspace
