import Optimlib

set_option autoImplicit false

open Module InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples.ThinSVD

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {α β : Type*} [Fintype α] [Fintype β]

theorem zero_has_no_columns (D : ThinSVD (0 : H →L[ℝ] K) α) : IsEmpty α := by
  apply Fintype.card_eq_zero_iff.mp
  rw [← D.rank_eq_card]
  simp

variable [FiniteDimensional ℝ K]

theorem polar_independent_of_columns {A : H →L[ℝ] K} (D : ThinSVD A α) (T : ThinSVD A β) :
    ∑ i, rankOne ℝ (D.left i) (D.right i) = ∑ j, rankOne ℝ (T.left j) (T.right j) :=
  D.operatorPolar_eq_sum.symm.trans T.operatorPolar_eq_sum

theorem polar_commutes_with_adjoint (A : H →L[ℝ] K) :
    operatorPolar A.adjoint = (operatorPolar A).adjoint := by
  let D := thinSVD A
  rw [D.adjoint.operatorPolar_eq_sum, D.operatorPolar_eq_sum, map_sum]
  simp only [adjoint_rankOne]
  rfl

theorem shifted_embedding_repeated_values :
    let u := EuclideanSpace.basisFun (Fin 3) ℝ
    let v := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := ∑ i : Fin 2, (2 : ℝ) • rankOne ℝ (u i.succ) (v i)
    finrank ℝ A.toLinearMap.range = 2 ∧ A.toLinearMap.singularValues 0 = 2 ∧
      A.toLinearMap.singularValues 1 = 2 ∧ ∀ n ≥ 2, A.toLinearMap.singularValues n = 0 := by
  intro u v A
  let D : ThinSVD A (Fin 2) := ⟨u ∘ Fin.succ, v, fun _ => 2,
    u.orthonormal.comp Fin.succ (Fin.succ_injective _), v.orthonormal, fun _ => by norm_num, rfl⟩
  have hr : finrank ℝ A.toLinearMap.range = 2 := D.rank_eq_card.trans (Fintype.card_fin _)
  have hg (x) : A.adjoint (A x) = (2 : ℝ) ^ 2 • x := by
    rw [D.apply, map_sum]
    conv_rhs => rw [← v.sum_repr x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, D.adjoint_left, OrthonormalBasis.repr_apply_apply, smul_smul (D.value i),
      smul_comm, sq]
  have h (n : ℕ) (hn : n < 2) : A.toLinearMap.singularValues n = 2 := by
    let T := thinSVD A
    let i : Fin (finrank ℝ A.toLinearMap.range) := ⟨n, hr.symm ▸ hn⟩
    have hi := hg (T.right i)
    rw [T.apply_right, map_smul, T.adjoint_left, smul_smul, ← sq,
      smul_left_inj (T.right_orthonormal.ne_zero i)] at hi
    change T.value i = 2
    rw [← Real.sqrt_sq (T.pos i).le, hi, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hr, h 0 (by decide), h 1 (by decide), fun n hn =>
    A.toLinearMap.singularValues_eq_zero_iff_le_finrank_range.mpr (hr.le.trans hn)⟩

end Optimlib.Examples.ThinSVD

#print axioms Optimlib.ThinSVD
#print axioms Optimlib.thinSVD
#print axioms Optimlib.thinSVD_value
#print axioms Optimlib.ThinSVD.apply
#print axioms Optimlib.ThinSVD.apply_right
#print axioms Optimlib.ThinSVD.adjoint
#print axioms Optimlib.ThinSVD.adjoint_left
#print axioms Optimlib.ThinSVD.range_eq_span
#print axioms Optimlib.ThinSVD.rank_eq_card
#print axioms Optimlib.ThinSVD.range_adjoint_le_ker_iff
#print axioms Optimlib.ThinSVD.range_le_orthogonal_iff
#print axioms Optimlib.ThinSVD.operatorPolar_right
#print axioms Optimlib.ThinSVD.operatorPolar_eq_sum
#print axioms Optimlib.ThinSVD.polar
#print axioms Optimlib.ThinSVD.operatorPolar_adjoint_left
#print axioms Optimlib.ThinSVD.rebase
#print axioms Optimlib.operatorPolar_adjoint_apply_of_mem_range
#print axioms Optimlib.range_operatorPolar
#print axioms Optimlib.norm_operatorPolar_add_le_one_iff
#print axioms Optimlib.norm_operatorPolar_le_one
#print axioms Optimlib.Examples.ThinSVD.zero_has_no_columns
#print axioms Optimlib.Examples.ThinSVD.polar_independent_of_columns
#print axioms Optimlib.Examples.ThinSVD.polar_commutes_with_adjoint
#print axioms Optimlib.Examples.ThinSVD.shifted_embedding_repeated_values
