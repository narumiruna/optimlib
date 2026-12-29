import Optimlib

set_option autoImplicit false

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples.Frobenius

theorem rectangular_entries :
    let X : EuclideanSpace ℝ (Fin 2 × Fin 3) :=
      WithLp.toLp 2 fun p => ![![1, -2, 3], ![4, 0, 5]] p.1 p.2
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 3, -1]
    ⟪X, X⟫ = 55 ∧ frobeniusEquiv _ _ X v = WithLp.toLp 2 ![-7, 3] := by
  intro X v
  constructor
  · rw [frobenius_inner_eq_sum_entries]
    norm_num [X, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [frobeniusEquiv_apply, X, v, Fin.sum_univ_succ]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rankOne_reads_entry (X : EuclideanSpace ℝ (ι × κ)) (i : ι) (j : κ) :
    ⟪X, (frobeniusEquiv ι κ).symm (rankOne ℝ (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun κ ℝ j))⟫ = X (i, j) := by
  classical
  rw [frobenius_inner_rankOne, EuclideanSpace.basisFun_apply ι, EuclideanSpace.inner_single_right,
    frobeniusEquiv_basisFun]
  simp

theorem orthogonal_coordinates {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι')
    (V : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ')
    (A B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :
    let T := fun M => (frobeniusEquiv ι' κ').symm (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.comp M V.symm.toContinuousLinearEquiv.toContinuousLinearMap))
    ⟪T A, T B⟫ = ⟪(frobeniusEquiv ι κ).symm A, (frobeniusEquiv ι κ).symm B⟫ := by
  let b := EuclideanSpace.basisFun κ ℝ
  intro T
  rw [frobenius_inner_eq_sum _ _ (b.map V), frobenius_inner_eq_sum _ _ b]
  simp only [T, ContinuousLinearEquiv.apply_symm_apply, OrthonormalBasis.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪U (A (V.symm (V (b i)))), U (B (V.symm (V (b i))))⟫ = _
  rw [V.symm_apply_apply, U.inner_map_map]

end Optimlib.Examples.Frobenius

#print axioms Optimlib.frobeniusEquiv
#print axioms Optimlib.frobeniusEquiv_apply
#print axioms Optimlib.frobeniusEquiv_basisFun
#print axioms Optimlib.frobenius_inner_eq_sum_entries
#print axioms Optimlib.frobenius_inner_eq_sum
#print axioms Optimlib.frobenius_inner_rankOne
#print axioms Optimlib.Examples.Frobenius.rectangular_entries
#print axioms Optimlib.Examples.Frobenius.rankOne_reads_entry
#print axioms Optimlib.Examples.Frobenius.orthogonal_coordinates
