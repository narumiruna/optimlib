module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open InnerProductSpace

namespace Optimlib

noncomputable def frobeniusEquiv (ι κ : Type*) [Fintype ι] [Fintype κ] :
    EuclideanSpace ℝ (ι × κ) ≃L[ℝ] (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) := by
  classical
  let e : EuclideanSpace ℝ (ι × κ) ≃ₗ[ℝ] Matrix ι κ ℝ :=
    { toFun := fun X i j => X (i, j)
      invFun := fun A => WithLp.toLp 2 (fun p => A p.1 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ((e.trans Matrix.toEuclideanLin).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem frobeniusEquiv_apply (X : EuclideanSpace ℝ (ι × κ)) (v : EuclideanSpace ℝ κ) (i : ι) :
    frobeniusEquiv ι κ X v i = ∑ j, X (i, j) * v j := rfl

theorem frobeniusEquiv_basisFun (X : EuclideanSpace ℝ (ι × κ)) (i : ι) (j : κ) :
    frobeniusEquiv ι κ X (EuclideanSpace.basisFun κ ℝ j) i = X (i, j) := by
  classical
  simp [frobeniusEquiv_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]

theorem frobenius_inner_eq_sum_entries (Z X : EuclideanSpace ℝ (ι × κ)) :
    ⟪Z, X⟫ = ∑ i, ∑ j, Z (i, j) * X (i, j) := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type]

theorem frobenius_inner_eq_sum (Z X : EuclideanSpace ℝ (ι × κ)) {α : Type*} [Fintype α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ κ)) :
    ⟪Z, X⟫ = ∑ i, ⟪frobeniusEquiv ι κ Z (b i), frobeniusEquiv ι κ X (b i)⟫ := by
  classical
  let c := EuclideanSpace.basisFun ι ℝ
  have h (d : OrthonormalBasis α ℝ (EuclideanSpace ℝ κ)) (i : ι) :
      ∑ j, frobeniusEquiv ι κ Z (d j) i * frobeniusEquiv ι κ X (d j) i =
        ⟪(frobeniusEquiv ι κ Z).adjoint (c i), (frobeniusEquiv ι κ X).adjoint (c i)⟫ := by
    rw [← d.sum_inner_mul_inner]
    simp [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      c, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
  rw [frobenius_inner_eq_sum_entries]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h b, ← (EuclideanSpace.basisFun κ ℝ).sum_inner_mul_inner]
  simp [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    c, EuclideanSpace.basisFun_apply ι, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, frobeniusEquiv_apply, PiLp.single_apply]

theorem frobenius_inner_rankOne (Z : EuclideanSpace ℝ (ι × κ))
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪Z, (frobeniusEquiv ι κ).symm (rankOne ℝ u v)⟫ = ⟪frobeniusEquiv ι κ Z v, u⟫ := by
  let b := EuclideanSpace.basisFun κ ℝ
  rw [frobenius_inner_eq_sum _ _ b, ContinuousLinearEquiv.apply_symm_apply]
  conv_rhs => rw [← b.sum_repr v]
  simp only [rankOne_apply, real_inner_smul_right, map_sum, map_smul, sum_inner,
    real_inner_smul_left, OrthonormalBasis.repr_apply_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm v]

end Optimlib
