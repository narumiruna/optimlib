import Optimlib

set_option autoImplicit false

open Module InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples.NuclearSubdiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rank_zero (Z : EuclideanSpace ℝ (ι × κ)) :
    let C := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) (0 : EuclideanSpace ℝ (ι × κ))
    (Z ∈ C ↔ ‖frobeniusEquiv ι κ Z‖ ≤ 1) ∧
      (Z ∈ intrinsicInterior ℝ C ↔ ‖frobeniusEquiv ι κ Z‖ < 1) := by
  have hp : operatorPolar (0 : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) = 0 :=
    ContinuousLinearMap.ext fun _ => operatorPolar_apply_of_mem_ker rfl
  intro C
  rw [mem_convexSubdiff_nuclearNorm_iff_inner, mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff]
  simp [hp]

theorem full_rank (X : EuclideanSpace ℝ (ι × κ))
    (hr : finrank ℝ (frobeniusEquiv ι κ X).toLinearMap.range = min (Fintype.card ι) (Fintype.card κ)) :
    let C := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X
    let P := (frobeniusEquiv ι κ).symm (operatorPolar (frobeniusEquiv ι κ X))
    C = {P} ∧ intrinsicInterior ℝ C = {P} := by
  intro C P
  have h : C = {P} := by
    ext Z
    constructor
    · intro hz
      obtain ⟨W, he, hv, hu, -⟩ := mem_convexSubdiff_nuclearNorm_iff.mp hz
      have hw : W = 0 := by
        apply ContinuousLinearMap.coe_injective
        rcases min_choice (Fintype.card ι) (Fintype.card κ) with hm | hm
        · have ht : (frobeniusEquiv ι κ X).toLinearMap.range = ⊤ :=
            Submodule.eq_top_of_finrank_eq ((hr.trans hm).trans finrank_euclideanSpace.symm)
          rw [ht] at hu
          exact LinearMap.range_eq_bot.mp (by simpa using hu)
        · have ht : (frobeniusEquiv ι κ X).adjoint.toLinearMap.range = ⊤ := by
            rw [← ContinuousLinearMap.adjoint_toLinearMap]
            apply Submodule.eq_top_of_finrank_eq
            rw [LinearMap.finrank_range_adjoint, hr, hm, finrank_euclideanSpace]
          rw [ht] at hv
          exact LinearMap.ker_eq_top.mp (top_unique hv)
      rw [hw, add_zero] at he
      exact (frobeniusEquiv ι κ).eq_symm_apply.mpr he
    · rintro rfl
      exact mem_convexSubdiff_nuclearNorm_iff.mpr
        ⟨0, by simp [P], by simp, by simp, by simp⟩
  exact ⟨h, by rw [h, intrinsicInterior_singleton]⟩

theorem one_column (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :
    let e := frobeniusEquiv ι κ
    let X := e.symm (rankOne ℝ u v)
    let Z := e.symm (rankOne ℝ u v + W)
    let C := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X
    (Z ∈ C ↔ W v = 0 ∧ W.adjoint u = 0 ∧ ‖W‖ ≤ 1) ∧
      (Z ∈ intrinsicInterior ℝ C ↔ W v = 0 ∧ W.adjoint u = 0 ∧ ‖W‖ < 1) := by
  intro e X Z C
  let D : ThinSVD (frobeniusEquiv ι κ X) Unit :=
    ⟨fun _ => u, fun _ => v, fun _ => 1,
      orthonormal_iff_ite.mpr (by simp [hu]), orthonormal_iff_ite.mpr (by simp [hv]),
      fun _ => zero_lt_one, by simp [X, e]⟩
  rw [D.mem_convexSubdiff_nuclearNorm_iff, D.mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff]
  simp [D, Z, e]

theorem strict_complement (t : ℝ) :
    let u := EuclideanSpace.basisFun (Fin 2) ℝ
    let v := EuclideanSpace.basisFun (Fin 3) ℝ
    let A := rankOne ℝ (u 0) (v 1)
    let B := rankOne ℝ (u 1) (v 2)
    let e := frobeniusEquiv (Fin 2) (Fin 3)
    let C := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) (e.symm A)
    (e.symm (A + t • B) ∈ C ↔ |t| ≤ 1) ∧
      (e.symm (A + t • B) ∈ intrinsicInterior ℝ C ↔ |t| < 1) := by
  intro u v A B e C
  have h := one_column (u 0) (v 1) (u.orthonormal.norm_eq_one _) (v.orthonormal.norm_eq_one _)
    (t • B)
  have hv : (t • B) (v 1) = 0 := by
    change t • B (v 1) = 0
    dsimp only [B]
    rw [rankOne_apply, v.orthonormal.inner_eq_zero (by decide), zero_smul, smul_zero]
  have hu : (t • B).adjoint (u 0) = 0 := by
    rw [map_smul]
    change t • B.adjoint (u 0) = 0
    dsimp only [B]
    rw [adjoint_rankOne, rankOne_apply, u.orthonormal.inner_eq_zero (by decide), zero_smul,
      smul_zero]
  have hn : ‖t • B‖ = |t| := by
    dsimp only [B]
    rw [norm_smul, Real.norm_eq_abs, norm_rankOne, u.orthonormal.norm_eq_one,
      v.orthonormal.norm_eq_one, mul_one, mul_one]
  simpa only [hv, hu, hn, true_and] using h

theorem boundary_and_off_block :
    let u := EuclideanSpace.basisFun (Fin 2) ℝ
    let v := EuclideanSpace.basisFun (Fin 3) ℝ
    let A := rankOne ℝ (u 0) (v 1)
    let B := rankOne ℝ (u 1) (v 2)
    let e := frobeniusEquiv (Fin 2) (Fin 3)
    let C := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) (e.symm A)
    e.symm (A + B) ∈ C ∧ e.symm (A + B) ∉ intrinsicInterior ℝ C ∧
      e.symm (A + rankOne ℝ (u 1) (v 1)) ∉ C ∧ e.symm (A + rankOne ℝ (u 0) (v 2)) ∉ C := by
  intro u v A B e C
  have hb := strict_complement 1
  simp only [one_smul, abs_one, le_refl, lt_self_iff_false, iff_true, iff_false] at hb
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · intro h
    have he := ((one_column (u 0) (v 1) (u.orthonormal.norm_eq_one _)
      (v.orthonormal.norm_eq_one _) (rankOne ℝ (u 1) (v 1))).1.mp h).1
    rw [rankOne_apply, real_inner_self_eq_norm_sq, v.orthonormal.norm_eq_one, one_pow,
      one_smul] at he
    exact u.orthonormal.ne_zero _ he
  · intro h
    have he := ((one_column (u 0) (v 1) (u.orthonormal.norm_eq_one _)
      (v.orthonormal.norm_eq_one _) (rankOne ℝ (u 0) (v 2))).1.mp h).2.1
    rw [adjoint_rankOne, rankOne_apply, real_inner_self_eq_norm_sq, u.orthonormal.norm_eq_one,
      one_pow, one_smul] at he
    exact v.orthonormal.ne_zero _ he

theorem orthogonal_change_of_basis {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι')
    (V : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ') (X : EuclideanSpace ℝ (ι × κ)) :
    let T := (frobeniusEquiv ι κ).trans
      ((V.toContinuousLinearEquiv.arrowCongr U.toContinuousLinearEquiv).trans
        (frobeniusEquiv ι' κ').symm)
    let C := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X
    let C' := convexSubdiff (fun Y => (nuclearNorm Y : EReal)) (T X)
    C' = T '' C ∧ intrinsicInterior ℝ C' = T '' intrinsicInterior ℝ C := by
  intro T C C'
  have hn (Y) : nuclearNorm (T Y) = nuclearNorm Y := nuclearNorm_rebase U V Y
  have hi (Z Y) : ⟪T Z, T Y⟫ = ⟪Z, Y⟫ := by
    let b := EuclideanSpace.basisFun κ ℝ
    rw [frobenius_inner_eq_sum _ _ (b.map V), frobenius_inner_eq_sum _ _ b]
    simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
      OrthonormalBasis.map_apply, ContinuousLinearEquiv.arrowCongr_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪U (frobeniusEquiv ι κ Z (V.symm (V (b i)))),
      U (frobeniusEquiv ι κ Y (V.symm (V (b i))))⟫ = _
    rw [V.symm_apply_apply, U.inner_map_map]
  have h : C' = T '' C := by
    ext Z
    obtain ⟨W, rfl⟩ := T.surjective Z
    rw [T.injective.mem_set_image, mem_convexSubdiff_coe_iff, mem_convexSubdiff_coe_iff,
      T.surjective.forall]
    simp only [hn, ← map_sub T, hi]
  refine ⟨h, ?_⟩
  rw [h]
  exact intrinsicInterior_image_linear T.toContinuousLinearMap (convex_convexSubdiff _ _)

end Optimlib.Examples.NuclearSubdiff

#print axioms Optimlib.mem_convexSubdiff_nuclearNorm_iff_inner
#print axioms Optimlib.mem_convexSubdiff_nuclearNorm_iff
#print axioms Optimlib.ThinSVD.mem_convexSubdiff_nuclearNorm_iff
#print axioms Optimlib.mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff
#print axioms Optimlib.ThinSVD.mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff
#print axioms Optimlib.Examples.NuclearSubdiff.rank_zero
#print axioms Optimlib.Examples.NuclearSubdiff.full_rank
#print axioms Optimlib.Examples.NuclearSubdiff.one_column
#print axioms Optimlib.Examples.NuclearSubdiff.strict_complement
#print axioms Optimlib.Examples.NuclearSubdiff.boundary_and_off_block
#print axioms Optimlib.Examples.NuclearSubdiff.orthogonal_change_of_basis
