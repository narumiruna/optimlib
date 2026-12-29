module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Variational.NuclearSmoothness

@[expose] public section

set_option autoImplicit false

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib

namespace ThinSVD

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {A : H →L[ℝ] K} {α : Type*} [Fintype α] (D : ThinSVD A α)

noncomputable def threshold (θ : ℝ) : H →L[ℝ] K :=
  ∑ i, max (D.value i - θ) 0 • rankOne ℝ (D.left i) (D.right i)

noncomputable def thresholdSVD (θ : ℝ) : ThinSVD (D.threshold θ) {i // θ < D.value i} where
  left := D.left ∘ Subtype.val
  right := D.right ∘ Subtype.val
  value := fun i => D.value i - θ
  left_orthonormal := D.left_orthonormal.comp _ Subtype.val_injective
  right_orthonormal := D.right_orthonormal.comp _ Subtype.val_injective
  pos := fun i => sub_pos.mpr i.property
  expansion := by
    unfold threshold
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i hi
      have h : D.value i ≤ θ := le_of_not_gt fun h => hi ⟨⟨i, h⟩, rfl⟩
      rw [max_eq_right (sub_nonpos.mpr h), zero_smul]
    · intro i
      rw [max_eq_left (sub_nonneg.mpr i.property.le)]
      rfl

theorem threshold_zero : D.threshold 0 = A := by
  unfold threshold
  conv_rhs => rw [D.expansion]
  exact Finset.sum_congr rfl fun i _ => by rw [sub_zero, max_eq_left (D.pos i).le]

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] {θ : ℝ}

theorem opNorm_le_of_value_le (hθ : 0 ≤ θ) (h : ∀ i, D.value i ≤ θ) : ‖A‖ ≤ θ := by
  apply A.opNorm_le_bound hθ
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (D.right_orthonormal.sum_inner_products_le x (s := Finset.univ)) (sq_nonneg θ))
  rw [← real_inner_self_eq_norm_sq, Finset.mul_sum]
  conv_lhs => rhs; rw [D.apply]
  rw [inner_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
    D.adjoint_left, real_inner_smul_right, real_inner_comm (D.right i), Real.norm_eq_abs, sq_abs]
  calc
    _ = D.value i ^ 2 * ⟪D.right i, x⟫ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sq_le_sq₀ (D.pos i).le hθ).mpr (h i)) (sq_nonneg _)

noncomputable def residualSVD (hθ : 0 < θ) : ThinSVD (A - D.threshold θ) α where
  left := D.left
  right := D.right
  value := fun i => min (D.value i) θ
  left_orthonormal := D.left_orthonormal
  right_orthonormal := D.right_orthonormal
  pos := fun i => lt_min (D.pos i) hθ
  expansion := by
    conv_lhs => lhs; rw [D.expansion]
    rw [threshold, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    rcases le_total (D.value i) θ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left h]
    · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

theorem opNorm_sub_threshold_le (hθ : 0 ≤ θ) : ‖A - D.threshold θ‖ ≤ θ := by
  rcases hθ.eq_or_lt with rfl | hθ
  · rw [D.threshold_zero, sub_self, norm_zero]
  · exact (D.residualSVD hθ).opNorm_le_of_value_le hθ.le fun _ => min_le_right _ _

end ThinSVD

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {α : Type*} [Fintype α]
  {X : EuclideanSpace ℝ (ι × κ)} {θ r t : ℝ}

noncomputable def singularValueThreshold (θ : ℝ) (X : EuclideanSpace ℝ (ι × κ)) :
    EuclideanSpace ℝ (ι × κ) :=
  (frobeniusEquiv ι κ).symm ((thinSVD (frobeniusEquiv ι κ X)).threshold θ)

theorem singularValueThreshold_zero (X : EuclideanSpace ℝ (ι × κ)) :
    singularValueThreshold 0 X = X := by
  rw [singularValueThreshold, ThinSVD.threshold_zero, ContinuousLinearEquiv.symm_apply_apply]

theorem ThinSVD.inner_sub_threshold (D : ThinSVD (frobeniusEquiv ι κ X) α) (θ : ℝ) :
    ⟪X - (frobeniusEquiv ι κ).symm (D.threshold θ), (frobeniusEquiv ι κ).symm (D.threshold θ)⟫ =
      θ * nuclearNorm ((frobeniusEquiv ι κ).symm (D.threshold θ)) := by
  let S := D.thresholdSVD θ
  rw [S.nuclearNorm_symm_eq_sum, Finset.mul_sum]
  conv_lhs => rhs; rw [S.expansion]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, frobenius_inner_rankOne,
    map_sub, ContinuousLinearEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change S.value i * ⟪frobeniusEquiv ι κ X (S.right i) - D.threshold θ (S.right i), S.left i⟫ = _
  rw [S.apply_right]
  change (D.value i - θ) * ⟪frobeniusEquiv ι κ X (D.right i) - (D.value i - θ) • D.left i,
    D.left i⟫ = θ * (D.value i - θ)
  rw [D.apply_right, ← sub_smul, sub_sub_cancel, real_inner_smul_left, real_inner_self_eq_norm_sq,
    D.left_orthonormal.norm_eq_one, one_pow, mul_one, mul_comm]

theorem opNorm_sub_singularValueThreshold_le (hθ : 0 ≤ θ) (X : EuclideanSpace ℝ (ι × κ)) :
    ‖frobeniusEquiv ι κ (X - singularValueThreshold θ X)‖ ≤ θ := by
  rw [singularValueThreshold, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  exact (thinSVD _).opNorm_sub_threshold_le hθ

theorem inner_sub_singularValueThreshold (θ : ℝ) (X : EuclideanSpace ℝ (ι × κ)) :
    ⟪X - singularValueThreshold θ X, singularValueThreshold θ X⟫ =
      θ * nuclearNorm (singularValueThreshold θ X) := by
  exact (thinSVD (frobeniusEquiv ι κ X)).inner_sub_threshold θ

section

variable (ι κ)

theorem isProperFunction_nuclearPenalty (r : ℝ) :
    IsProperFunction (nuclearPenalty (ι := ι) (κ := κ) r) :=
  isProperFunction_coe _

theorem convex_realEpigraph_nuclearPenalty (hr : 0 ≤ r) :
    Convex ℝ (realEpigraph (nuclearPenalty (ι := ι) (κ := κ) r)) :=
  convex_realEpigraph_coe_iff.mpr (convexOn_nuclearNorm.smul hr)

theorem lowerSemicontinuous_nuclearPenalty (r : ℝ) :
    LowerSemicontinuous (nuclearPenalty (ι := ι) (κ := κ) r) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul continuous_nuclearNorm)).lowerSemicontinuous

end

theorem ThinSVD.prox_nuclearPenalty_eq (D : ThinSVD (frobeniusEquiv ι κ X) α)
    (hr : 0 < r) (ht : 0 < t) :
    prox (nuclearPenalty r) t X = (frobeniusEquiv ι κ).symm (D.threshold (t * r)) := by
  apply (prox_eq_iff (isProperFunction_nuclearPenalty ι κ r)
    (convex_realEpigraph_nuclearPenalty ι κ hr.le)
    (lowerSemicontinuous_nuclearPenalty ι κ r) ht X _).mpr
  unfold nuclearPenalty
  simp only [EReal.coe_mul, convexSubdiff_const_mul hr]
  have hθ := mul_pos ht hr
  refine Set.mem_smul_set.mpr ⟨(t * r)⁻¹ • (X - (frobeniusEquiv ι κ).symm (D.threshold (t * r))),
    mem_convexSubdiff_nuclearNorm_iff_inner.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [map_smul, map_sub, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hθ.le), inv_mul_le_iff₀ hθ, mul_one]
    exact D.opNorm_sub_threshold_le hθ.le
  · rw [real_inner_smul_left, D.inner_sub_threshold, inv_mul_cancel_left₀ hθ.ne']
  · rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem prox_nuclearPenalty (hr : 0 < r) (ht : 0 < t) (X : EuclideanSpace ℝ (ι × κ)) :
    prox (nuclearPenalty r) t X = singularValueThreshold (t * r) X :=
  (thinSVD (frobeniusEquiv ι κ X)).prox_nuclearPenalty_eq hr ht

theorem ThinSVD.singularValueThreshold_eq (D : ThinSVD (frobeniusEquiv ι κ X) α) (hθ : 0 ≤ θ) :
    singularValueThreshold θ X = (frobeniusEquiv ι κ).symm (D.threshold θ) := by
  rcases hθ.eq_or_lt with rfl | hθ
  · rw [singularValueThreshold_zero, D.threshold_zero, ContinuousLinearEquiv.symm_apply_apply]
  · simpa only [one_mul] using
      (prox_nuclearPenalty hθ zero_lt_one X).symm.trans (D.prox_nuclearPenalty_eq hθ zero_lt_one)

theorem ThinSVD.matrixRank_singularValueThreshold (D : ThinSVD (frobeniusEquiv ι κ X) α)
    (hθ : 0 ≤ θ) :
    matrixRank (singularValueThreshold θ X) = Fintype.card {i // θ < D.value i} := by
  rw [matrixRank, D.singularValueThreshold_eq hθ, ContinuousLinearEquiv.apply_symm_apply]
  exact (D.thresholdSVD θ).rank_eq_card

theorem ThinSVD.singularValueThreshold_symm_eq
    {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι} (D : ThinSVD A α) (hθ : 0 ≤ θ) :
    singularValueThreshold θ ((frobeniusEquiv ι κ).symm A) =
      (frobeniusEquiv ι κ).symm (D.threshold θ) := by
  generalize hx : (frobeniusEquiv ι κ).symm A = X
  have he := (frobeniusEquiv ι κ).symm_apply_eq.mp hx
  subst A
  exact D.singularValueThreshold_eq hθ

theorem singularValueThreshold_zero_matrix (θ : ℝ) :
    singularValueThreshold θ (0 : EuclideanSpace ℝ (ι × κ)) = 0 := by
  unfold singularValueThreshold ThinSVD.threshold
  simp

theorem singularValueThreshold_adjoint (hθ : 0 ≤ θ) (X : EuclideanSpace ℝ (ι × κ)) :
    singularValueThreshold θ ((frobeniusEquiv κ ι).symm (frobeniusEquiv ι κ X).adjoint) =
      (frobeniusEquiv κ ι).symm (frobeniusEquiv ι κ (singularValueThreshold θ X)).adjoint := by
  let D := thinSVD (frobeniusEquiv ι κ X)
  rw [D.adjoint.singularValueThreshold_symm_eq hθ, D.singularValueThreshold_eq hθ,
    ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (frobeniusEquiv κ ι).symm ((D.adjoint.thresholdSVD θ).expansion.trans
    (D.thresholdSVD θ).adjoint.expansion.symm)

theorem singularValueThreshold_rebase {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (hθ : 0 ≤ θ) (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι')
    (V : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ') (X : EuclideanSpace ℝ (ι × κ)) :
    singularValueThreshold θ ((frobeniusEquiv ι' κ').symm
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((frobeniusEquiv ι κ X).comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap))) =
      (frobeniusEquiv ι' κ').symm (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((frobeniusEquiv ι κ (singularValueThreshold θ X)).comp
          V.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  let D := thinSVD (frobeniusEquiv ι κ X)
  rw [(D.rebase U V).singularValueThreshold_symm_eq hθ, D.singularValueThreshold_eq hθ,
    ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (frobeniusEquiv ι' κ').symm (((D.rebase U V).thresholdSVD θ).expansion.trans
    ((D.thresholdSVD θ).rebase U V).expansion.symm)

end Optimlib
