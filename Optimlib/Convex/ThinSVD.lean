module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Optimlib.Analysis.OperatorPolar

@[expose] public section

set_option autoImplicit false

open Module InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

structure ThinSVD (A : H →L[ℝ] K) (α : Type*) [Fintype α] where
  left : α → K
  right : α → H
  value : α → ℝ
  left_orthonormal : Orthonormal ℝ left
  right_orthonormal : Orthonormal ℝ right
  pos : ∀ i, 0 < value i
  expansion : A = ∑ i, value i • rankOne ℝ (left i) (right i)

noncomputable def thinSVD (A : H →L[ℝ] K) : ThinSVD A (Fin (finrank ℝ A.toLinearMap.range)) := by
  let b := A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let e := Fin.castLE A.toLinearMap.finrank_range_le
  let v := b ∘ e
  let s := fun i : Fin (finrank ℝ A.toLinearMap.range) => A.toLinearMap.singularValues i
  have hs (i) : 0 < s i := A.toLinearMap.singularValues_pos_iff_lt_finrank_range.mpr i.isLt
  have hv : Orthonormal ℝ v := b.orthonormal.comp e (Fin.castLE_injective _)
  have he (i : Fin (finrank ℝ H)) : A.adjoint (A (b i)) =
      A.toLinearMap.singularValues i ^ 2 • b i := by
    rw [A.toLinearMap.sq_singularValues_fin rfl i]
    exact A.toLinearMap.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  refine ⟨fun i => (s i)⁻¹ • A (v i), v, s, ?_, hv, hs, ?_⟩
  · apply orthonormal_iff_ite.mpr
    intro i j
    have hej : A.adjoint (A (v j)) = s j ^ 2 • v j := he (e j)
    rw [real_inner_smul_left, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
      hej, real_inner_smul_right, orthonormal_iff_ite.mp hv]
    split_ifs with h
    · subst j
      rw [mul_one, sq, inv_mul_cancel_left₀ (hs i).ne', inv_mul_cancel₀ (hs i).ne']
    · simp
  · apply ContinuousLinearMap.ext
    intro x
    conv_rhs => rw [← ContinuousLinearMap.apply_apply x, map_sum]
    simp only [map_smul (ContinuousLinearMap.apply ℝ K x), ContinuousLinearMap.apply_apply,
      rankOne_apply]
    conv_lhs => rw [← b.sum_repr x, map_sum]
    symm
    refine Fintype.sum_of_injective e (Fin.castLE_injective _) _ _ ?_ ?_
    · intro i hi
      have hz : A.toLinearMap.singularValues i = 0 := by
        apply A.toLinearMap.singularValues_eq_zero_iff_le_finrank_range.mpr
        exact le_of_not_gt fun h => hi ⟨⟨i.val, h⟩, rfl⟩
      have hi' : A (b i) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [← ContinuousLinearMap.adjoint_inner_right, he i, hz, zero_pow (by decide),
          zero_smul, inner_zero_right]
      rw [map_smul, hi', smul_zero]
    · intro i
      rw [smul_comm (s i), smul_inv_smul₀ (hs i).ne', map_smul, OrthonormalBasis.repr_apply_apply]
      rfl

theorem thinSVD_value (A : H →L[ℝ] K) (i) :
    (thinSVD A).value i = A.toLinearMap.singularValues i := rfl

namespace ThinSVD

variable {A : H →L[ℝ] K} {α : Type*} [Fintype α] (D : ThinSVD A α)

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
theorem apply (x : H) : A x = ∑ i, ⟪D.right i, x⟫ • D.value i • D.left i := by
  conv_lhs => rw [D.expansion, ← ContinuousLinearMap.apply_apply x, map_sum]
  simp only [map_smul, ContinuousLinearMap.apply_apply, rankOne_apply]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
theorem apply_right (i : α) : A (D.right i) = D.value i • D.left i := by
  classical
  rw [D.apply]
  simp [orthonormal_iff_ite.mp D.right_orthonormal, ite_smul]

noncomputable def adjoint : ThinSVD A.adjoint α where
  left := D.right
  right := D.left
  value := D.value
  left_orthonormal := D.right_orthonormal
  right_orthonormal := D.left_orthonormal
  pos := D.pos
  expansion := by
    conv_lhs => rw [D.expansion]
    simp [map_sum, adjoint_rankOne]

theorem adjoint_left (i : α) : A.adjoint (D.left i) = D.value i • D.right i :=
  D.adjoint.apply_right i

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
theorem range_eq_span : A.toLinearMap.range = Submodule.span ℝ (Set.range D.left) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change A x ∈ _
    rw [D.apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (A.toLinearMap.range.smul_mem_iff (D.pos i).ne').mp ⟨D.right i, D.apply_right i⟩

include D in
omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
theorem rank_eq_card : finrank ℝ A.toLinearMap.range = Fintype.card α := by
  rw [D.range_eq_span, finrank_span_eq_card D.left_orthonormal.linearIndependent]

theorem range_adjoint_le_ker_iff (W : H →L[ℝ] K) :
    A.adjoint.toLinearMap.range ≤ W.toLinearMap.ker ↔ ∀ i, W (D.right i) = 0 := by
  rw [D.adjoint.range_eq_span, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem range_le_orthogonal_iff (W : H →L[ℝ] K) :
    W.toLinearMap.range ≤ A.toLinearMap.rangeᗮ ↔ ∀ i, W.adjoint (D.left i) = 0 := by
  rw [Submodule.le_orthogonal_iff_le_orthogonal, W.orthogonal_range, D.range_eq_span,
    Submodule.span_le, Set.range_subset_iff]
  rfl

theorem operatorPolar_right (i : α) : operatorPolar A (D.right i) = D.left i := by
  have he : A.adjoint (A (D.right i)) = D.value i ^ 2 • D.right i := by
    rw [D.apply_right, map_smul, D.adjoint_left, smul_smul, sq]
  rw [operatorPolar_apply_of_eigenvector (sq_pos_of_pos (D.pos i)) he, Real.sqrt_sq (D.pos i).le,
    D.apply_right, inv_smul_smul₀ (D.pos i).ne']

theorem operatorPolar_eq_sum : operatorPolar A = ∑ i, rankOne ℝ (D.left i) (D.right i) := by
  apply ContinuousLinearMap.ext
  intro x
  have h : A (x - ∑ i, ⟪D.right i, x⟫ • D.right i) = 0 := by
    rw [map_sub, D.apply, map_sum]
    simp only [map_smul, D.apply_right, sub_self]
  have hp := operatorPolar_apply_of_mem_ker h
  rw [map_sub, sub_eq_zero, map_sum] at hp
  rw [hp, ← ContinuousLinearMap.apply_apply x, map_sum]
  simp only [map_smul, D.operatorPolar_right, ContinuousLinearMap.apply_apply, rankOne_apply]

noncomputable def polar : ThinSVD (operatorPolar A) α where
  left := D.left
  right := D.right
  value := fun _ => 1
  left_orthonormal := D.left_orthonormal
  right_orthonormal := D.right_orthonormal
  pos := fun _ => zero_lt_one
  expansion := by simpa only [one_smul] using D.operatorPolar_eq_sum

theorem operatorPolar_adjoint_left (i : α) : (operatorPolar A).adjoint (D.left i) = D.right i :=
  (D.polar.adjoint_left i).trans (one_smul ℝ _)

noncomputable def rebase {H' K' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] (U : K ≃ₗᵢ[ℝ] K') (V : H ≃ₗᵢ[ℝ] H') :
    ThinSVD (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap)) α where
  left := U ∘ D.left
  right := V ∘ D.right
  value := D.value
  left_orthonormal := D.left_orthonormal.comp_linearIsometryEquiv U
  right_orthonormal := D.right_orthonormal.comp_linearIsometryEquiv V
  pos := D.pos
  expansion := by
    apply ContinuousLinearMap.ext
    intro x
    change U (A (V.symm x)) = _
    conv_rhs => rw [← ContinuousLinearMap.apply_apply x, map_sum]
    rw [D.apply, map_sum]
    simp only [Function.comp_apply, map_smul, ContinuousLinearMap.apply_apply, rankOne_apply,
      V.inner_map_eq_flip]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end ThinSVD

variable {A W : H →L[ℝ] K}

theorem operatorPolar_adjoint_apply_of_mem_range {x : H}
    (hx : x ∈ A.adjoint.toLinearMap.range) :
    (operatorPolar A).adjoint (operatorPolar A x) = x := by
  obtain ⟨y, rfl⟩ := hx
  let D := thinSVD A
  change (operatorPolar A).adjoint (operatorPolar A (A.adjoint y)) = A.adjoint y
  rw [D.adjoint.apply]
  simp only [map_sum, map_smul, show D.adjoint.left = D.right from rfl,
    D.operatorPolar_right, D.operatorPolar_adjoint_left]

theorem range_operatorPolar (A : H →L[ℝ] K) :
    (operatorPolar A).toLinearMap.range = A.toLinearMap.range :=
  (thinSVD A).polar.range_eq_span.trans (thinSVD A).range_eq_span.symm

theorem norm_operatorPolar_add_le_one_iff
    (hv : A.adjoint.toLinearMap.range ≤ W.toLinearMap.ker)
    (hu : W.toLinearMap.range ≤ A.toLinearMap.rangeᗮ) :
    ‖operatorPolar A + W‖ ≤ 1 ↔ ‖W‖ ≤ 1 := by
  have h (x : H) : ‖(operatorPolar A + W) x‖ ^ 2 = ‖operatorPolar A x‖ ^ 2 + ‖W x‖ ^ 2 := by
    have he : ⟪operatorPolar A x, W x⟫ = 0 :=
      hu (W.toLinearMap.mem_range_self x) _ ((range_operatorPolar A) ▸
        (operatorPolar A).toLinearMap.mem_range_self x)
    change ‖operatorPolar A x + W x‖ ^ 2 = _
    rw [norm_add_sq_real, he, mul_zero, add_zero]
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul]
  constructor
  · intro hle x
    apply le_of_sq_le_sq _ (norm_nonneg x)
    exact le_trans (le_add_of_nonneg_left (sq_nonneg (‖operatorPolar A x‖)))
      ((h x).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hle x) 2))
  · intro hle x
    let M := A.toLinearMap.ker
    have hm : Mᗮ.starProjection x ∈ A.adjoint.toLinearMap.range := by
      rw [← A.adjoint_toLinearMap, ← A.toLinearMap.orthogonal_ker]
      exact Mᗮ.starProjection_apply_mem x
    have hw : W (Mᗮ.starProjection x) = 0 := hv hm
    have hp : operatorPolar A (M.starProjection x) = 0 :=
      operatorPolar_apply_of_mem_ker (M.starProjection_apply_mem x)
    have hi : ‖operatorPolar A (Mᗮ.starProjection x)‖ ^ 2 = ‖Mᗮ.starProjection x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        operatorPolar_adjoint_apply_of_mem_range hm, real_inner_self_eq_norm_sq]
    apply le_of_sq_le_sq _ (norm_nonneg x)
    rw [h]
    conv_rhs => rw [M.norm_sq_eq_add_norm_sq_starProjection]
    conv_lhs => rw [← M.starProjection_add_starProjection_orthogonal x, map_add, map_add,
      hw, hp, add_zero, zero_add, hi, add_comm]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hle _) 2) _

theorem norm_operatorPolar_le_one (A : H →L[ℝ] K) : ‖operatorPolar A‖ ≤ 1 := by
  simpa using (norm_operatorPolar_add_le_one_iff (A := A) (W := 0) (by simp) (by simp)).mpr
    (by simp)

end Optimlib
