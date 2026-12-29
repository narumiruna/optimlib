module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {A S : H →L[ℝ] H}

theorem exists_positive_sqrt (ha : A.IsPositive) :
    ∃ S : H →L[ℝ] H, S.IsPositive ∧ S * S = A := by
  let b := ha.isSymmetric.eigenvectorBasis rfl
  let d := ha.isSymmetric.eigenvalues rfl
  let T := b.toBasis.constr ℝ (fun i => Real.sqrt (d i) • b i)
  have he (i) : T (b i) = Real.sqrt (d i) • b i := b.toBasis.constr_basis ℝ _ i
  have expand (x y : H) : ⟪T x, y⟫ = ∑ i, ⟪b i, x⟫ * Real.sqrt (d i) * ⟪b i, y⟫ := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, he, sum_inner, real_inner_smul_left,
      OrthonormalBasis.repr_apply_apply, mul_assoc]
  refine ⟨T.toContinuousLinearMap, (ContinuousLinearMap.isPositive_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro x y
    change ⟪T x, y⟫ = ⟪x, T y⟫
    rw [real_inner_comm (T y), expand, expand]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro x
    change 0 ≤ ⟪T x, x⟫
    rw [expand]
    apply Finset.sum_nonneg
    intro i _
    rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _)
  · apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change T (T (b i)) = A (b i)
    rw [he, map_smul, he, smul_smul, Real.mul_self_sqrt
      ((A.isPositive_toLinearMap_iff.mpr ha).nonneg_eigenvalues rfl i)]
    exact (ha.isSymmetric.apply_eigenvectorBasis rfl i).symm

noncomputable def operatorSqrt (A : H →L[ℝ] H) : H →L[ℝ] H := by
  classical
  exact if ha : A.IsPositive then (exists_positive_sqrt ha).choose else 0

theorem operatorSqrt_spec (ha : A.IsPositive) :
    (operatorSqrt A).IsPositive ∧ operatorSqrt A * operatorSqrt A = A := by
  rw [operatorSqrt, dite_eq_left ha]
  exact (exists_positive_sqrt ha).choose_spec

theorem operatorSqrt_apply_of_eigenvector (ha : A.IsPositive) {v : H} {r : ℝ}
    (hr : 0 ≤ r) (hv : A v = r • v) : operatorSqrt A v = Real.sqrt r • v := by
  obtain ⟨hs, hsq⟩ := operatorSqrt_spec ha
  let S := operatorSqrt A
  have hh : S (S v) = r • v := by
    change (operatorSqrt A * operatorSqrt A) v = _
    rw [hsq, hv]
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [Real.sqrt_zero, zero_smul]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hs.inner_left_eq_inner_right, hh, zero_smul, inner_zero_left]
  let w := S v - Real.sqrt r • v
  have hw : S w = -Real.sqrt r • w := by
    dsimp [w]
    rw [map_sub, hh, map_smul, neg_smul, smul_sub, smul_smul, Real.mul_self_sqrt hr,
      neg_sub]
  apply sub_eq_zero.mp
  change w = 0
  by_contra hn
  have h0 : 0 ≤ ⟪S w, w⟫ := hs.inner_nonneg_left _
  rw [hw, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr h))
    (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge h0

theorem operatorSqrt_sq (hs : S.IsPositive) : operatorSqrt (S * S) = S := by
  have hp : (S * S).IsPositive := by
    have ha := ContinuousLinearMap.isPositive_adjoint_comp_self S
    rw [show S.adjoint = S from hs.isSelfAdjoint.star_eq] at ha
    exact ha
  apply ContinuousLinearMap.coe_injective
  let b := hs.isSymmetric.eigenvectorBasis rfl
  apply b.toBasis.ext
  intro i
  let r := hs.isSymmetric.eigenvalues rfl i
  have he : S (b i) = r • b i := hs.isSymmetric.apply_eigenvectorBasis rfl i
  have hr : 0 ≤ r := (S.isPositive_toLinearMap_iff.mpr hs).nonneg_eigenvalues rfl i
  change operatorSqrt (S * S) (b i) = S (b i)
  rw [operatorSqrt_apply_of_eigenvector hp (sq_nonneg r) (v := b i) (by
    change S (S (b i)) = _
    rw [he, map_smul, he, smul_smul, sq]), Real.sqrt_sq hr, he]

theorem operatorSqrt_invertible (ha : A.IsPositive) (hi : Function.Injective A) :
    (operatorSqrt A).IsInvertible := by
  have hinj : Function.Injective (operatorSqrt A) := fun x y e => hi (by
    rw [← (operatorSqrt_spec ha).2]
    exact congrArg (operatorSqrt A) e)
  exact ⟨(LinearEquiv.ofInjectiveEndo (operatorSqrt A).toLinearMap hinj).toContinuousLinearEquiv, rfl⟩

private theorem square_regular (hs : S.IsPositive) (hi : Function.Injective S) :
    ∃ L : (H →L[ℝ] H) ≃L[ℝ] (H →L[ℝ] H),
      HasFDerivAt (fun T => T * T) L.toContinuousLinearMap S := by
  let L : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    ContinuousLinearMap.mul ℝ _ S + (ContinuousLinearMap.mul ℝ _).flip S
  have hiL : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro T hT
    let b := hs.isSymmetric.eigenvectorBasis rfl
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    let r := hs.isSymmetric.eigenvalues rfl i
    have he : S (b i) = r • b i := hs.isSymmetric.apply_eigenvectorBasis rfl i
    have hr : 0 ≤ r := (S.isPositive_toLinearMap_iff.mpr hs).nonneg_eigenvalues rfl i
    have h : S (T (b i)) + T (S (b i)) = 0 := DFunLike.congr_fun hT (b i)
    rw [he, map_smul] at h
    have h0 : 0 ≤ ⟪S (T (b i)), T (b i)⟫ := hs.inner_nonneg_left _
    rw [eq_neg_of_add_eq_zero_left h, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h0
    have hz := le_antisymm (neg_nonneg.mp h0) (mul_nonneg hr (sq_nonneg _))
    have hh : r • T (b i) = 0 := by
      rcases mul_eq_zero.mp hz with hr | ht
      · rw [hr, zero_smul]
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp ht), smul_zero]
    rw [hh, add_zero] at h
    exact hi (h.trans (map_zero S).symm)
  refine ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hiL).toContinuousLinearEquiv, ?_⟩
  exact (hasFDerivAt_id (𝕜 := ℝ) S).clm_comp (hasFDerivAt_id S)

private theorem eventually_pos_quadratic (hs : S.IsPositive) (hi : Function.Injective S) :
    ∀ᶠ T in 𝓝 S, ∀ x : H, 0 ≤ ⟪T x, x⟫ := by
  have h : ∀ᶠ T in 𝓝 S, ∀ x ∈ Metric.sphere (0 : H) 1, 0 < ⟪T x, x⟫ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hr : operatorSqrt S x ≠ 0 := by
      intro he
      apply hx0
      apply hi
      rw [← (operatorSqrt_spec hs).2]
      exact congrArg (operatorSqrt S) (he.trans (map_zero _).symm)
    have hp : 0 < ⟪S x, x⟫ := by
      conv_rhs => rw [← (operatorSqrt_spec hs).2]
      change 0 < ⟪operatorSqrt S (operatorSqrt S x), x⟫
      rw [(operatorSqrt_spec hs).1.inner_left_eq_inner_right, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hr)
    exact (continuousAt_const.eventually_lt
      (show ContinuousAt (fun z : (H →L[ℝ] H) × H => ⟪z.1 z.2, z.2⟫) (S, x) by fun_prop) hp)
  filter_upwards [h] with T ht x
  by_cases hx : x = 0
  · simp [hx]
  have hsph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : H) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hp := ht _ hsph
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hp
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right hp (by positivity)) (by positivity)).le

theorem contDiffAt_operatorSqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → H →L[ℝ] H} {x : E} (hd : ContDiffAt ℝ 2 F x)
    (hF : ∀ᶠ z in 𝓝 x, (F z).IsPositive) (hi : Function.Injective (F x)) :
    ContDiffAt ℝ 2 (fun z => operatorSqrt (F z)) x := by
  let S := operatorSqrt (F x)
  have hs : S.IsPositive := (operatorSqrt_spec hF.self_of_nhds).1
  have hsq : S * S = F x := (operatorSqrt_spec hF.self_of_nhds).2
  obtain ⟨L, hL⟩ := square_regular hs (fun a b e => hi (by
    rw [← hsq]; exact congrArg S e))
  let sq := fun T : H →L[ℝ] H => T * T
  have h : ContDiffAt ℝ 2 sq S := contDiffAt_id.mul contDiffAt_id
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := h.toOpenPartialHomeomorph sq hL hn
  have hm : S ∈ e.source := h.mem_toOpenPartialHomeomorph_source hL hn
  have hx : F x ∈ e.target := hsq ▸ e.map_source hm
  have hd' : ContDiffAt ℝ 2 e.symm (F x) := by
    rw [← hsq]
    exact h.to_localInverse hL hn
  have hsx : e.symm (F x) = S := by rw [← hsq]; exact e.left_inv hm
  have ht : Tendsto (fun z => e.symm (F z)) (𝓝 x) (𝓝 S) := by
    simpa only [hsx, Function.comp_def] using (hd'.comp x hd).continuousAt.tendsto
  have hstar : Tendsto (fun z => star (e.symm (F z))) (𝓝 x) (𝓝 S) := by
    simpa only [hs.isSelfAdjoint.star_eq] using ht.star
  apply (hd'.comp x hd).congr_of_eventuallyEq
  filter_upwards [hF, hd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx),
    ht.eventually (eventually_pos_quadratic hs (fun a b eq => hi (by
      rw [← hsq]; exact congrArg S eq))), hstar (e.open_source.mem_nhds hm)] with z hz hz' hp hz''
  have hzsq : e.symm (F z) * e.symm (F z) = F z := e.right_inv hz'
  have pos : (e.symm (F z)).IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff' _).mpr ⟨?_, hp⟩
    apply e.injOn hz'' (e.map_target hz')
    change star (e.symm (F z)) * star (e.symm (F z)) = e.symm (F z) * e.symm (F z)
    rw [← star_mul, hzsq, hz.isSelfAdjoint.star_eq]
  exact (congrArg operatorSqrt hzsq.symm).trans (operatorSqrt_sq pos)

end Optimlib
