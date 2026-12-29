module

public import Optimlib.Convex.NuclearNorm
public import Optimlib.Convex.RelativeInterior
public import Optimlib.Convex.Epigraph
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Module InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X Z : EuclideanSpace ℝ (ι × κ)} {α : Type*} [Fintype α]

theorem mem_convexSubdiff_nuclearNorm_iff_inner :
    Z ∈ convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X ↔
      ‖frobeniusEquiv ι κ Z‖ ≤ 1 ∧ ⟪Z, X⟫ = nuclearNorm X := by
  rw [mem_convexSubdiff_coe_iff, opNorm_le_one_iff_inner_le_nuclearNorm]
  constructor
  · intro h
    have he : ⟪Z, X⟫ = nuclearNorm X := by
      have h0 := h 0
      have h2 := (h (X + X)).trans (nuclearNorm_add_le X X)
      rw [inner_sub_right, inner_zero_right, nuclearNorm_zero] at h0
      rw [add_sub_cancel_right] at h2
      linarith
    refine ⟨fun Y => ?_, he⟩
    simpa only [inner_sub_right, he, add_sub_cancel] using h Y
  · rintro ⟨h, he⟩ Y
    rw [inner_sub_right, he, add_sub_cancel]
    exact h Y

private theorem eq_of_unit_inner {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {A : H →L[ℝ] K} {v : H} {u : K}
    (ha : ‖A‖ ≤ 1) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (he : ⟪A v, u⟫ = 1) : A v = u := by
  have hl := A.le_of_opNorm_le ha v
  have hr := abs_real_inner_le_norm (A v) u
  rw [hv, mul_one] at hl
  rw [he, abs_one, hu, mul_one] at hr
  exact (inner_eq_one_iff_of_norm_eq_one (le_antisymm hl hr) hu).mp he

private theorem ThinSVD.saturation (D : ThinSVD (frobeniusEquiv ι κ X) α)
    (hz : ‖frobeniusEquiv ι κ Z‖ ≤ 1) (he : ⟪Z, X⟫ = nuclearNorm X) (i : α) :
    ⟪frobeniusEquiv ι κ Z (D.right i), D.left i⟫ = 1 := by
  rw [D.inner_eq_sum, D.nuclearNorm_eq_sum] at he
  have h := (Finset.sum_eq_sum_iff_of_le (fun j _ =>
    mul_le_of_le_one_right (D.pos j).le (D.inner_le_one hz j))).mp he i (Finset.mem_univ i)
  exact mul_left_cancel₀ (D.pos i).ne' (h.trans (mul_one _).symm)

theorem mem_convexSubdiff_nuclearNorm_iff :
    Z ∈ convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X ↔
      ∃ W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι,
        frobeniusEquiv ι κ Z = operatorPolar (frobeniusEquiv ι κ X) + W ∧
        (frobeniusEquiv ι κ X).adjoint.toLinearMap.range ≤ W.toLinearMap.ker ∧
        W.toLinearMap.range ≤ (frobeniusEquiv ι κ X).toLinearMap.rangeᗮ ∧ ‖W‖ ≤ 1 := by
  let A := frobeniusEquiv ι κ X
  let B := frobeniusEquiv ι κ Z
  let D := thinSVD A
  rw [mem_convexSubdiff_nuclearNorm_iff_inner]
  constructor
  · rintro ⟨hz, he⟩
    let W := B - operatorPolar A
    have hv : A.adjoint.toLinearMap.range ≤ W.toLinearMap.ker := by
      apply (D.range_adjoint_le_ker_iff W).mpr
      intro i
      change B (D.right i) - operatorPolar A (D.right i) = 0
      rw [D.operatorPolar_right]
      exact sub_eq_zero.mpr (eq_of_unit_inner hz (D.right_orthonormal.norm_eq_one i)
        (D.left_orthonormal.norm_eq_one i) (D.saturation hz he i))
    have hu : W.toLinearMap.range ≤ A.toLinearMap.rangeᗮ := by
      apply (D.range_le_orthogonal_iff W).mpr
      intro i
      dsimp only [W]
      rw [map_sub]
      change B.adjoint (D.left i) - (operatorPolar A).adjoint (D.left i) = 0
      rw [D.operatorPolar_adjoint_left]
      refine sub_eq_zero.mpr (eq_of_unit_inner (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hz)
        (D.left_orthonormal.norm_eq_one i) (D.right_orthonormal.norm_eq_one i) ?_)
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      exact D.saturation hz he i
    have hbw : B = operatorPolar A + W := (sub_eq_iff_eq_add'.mp rfl)
    refine ⟨W, hbw, hv, hu, (norm_operatorPolar_add_le_one_iff hv hu).mp ?_⟩
    rwa [← hbw]
  · rintro ⟨W, he, hv, hu, hw⟩
    refine ⟨he.symm ▸ (norm_operatorPolar_add_le_one_iff hv hu).mpr hw, ?_⟩
    rw [D.inner_eq_sum, D.nuclearNorm_eq_sum, he]
    refine Finset.sum_congr rfl fun i _ => ?_
    change D.value i * ⟪operatorPolar A (D.right i) + W (D.right i), D.left i⟫ = _
    rw [(D.range_adjoint_le_ker_iff W).mp hv i, add_zero, D.operatorPolar_right,
      real_inner_self_eq_norm_sq, D.left_orthonormal.norm_eq_one, one_pow, mul_one]

theorem ThinSVD.mem_convexSubdiff_nuclearNorm_iff (D : ThinSVD (frobeniusEquiv ι κ X) α) :
    Z ∈ convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X ↔
      ∃ W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι,
        frobeniusEquiv ι κ Z = (∑ i, rankOne ℝ (D.left i) (D.right i)) + W ∧
        (∀ i, W (D.right i) = 0) ∧ (∀ i, W.adjoint (D.left i) = 0) ∧ ‖W‖ ≤ 1 := by
  simp only [Optimlib.mem_convexSubdiff_nuclearNorm_iff, D.operatorPolar_eq_sum,
    D.range_adjoint_le_ker_iff, D.range_le_orthogonal_iff]

private theorem mem_intrinsicInterior_blockBall_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (p : F) (V : Submodule ℝ F) {C : Set E} {x : E}
    (hC : ∀ y, y ∈ C ↔ ∃ w, e y = p + w ∧ w ∈ V ∧ ‖w‖ ≤ 1) :
    x ∈ intrinsicInterior ℝ C ↔ ∃ w, e x = p + w ∧ w ∈ V ∧ ‖w‖ < 1 := by
  constructor
  · intro hx
    have hp : e.symm p ∈ C := (hC _).mpr ⟨0, by simp, V.zero_mem, by simp⟩
    obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := exists_openSegment_of_mem_intrinsicInterior hx hp
    obtain ⟨w, he, hw, hn⟩ := (hC y).mp hy
    refine ⟨b • w, ?_, V.smul_mem _ hw, ?_⟩
    · rw [map_add, map_smul, map_smul, e.apply_symm_apply, he, smul_add, ← add_assoc,
        ← add_smul, hab, one_smul]
    · rw [norm_smul, Real.norm_of_nonneg hb.le]
      exact (mul_le_of_le_one_right hb.le hn).trans_lt (by linarith)
  · rintro ⟨w, he, hw, hn⟩
    let S := (AffineSubspace.mk' p V).comap e.toLinearEquiv.toLinearMap.toAffineMap
    have hs (y : E) : y ∈ S ↔ e y - p ∈ V := by
      dsimp only [S]
      rw [AffineSubspace.mem_comap, AffineSubspace.mem_mk']
      rfl
    have hspan : affineSpan ℝ C ≤ S := by
      apply affineSpan_le.mpr
      intro y hy
      obtain ⟨z, hz, hm, -⟩ := (hC y).mp hy
      exact (hs y).mpr ((sub_eq_iff_eq_add'.mpr hz).symm ▸ hm)
    refine mem_intrinsicInterior_iff_nhdsWithin.mpr
      ⟨(hC x).mpr ⟨w, he, hw, hn.le⟩, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨{y | ‖e y - p‖ < 1}, ?_, ?_⟩⟩
    · apply (isOpen_lt (e.continuous.sub continuous_const).norm continuous_const).mem_nhds
      change ‖e x - p‖ < 1
      rwa [sub_eq_iff_eq_add'.mpr he]
    · rintro y ⟨hy, hm⟩
      exact (hC y).mpr ⟨e y - p, (add_sub_cancel _ _).symm, (hs y).mp (hspan hm), hy.le⟩

private def polarComplement {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) : Submodule ℝ (H →L[ℝ] K) where
  carrier := {W | A.adjoint.toLinearMap.range ≤ W.toLinearMap.ker ∧
    W.toLinearMap.range ≤ A.toLinearMap.rangeᗮ}
  zero_mem' := by simp
  add_mem' := by
    rintro W T ⟨hw, hw'⟩ ⟨ht, ht'⟩
    constructor
    · intro x hx
      change W x + T x = 0
      rw [show W x = 0 from hw hx, show T x = 0 from ht hx, add_zero]
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem _ (hw' (W.toLinearMap.mem_range_self x))
        (ht' (T.toLinearMap.mem_range_self x))
  smul_mem' := by
    rintro c W ⟨hw, hw'⟩
    constructor
    · intro x hx
      change c • W x = 0
      rw [show W x = 0 from hw hx, smul_zero]
    · rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (hw' (W.toLinearMap.mem_range_self x))

theorem mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff :
    Z ∈ intrinsicInterior ℝ (convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X) ↔
      ∃ W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι,
        frobeniusEquiv ι κ Z = operatorPolar (frobeniusEquiv ι κ X) + W ∧
        (frobeniusEquiv ι κ X).adjoint.toLinearMap.range ≤ W.toLinearMap.ker ∧
        W.toLinearMap.range ≤ (frobeniusEquiv ι κ X).toLinearMap.rangeᗮ ∧ ‖W‖ < 1 := by
  have hm (W) : W ∈ polarComplement (frobeniusEquiv ι κ X) ↔
      (frobeniusEquiv ι κ X).adjoint.toLinearMap.range ≤ W.toLinearMap.ker ∧
      W.toLinearMap.range ≤ (frobeniusEquiv ι κ X).toLinearMap.rangeᗮ := Iff.rfl
  rw [mem_intrinsicInterior_blockBall_iff (frobeniusEquiv ι κ)
    (operatorPolar (frobeniusEquiv ι κ X)) (polarComplement (frobeniusEquiv ι κ X))]
  · simp only [hm, and_assoc]
  · intro Y
    simp only [mem_convexSubdiff_nuclearNorm_iff, hm, and_assoc]

theorem ThinSVD.mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff
    (D : ThinSVD (frobeniusEquiv ι κ X) α) :
    Z ∈ intrinsicInterior ℝ (convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X) ↔
      ∃ W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι,
        frobeniusEquiv ι κ Z = (∑ i, rankOne ℝ (D.left i) (D.right i)) + W ∧
        (∀ i, W (D.right i) = 0) ∧ (∀ i, W.adjoint (D.left i) = 0) ∧ ‖W‖ < 1 := by
  simp only [Optimlib.mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff,
    D.operatorPolar_eq_sum, D.range_adjoint_le_ker_iff, D.range_le_orthogonal_iff]

end Optimlib
