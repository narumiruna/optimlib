module

public import Optimlib.Convex.NuclearSubdiff
public import Optimlib.Convex.SubdiffAffine
import Optimlib.Convex.SubdiffBasic
public import Optimlib.Variational.FixedRank

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology Pointwise

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {g : H → ℝ} {M : Set H} {p : H} {r : ℝ}

omit [FiniteDimensional ℝ H] in
private theorem subdiff_scale (hr : 0 < r) (g : H → ℝ) (p : H) :
    convexSubdiff (fun x => (↑(r * g x) : EReal)) p =
      r • convexSubdiff (fun x => (g x : EReal)) p := by
  simp only [EReal.coe_mul, convexSubdiff_const_mul hr]

theorem IsPartlySmoothAt.const_mul (h : IsPartlySmoothAt (fun x => (g x : EReal)) M p)
    (hr : 0 < r) : IsPartlySmoothAt (fun x => (↑(r * g x) : EReal)) M p := by
  obtain ⟨E, _, _, _, φ, ψ, hc, hd⟩ := h.chart
  refine IsPartlySmoothAt.of_chart hc (.of_forall fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
    ?_ ?_ ?_
  · simp only [EReal.toReal_coe] at hd ⊢
    exact contDiffAt_const.mul hd
  · intro v hv ε hε
    rw [subdiff_scale hr] at hv
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hv
    filter_upwards [h.inner u hu _ (div_pos hε hr)] with x hx
    obtain ⟨w, hw, he⟩ := hx
    rw [subdiff_scale hr]
    refine ⟨r • w, Set.mem_smul_set.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    exact (lt_div_iff₀ hr).mp he
  · have he : vectorSpan ℝ (convexSubdiff (fun x => (g x : EReal)) p) =
        (fderiv ℝ φ 0).rangeᗮ := SetLike.coe_injective (h.sharp.trans hc.regularNormalConeAt_eq)
    rw [← he, subdiff_scale hr]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      change r • x - r • y ∈ vectorSpan ℝ _
      rw [← smul_sub]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hx hy)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      apply (Submodule.smul_mem_iff _ hr.ne').mp
      change r • (x - y) ∈ vectorSpan ℝ _
      rw [smul_sub]
      exact vsub_mem_vectorSpan ℝ (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {X Z : EuclideanSpace ℝ (ι × κ)}

theorem contDiffAt_nuclearNorm_of_constant_rank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EuclideanSpace ℝ (ι × κ)} {x : E}
    (hd : ContDiffAt ℝ 2 φ x) (hr : ∀ᶠ z in 𝓝 x, matrixRank (φ z) = matrixRank (φ x)) :
    ContDiffAt ℝ 2 (fun z => nuclearNorm (φ z)) x := by
  let e := frobeniusEquiv ι κ
  have h : ContDiffAt ℝ 2 (fun z => e (φ z)) x := e.contDiff.contDiffAt.comp x hd
  have hp := contDiffAt_operatorPolar h hr
  simp_rw [nuclearNorm_eq_inner_operatorPolar]
  exact (e.symm.contDiff.contDiffAt.comp x hp).inner ℝ hd

private theorem subdiff_as_normal :
    Z ∈ convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X ↔
    let P := (frobeniusEquiv ι κ).symm (operatorPolar (frobeniusEquiv ι κ X))
    Z - P ∈ regularNormalConeAt (fixedRank X) X ∧ ‖frobeniusEquiv ι κ (Z - P)‖ ≤ 1 := by
  rw [mem_convexSubdiff_nuclearNorm_iff]
  simp only [mem_regularNormalConeAt_fixedRank_iff, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨W, he, hk, hr, hn⟩
    rw [he, add_sub_cancel_left]
    exact ⟨⟨hk, hr⟩, hn⟩
  · rintro ⟨⟨hk, hr⟩, hn⟩
    exact ⟨_, (add_sub_cancel _ _).symm, hk, hr, hn⟩

theorem vectorSpan_convexSubdiff_nuclearNorm (X : EuclideanSpace ℝ (ι × κ)) :
    (vectorSpan ℝ (convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X) :
      Set (EuclideanSpace ℝ (ι × κ))) = regularNormalConeAt (fixedRank X) X := by
  obtain ⟨_, _, _, _, φ, ψ, h, _⟩ := exists_fixedRank_chart X
  let e := frobeniusEquiv ι κ
  let P := e.symm (operatorPolar (e X))
  let N := (fderiv ℝ φ 0).rangeᗮ
  have hs (Z : EuclideanSpace ℝ (ι × κ)) :
      Z ∈ convexSubdiff (fun Y => (nuclearNorm Y : EReal)) X ↔ Z - P ∈ N ∧ ‖e (Z - P)‖ ≤ 1 := by
    rw [subdiff_as_normal, h.regularNormalConeAt_eq]
    rfl
  rw [h.regularNormalConeAt_eq]
  apply congrArg SetLike.coe
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y, hy, Z, hz, rfl⟩
    have hv := N.sub_mem ((hs Y).mp hy).1 ((hs Z).mp hz).1
    rwa [sub_sub_sub_cancel_right] at hv
  · intro Z hz
    let c := (‖e Z‖ + 1)⁻¹
    have hc : 0 < c := by unfold c; positivity
    have hp := (hs P).mpr (by simp)
    have hv := (hs (c • Z + P)).mpr (by
      rw [add_sub_cancel_right, map_smul, norm_smul, Real.norm_of_nonneg hc.le]
      refine ⟨N.smul_mem _ hz, ?_⟩
      rw [show c = (‖e Z‖ + 1)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_add_of_nonneg_right zero_le_one)
    apply (Submodule.smul_mem_iff _ hc.ne').mp
    simpa only [vsub_eq_sub, add_sub_cancel_right] using vsub_mem_vectorSpan ℝ hv hp

private noncomputable def normalBlock (A W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) :=
  (LinearMap.range A.toLinearMap)ᗮ.starProjection.comp
    (W.comp (LinearMap.ker A.toLinearMap).starProjection)

private theorem normalBlock_eq {A W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hk : LinearMap.range A.adjoint.toLinearMap ≤ LinearMap.ker W.toLinearMap)
    (hr : LinearMap.range W.toLinearMap ≤ (LinearMap.range A.toLinearMap)ᗮ) :
    normalBlock A W = W := by
  apply ContinuousLinearMap.ext
  intro v
  let D := LinearMap.ker A.toLinearMap
  have hd := D.sub_starProjection_mem_orthogonal v
  rw [show Dᗮ = LinearMap.range A.adjoint.toLinearMap from A.toLinearMap.orthogonal_ker] at hd
  have hz : W (v - D.starProjection v) = 0 := hk hd
  rw [map_sub, sub_eq_zero] at hz
  change (LinearMap.range A.toLinearMap)ᗮ.starProjection (W (D.starProjection v)) = W v
  rw [← hz]
  exact Submodule.starProjection_eq_self_iff.mpr (hr ⟨v, rfl⟩)

private theorem normalBlock_mem (A W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (hw : ‖W‖ ≤ 1) :
    LinearMap.range A.adjoint.toLinearMap ≤ LinearMap.ker (normalBlock A W).toLinearMap ∧
    LinearMap.range (normalBlock A W).toLinearMap ≤ (LinearMap.range A.toLinearMap)ᗮ ∧
    ‖normalBlock A W‖ ≤ 1 := by
  let S := (LinearMap.range A.toLinearMap)ᗮ
  let D := LinearMap.ker A.toLinearMap
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ Dᗮ := by
      rw [show Dᗮ = LinearMap.range A.adjoint.toLinearMap from A.toLinearMap.orthogonal_ker]
      exact hv
    change S.starProjection (W (D.starProjection v)) = 0
    rw [(Submodule.starProjection_apply_eq_zero_iff D).mpr hv', map_zero, map_zero]
  · rintro _ ⟨v, rfl⟩
    exact S.starProjection_apply_mem _
  · have hw' : ‖W.comp D.starProjection‖ ≤ 1 :=
      (W.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        D.starProjection_norm_le).trans hw)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw').trans S.starProjection_norm_le)

theorem isPartlySmoothAt_nuclearNorm (X : EuclideanSpace ℝ (ι × κ)) :
    IsPartlySmoothAt (fun Y => (nuclearNorm Y : EReal)) (fixedRank X) X := by
  obtain ⟨E, _, _, _, φ, ψ, hc, _⟩ := exists_fixedRank_chart X
  have hr : ∀ᶠ z in 𝓝 0, matrixRank (φ z) = matrixRank (φ 0) := by
    rw [hc.center]
    exact hc.mapsTo
  refine IsPartlySmoothAt.of_chart hc (.of_forall fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
    ?_ ?_ (SetLike.coe_injective ((vectorSpan_convexSubdiff_nuclearNorm X).trans
      hc.regularNormalConeAt_eq))
  · simp only [EReal.toReal_coe]
    exact contDiffAt_nuclearNorm_of_constant_rank hc.smooth hr
  intro v hv ε hε
  obtain ⟨W, he, hk, hw, hn⟩ := mem_convexSubdiff_nuclearNorm_iff.mp hv
  let e := frobeniusEquiv ι κ
  let F : E → _ := e ∘ φ
  let G := fun Y => e.symm (operatorPolar (e Y) + normalBlock (e Y) W)
  have hv' : G X = v := by
    unfold G
    rw [normalBlock_eq hk hw, ← he, ContinuousLinearEquiv.symm_apply_apply]
  have hd : ContDiffAt ℝ 2 F 0 := e.contDiff.contDiffAt.comp 0 hc.smooth
  have hdS := contDiffAt_rangeProjection hd hr
  have hdD := contDiffAt_kerProjection hd hr
  have hdB : ContDiffAt ℝ 2 (fun t => normalBlock (F t) W) 0 := by
    simp only [normalBlock, Submodule.starProjection_orthogonal]
    exact (contDiffAt_const.sub hdS).clm_comp (contDiffAt_const.clm_comp hdD)
  have hdG : ContDiffAt ℝ 2 (G ∘ φ) 0 :=
    e.symm.contDiff.contDiffAt.comp 0 ((contDiffAt_operatorPolar hd hr).add hdB)
  have ht := hdG.continuousAt.tendsto.comp hc.inverse
  rw [Function.comp_apply, hc.center, hv'] at ht
  filter_upwards [hc.right_inv, (Metric.tendsto_nhds.mp ht) ε hε] with Y hY hy
  refine ⟨G Y, mem_convexSubdiff_nuclearNorm_iff.mpr
    ⟨_, e.apply_symm_apply _, normalBlock_mem (e Y) W hn⟩, ?_⟩
  simpa only [Function.comp_apply, hY, dist_eq_norm] using hy

noncomputable def nuclearPenalty (r : ℝ) (X : EuclideanSpace ℝ (ι × κ)) : EReal :=
  ↑(r * nuclearNorm X)

theorem mem_intrinsicInterior_convexSubdiff_nuclearPenalty_iff (hr : 0 < r) :
    Z ∈ intrinsicInterior ℝ (convexSubdiff (nuclearPenalty r) X) ↔
    ∃ W, frobeniusEquiv ι κ Z = r • operatorPolar (frobeniusEquiv ι κ X) + W ∧
      LinearMap.range (frobeniusEquiv ι κ X).adjoint.toLinearMap ≤ LinearMap.ker W.toLinearMap ∧
      LinearMap.range W.toLinearMap ≤ (LinearMap.range (frobeniusEquiv ι κ X).toLinearMap)ᗮ ∧
      ‖W‖ < r := by
  let e := frobeniusEquiv ι κ
  let V := convexSubdiff (fun Y : EuclideanSpace ℝ (ι × κ) => (nuclearNorm Y : EReal)) X
  let L := r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ι × κ))
  have he : convexSubdiff (nuclearPenalty r) X = L '' V := subdiff_scale hr nuclearNorm X
  rw [he, intrinsicInterior_image_linear L (convex_convexSubdiff _ _)]
  constructor
  · rintro ⟨Y, hy, rfl⟩
    obtain ⟨W, he, hk, hw, hn⟩ := mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff.mp hy
    refine ⟨r • W, ?_, ?_, ?_, ?_⟩
    · change e (r • Y) = _
      rw [map_smul, show e Y = _ from he, smul_add]
    · intro u hu
      change r • W u = 0
      rw [show W u = 0 from hk hu, smul_zero]
    · rintro _ ⟨u, rfl⟩
      exact Submodule.smul_mem _ _ (hw ⟨u, rfl⟩)
    · rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hn
  · rintro ⟨W, he, hk, hw, hn⟩
    refine ⟨r⁻¹ • Z, mem_intrinsicInterior_convexSubdiff_nuclearNorm_iff.mpr
      ⟨r⁻¹ • W, ?_, ?_, ?_, ?_⟩, smul_inv_smul₀ hr.ne' _⟩
    · rw [map_smul, he, smul_add, inv_smul_smul₀ hr.ne']
    · intro u hu
      change r⁻¹ • W u = 0
      rw [show W u = 0 from hk hu, smul_zero]
    · rintro _ ⟨u, rfl⟩
      exact Submodule.smul_mem _ _ (hw ⟨u, rfl⟩)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
      exact hn

end Optimlib
