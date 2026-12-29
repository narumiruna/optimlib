module

public import Optimlib.Analysis.OperatorSquareRoot

@[expose] public section

set_option autoImplicit false

open Filter Module
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

noncomputable def augmentedGram (A : H →L[ℝ] K) : H →L[ℝ] H :=
  A.adjoint.comp A + (LinearMap.ker A.toLinearMap).starProjection

theorem augmentedGram_positive (A : H →L[ℝ] K) : (augmentedGram A).IsPositive := by
  apply (ContinuousLinearMap.isPositive_adjoint_comp_self A).add
  let U := LinearMap.ker A.toLinearMap
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨U.starProjection_isSymmetric, fun x => ?_⟩
  have he := Submodule.starProjection_inner_eq_zero (K := U) x _ (U.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at he
  rw [real_inner_comm, he]
  exact sq_nonneg _

theorem augmentedGram_injective (A : H →L[ℝ] K) : Function.Injective (augmentedGram A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let U := LinearMap.ker A.toLinearMap
  have hh := congrArg (fun y => ⟪y, x⟫) hx
  change ⟪A.adjoint (A x) + U.starProjection x, x⟫ = ⟪0, x⟫ at hh
  rw [inner_add_left, inner_zero_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at hh
  have he := Submodule.starProjection_inner_eq_zero (K := U) x _ (U.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero, real_inner_comm _ x, real_inner_self_eq_norm_sq] at he
  rw [he] at hh
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).mp hh
  have hmem : x ∈ U := norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
  rwa [Submodule.starProjection_eq_self_iff.mpr hmem, sq_eq_zero_iff, norm_eq_zero] at hb

noncomputable def operatorPolar (A : H →L[ℝ] K) : H →L[ℝ] K :=
  A.comp (operatorSqrt (augmentedGram A)).inverse

theorem operatorPolar_apply_of_mem_ker {A : H →L[ℝ] K} {v : H} (hv : A v = 0) :
    operatorPolar A v = 0 := by
  have he : augmentedGram A v = (1 : ℝ) • v := by
    change A.adjoint (A v) + (LinearMap.ker A.toLinearMap).starProjection v = _
    rw [hv, map_zero, zero_add, one_smul]
    exact Submodule.starProjection_eq_self_iff.mpr hv
  have hp := augmentedGram_positive A
  have h := operatorSqrt_apply_of_eigenvector hp zero_le_one he
  rw [Real.sqrt_one, one_smul] at h
  rw [operatorPolar, ContinuousLinearMap.comp_apply,
    (operatorSqrt_invertible hp (augmentedGram_injective A)).inverse_apply_eq.mpr h.symm, hv]

theorem operatorPolar_apply_of_eigenvector {A : H →L[ℝ] K} {v : H} {r : ℝ}
    (hr : 0 < r) (hv : A.adjoint (A v) = r • v) :
    operatorPolar A v = (Real.sqrt r)⁻¹ • A v := by
  have hm : v ∈ (LinearMap.ker A.toLinearMap)ᗮ := by
    intro u hu
    have h : A u = 0 := hu
    have hh := A.adjoint_inner_right u (A v)
    rw [hv, h, inner_zero_left, real_inner_smul_right] at hh
    exact (mul_eq_zero.mp hh).resolve_left hr.ne'
  have he : augmentedGram A v = r • v := by
    change A.adjoint (A v) + (LinearMap.ker A.toLinearMap).starProjection v = _
    rw [hv, (Submodule.starProjection_apply_eq_zero_iff _).mpr hm, add_zero]
  have hp := augmentedGram_positive A
  have h := operatorSqrt_apply_of_eigenvector hp hr.le he
  have hi := operatorSqrt_invertible hp (augmentedGram_injective A)
  rw [operatorPolar, ContinuousLinearMap.comp_apply, ← map_smul]
  apply congrArg A
  rw [hi.inverse_apply_eq, map_smul, h, inv_smul_smul₀ (Real.sqrt_pos.mpr hr).ne']

theorem gram_invertible {A : H →L[ℝ] K} (ha : Function.Injective A) :
    (A.adjoint.comp A).IsInvertible := by
  have hi : Function.Injective (A.adjoint.comp A).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, A.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr ha
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, rfl⟩

theorem starProjection_range_eq_of_injective {A : H →L[ℝ] K} (ha : Function.Injective A) :
    (LinearMap.range A.toLinearMap).starProjection =
      A.comp ((A.adjoint.comp A).inverse.comp A.adjoint) := by
  ext y
  let x := (A.adjoint.comp A).inverse (A.adjoint y)
  have he : A.adjoint y = A.adjoint (A x) := (gram_invertible ha).inverse_apply_eq.mp rfl
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩
  change ⟪y - A x, A v⟫ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, he, sub_self, inner_zero_left]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → H →L[ℝ] K} {x : E}

theorem contDiffAt_adjoint (hf : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 2 (fun z => (F z).adjoint) x := by
  let a : (H →L[ℝ] K) ≃L[ℝ] K →L[ℝ] H := ContinuousLinearMap.adjoint.toContinuousLinearEquiv
  exact a.contDiff.contDiffAt.comp x hf

theorem contDiffAt_rangeProjection (hf : ContDiffAt ℝ 2 F x)
    (hr : ∀ᶠ z in 𝓝 x, finrank ℝ (LinearMap.range (F z).toLinearMap) =
      finrank ℝ (LinearMap.range (F x).toLinearMap)) :
    ContDiffAt ℝ 2 (fun z => (LinearMap.range (F z).toLinearMap).starProjection) x := by
  let U := (LinearMap.ker (F x).toLinearMap)ᗮ
  let G : E → U →L[ℝ] K := fun z => (F z).comp U.subtypeL
  have hg : ContDiffAt ℝ 2 G x := hf.clm_comp contDiffAt_const
  have hinj : Function.Injective (G x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (u.property u.val hu)
  have hinv := (gram_invertible hinj).contDiffAt_map_inverse (n := 2)
  have hadj := contDiffAt_adjoint hg
  have hi := hinv.comp x (hadj.clm_comp hg)
  apply (hg.clm_comp (hi.clm_comp hadj)).congr_of_eventuallyEq
  have he : ∀ᶠ z in 𝓝 x, Function.Injective (G z) :=
    hg.continuousAt.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  filter_upwards [he, hr] with z hz hrz
  have hd : finrank ℝ U = finrank ℝ (LinearMap.range (F x).toLinearMap) := by
    rw [show U = (LinearMap.adjoint (F x).toLinearMap).range from LinearMap.orthogonal_ker _,
      LinearMap.finrank_range_adjoint]
  have hrange : LinearMap.range (G z).toLinearMap = LinearMap.range (F z).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨a, rfl⟩; exact ⟨a.val, rfl⟩)
      ((LinearMap.finrank_range_of_inj (f := (G z).toLinearMap) hz).trans (hd.trans hrz.symm))
  exact (congrArg (fun V : Submodule ℝ K => V.starProjection) hrange.symm).trans
    (starProjection_range_eq_of_injective hz)

theorem contDiffAt_kerProjection (hf : ContDiffAt ℝ 2 F x)
    (hr : ∀ᶠ z in 𝓝 x, finrank ℝ (LinearMap.range (F z).toLinearMap) =
      finrank ℝ (LinearMap.range (F x).toLinearMap)) :
    ContDiffAt ℝ 2 (fun z => (LinearMap.ker (F z).toLinearMap).starProjection) x := by
  have hd := contDiffAt_rangeProjection (contDiffAt_adjoint hf) (by
    filter_upwards [hr] with z hz
    exact (F z).toLinearMap.finrank_range_adjoint.trans
      (hz.trans (F x).toLinearMap.finrank_range_adjoint.symm))
  have he (z : E) : (LinearMap.ker (F z).toLinearMap).starProjection =
      ContinuousLinearMap.id ℝ H - (LinearMap.range (F z).adjoint.toLinearMap).starProjection := by
    have h := congrArg (fun V : Submodule ℝ H => V.starProjection) (F z).toLinearMap.orthogonal_ker
    rw [Submodule.starProjection_orthogonal] at h
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp h).symm)
  simp_rw [he]
  exact contDiffAt_const.sub hd

theorem contDiffAt_operatorPolar (hf : ContDiffAt ℝ 2 F x)
    (hr : ∀ᶠ z in 𝓝 x, finrank ℝ (LinearMap.range (F z).toLinearMap) =
      finrank ℝ (LinearMap.range (F x).toLinearMap)) :
    ContDiffAt ℝ 2 (fun z => operatorPolar (F z)) x := by
  have hg : ContDiffAt ℝ 2 (fun z => augmentedGram (F z)) x :=
    ((contDiffAt_adjoint hf).clm_comp hf).add (contDiffAt_kerProjection hf hr)
  have hp := contDiffAt_operatorSqrt_comp hg (.of_forall fun _ => augmentedGram_positive _)
    (augmentedGram_injective _)
  have hi := (operatorSqrt_invertible (augmentedGram_positive (F x))
    (augmentedGram_injective _)).contDiffAt_map_inverse (n := 2)
  have hc := hi.comp x hp
  exact hf.clm_comp hc

end Optimlib
