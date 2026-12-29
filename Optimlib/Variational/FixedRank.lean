module

public import Optimlib.Analysis.OperatorPolar
public import Optimlib.Analysis.Frobenius
public import Optimlib.Variational.PartialSmoothness

@[expose] public section

set_option autoImplicit false

open Filter Module
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def matrixRank (X : EuclideanSpace ℝ (ι × κ)) : ℕ :=
  finrank ℝ (LinearMap.range (frobeniusEquiv ι κ X).toLinearMap)

def fixedRank (X : EuclideanSpace ℝ (ι × κ)) : Set (EuclideanSpace ℝ (ι × κ)) :=
  {Y | matrixRank Y = matrixRank X}

namespace FixedRank

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

private noncomputable def left (B : H →L[ℝ] K) : K →L[ℝ] H :=
  (B.adjoint.comp B).inverse.comp B.adjoint

private theorem left_apply {B : H →L[ℝ] K} (hi : Function.Injective B) (v : H) :
    left B (B v) = v := (gram_invertible hi).inverse_apply_eq.mpr rfl

private theorem apply_left {B : H →L[ℝ] K} (hi : Function.Injective B) {w : K}
    (hw : w ∈ LinearMap.range B.toLinearMap) : B (left B w) = w := by
  obtain ⟨v, rfl⟩ := hw
  exact congrArg B (left_apply hi v)

private theorem left_continuousAt {B : H →L[ℝ] K} (hi : Function.Injective B) :
    ContinuousAt left B := by
  have hd : ContDiffAt ℝ 2 (fun X : H →L[ℝ] K => X) B := contDiffAt_id
  have ha := contDiffAt_adjoint hd
  have hv := (gram_invertible hi).contDiffAt_map_inverse (n := 2)
  have h := hv.comp B (f := fun X : H →L[ℝ] K => X.adjoint.comp X) (ha.clm_comp hd)
  exact (h.clm_comp ha).continuousAt

variable (D : Submodule ℝ H)

private theorem proj_mem (v : D) : Dᗮ.orthogonalProjectionOnto (v : H) = 0 :=
  Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (by
    rw [Submodule.orthogonal_orthogonal]; exact v.property)

private theorem split (x : H) :
    (Dᗮ.orthogonalProjectionOnto x : H) + (D.orthogonalProjectionOnto x : H) = x := by
  rw [← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
    Submodule.starProjection_orthogonal]
  exact sub_add_cancel x _

variable (A : H →L[ℝ] K)

private abbrev Space := ((Dᗮ : Submodule ℝ H) →L[ℝ] K) × (D →L[ℝ] (Dᗮ : Submodule ℝ H))

private noncomputable def part (X : H →L[ℝ] K) := X.comp Dᗮ.subtypeL

private noncomputable def chart (z : Space (K := K) D) : H →L[ℝ] K :=
  (part D A + z.1).comp (Dᗮ.orthogonalProjectionOnto + z.2.comp D.orthogonalProjectionOnto)

private noncomputable def coord (X : H →L[ℝ] K) : Space (K := K) D :=
  (part D X - part D A, (left (part D X)).comp (X.comp D.subtypeL))

omit [FiniteDimensional ℝ K] in
private theorem chart_apply (z : Space (K := K) D) (v : H) :
    chart D A z v = (part D A + z.1) (Dᗮ.orthogonalProjectionOnto v + z.2 (D.orthogonalProjectionOnto v)) :=
  rfl

omit [FiniteDimensional ℝ K] in
private theorem part_chart (z : Space (K := K) D) : part D (chart D A z) = part D A + z.1 := by
  ext v
  change chart D A z (v : H) = _
  rw [chart_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.property, map_zero, add_zero]

private theorem coord_chart {z : Space (K := K) D} (hi : Function.Injective (part D A + z.1)) :
    coord D A (chart D A z) = z := by
  rw [coord, part_chart, add_sub_cancel_left]
  refine Prod.ext rfl ?_
  apply ContinuousLinearMap.ext
  intro v
  change left (part D A + z.1) (chart D A z (v : H)) = z.2 v
  rw [chart_apply, proj_mem, zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    left_apply hi]

private theorem chart_coord (X : H →L[ℝ] K) (hi : Function.Injective (part D X))
    (hr : LinearMap.range (part D X).toLinearMap = LinearMap.range X.toLinearMap) :
    chart D A (coord D A X) = X := by
  ext v
  rw [chart_apply]
  change (part D A + (part D X - part D A)) (Dᗮ.orthogonalProjectionOnto v +
    left (part D X) (X (D.orthogonalProjectionOnto v))) = X v
  rw [add_sub_cancel, map_add, apply_left hi (by rw [hr]; exact ⟨_, rfl⟩)]
  exact (map_add X _ _).symm.trans (congrArg X (split D v))

omit [FiniteDimensional ℝ K] in
private theorem chart_smooth : ContDiffAt ℝ 2 (chart D A) 0 := by
  have hf : ContDiffAt ℝ 2 (fun z : Space (K := K) D => z) 0 := contDiffAt_id
  exact (contDiffAt_const.add hf.fst).clm_comp
    (contDiffAt_const.add (hf.snd.clm_comp contDiffAt_const))

omit [FiniteDimensional ℝ K] in
private theorem chart_deriv (z : Space (K := K) D) (v : H) :
    fderiv ℝ (chart D A) 0 z v = part D A (z.2 (D.orthogonalProjectionOnto v)) +
      z.1 (Dᗮ.orthogonalProjectionOnto v) := by
  have hfst := (ContinuousLinearMap.fst ℝ (Dᗮ →L[ℝ] K) (D →L[ℝ] Dᗮ)).hasFDerivAt
    (x := (0 : Space (K := K) D))
  let L : Space (K := K) D →L[ℝ] (H →L[ℝ] Dᗮ) :=
    ((ContinuousLinearMap.compL ℝ H D Dᗮ).flip D.orthogonalProjectionOnto).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have h1 := L.hasFDerivAt (x := 0)
  have h := HasFDerivAt.clm_comp (𝕜 := ℝ) (E := Space (K := K) D) (F := H) (G := ↥Dᗮ) (H := K)
    (hfst.const_add (part D A)) (h1.const_add Dᗮ.orthogonalProjectionOnto)
  rw [show fderiv ℝ (chart D A) 0 = _ from h.fderiv]
  change (part D A + 0) (z.2 (D.orthogonalProjectionOnto v)) +
    z.1 (Dᗮ.orthogonalProjectionOnto v + (0 : D →L[ℝ] Dᗮ) (D.orthogonalProjectionOnto v)) = _
  simp

omit [FiniteDimensional ℝ K] in
private theorem chart_injective (hi : Function.Injective (part D A)) :
    Function.Injective (fderiv ℝ (chart D A) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have h (v : H) := (chart_deriv D A z v).symm.trans (congrArg (fun T : H →L[ℝ] K => T v) hz)
  refine Prod.ext ?_ ?_
  · ext v
    simpa only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.property, map_zero, zero_add]
      using! h (v : H)
  · ext v
    have hv := h (v : H)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, proj_mem, map_zero, add_zero] at hv
    have he := hi (hv.trans (map_zero (part D A)).symm)
    exact congrArg Subtype.val he

omit [FiniteDimensional ℝ K] in
private theorem chart_rank {z : Space (K := K) D} (hi : Function.Injective (part D A + z.1)) :
    finrank ℝ (LinearMap.range (chart D A z).toLinearMap) = finrank ℝ Dᗮ := by
  have hh : LinearMap.range (chart D A z).toLinearMap =
      LinearMap.range (part D A + z.1).toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨Dᗮ.orthogonalProjectionOnto v + z.2 (D.orthogonalProjectionOnto v), rfl⟩
    · rw [← part_chart]
      rintro _ ⟨v, rfl⟩
      exact ⟨v.val, rfl⟩
  rw [hh]
  exact LinearMap.finrank_range_of_inj (f := (part D A + z.1).toLinearMap) hi

private theorem mem_deriv_iff (hi : Function.Injective (part D A))
    (hr : LinearMap.range (part D A).toLinearMap = LinearMap.range A.toLinearMap) (T : H →L[ℝ] K) :
    T ∈ (fderiv ℝ (chart D A) 0).range ↔ ∀ v ∈ D, T v ∈ LinearMap.range A.toLinearMap := by
  constructor
  · rintro ⟨z, rfl⟩ v hv
    rw [← hr]
    change fderiv ℝ (chart D A) 0 z v ∈ _
    rw [chart_deriv, proj_mem D ⟨v, hv⟩, map_zero, add_zero]
    exact ⟨_, rfl⟩
  · intro ht
    refine ⟨(part D T, (left (part D A)).comp (T.comp D.subtypeL)), ?_⟩
    ext v
    change fderiv ℝ (chart D A) 0 _ v = T v
    rw [chart_deriv]
    change part D A (left (part D A) (T (D.orthogonalProjectionOnto v))) +
      T (Dᗮ.orthogonalProjectionOnto v) = _
    rw [apply_left hi (by rw [hr]; exact ht _ (D.orthogonalProjectionOnto v).property), add_comm]
    exact (map_add T _ _).symm.trans (congrArg T (split D v))

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
private theorem part_contDiff : ContDiff ℝ 2 (part (K := K) D) :=
  contDiff_id.clm_comp contDiff_const

private theorem coord_continuousAt (hi : Function.Injective (part D A)) :
    ContinuousAt (coord D A) A := by
  have hp := (part_contDiff (K := K) D).continuous.continuousAt (x := A)
  have hl := (left_continuousAt hi).comp hp
  have hc : ContinuousAt (fun X : H →L[ℝ] K => X.comp D.subtypeL) A :=
    continuousAt_id.clm_comp continuousAt_const
  exact (hp.sub continuousAt_const).prodMk_nhds (hl.clm_comp hc)

omit [FiniteDimensional ℝ K] in
private theorem part_range (X : H →L[ℝ] K) (hi : Function.Injective (part D X))
    (hr : finrank ℝ (LinearMap.range X.toLinearMap) = finrank ℝ Dᗮ) :
    LinearMap.range (part D X).toLinearMap = LinearMap.range X.toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((LinearMap.finrank_range_of_inj (f := (part D X).toLinearMap) hi).trans hr.symm)
  rintro _ ⟨v, rfl⟩
  exact ⟨v.val, rfl⟩

end FixedRank

open FixedRank in
theorem exists_fixedRank_chart (X : EuclideanSpace ℝ (ι × κ)) :
    ∃ (E : Type _) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (φ : E → EuclideanSpace ℝ (ι × κ)) (ψ : EuclideanSpace ℝ (ι × κ) → E),
      IsEmbeddedChartAt (fixedRank X) X φ ψ ∧
      ∀ T, T ∈ (fderiv ℝ φ 0).range ↔ ∀ v ∈ LinearMap.ker (frobeniusEquiv ι κ X).toLinearMap,
        frobeniusEquiv ι κ T v ∈ LinearMap.range (frobeniusEquiv ι κ X).toLinearMap := by
  let e := frobeniusEquiv ι κ
  let A := e X
  let D := LinearMap.ker A.toLinearMap
  let E := Space (K := EuclideanSpace ℝ ι) D
  let φ := e.symm ∘ chart D A
  let ψ := coord D A ∘ e
  have hi : Function.Injective (part D A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (v.property v.val hv)
  have hr : matrixRank X = finrank ℝ Dᗮ := by
    rw [show Dᗮ = A.toLinearMap.adjoint.range from A.toLinearMap.orthogonal_ker,
      LinearMap.finrank_range_adjoint]
    rfl
  have heq := part_range D A hi hr
  have h0 : chart D A 0 = A := by
    apply ContinuousLinearMap.ext
    intro v
    rw [chart_apply]
    have hv : A (D.orthogonalProjectionOnto v) = 0 := (D.orthogonalProjectionOnto v).property
    have he := congrArg A (split D v)
    rw [map_add, hv, add_zero] at he
    change (part D A + 0) (Dᗮ.orthogonalProjectionOnto v + 0) = A v
    rw [add_zero, add_zero]
    exact he
  have hz : ∀ᶠ z in 𝓝 (0 : E), Function.Injective ⇑(part D A + z.1) := by
    have hc : ContinuousAt (fun z : E => part D A + z.1) 0 := continuousAt_const.add continuousAt_fst
    exact hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show Function.Injective ⇑(part D A + (0 : E).1) by simpa using hi))
  have hd := (chart_smooth D A).differentiableAt (by norm_num)
  have hφ : fderiv ℝ φ 0 = e.symm.toContinuousLinearMap.comp (fderiv ℝ (chart D A) 0) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  refine ⟨E, inferInstance, inferInstance, inferInstance, φ, ψ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (congrArg e.symm h0).trans (e.symm_apply_apply X)
  · exact e.symm.contDiff.contDiffAt.comp 0 (chart_smooth D A)
  · rw [hφ]
    exact e.symm.injective.comp (chart_injective D A hi)
  · filter_upwards [hz] with z h
    change finrank ℝ (LinearMap.range (e (e.symm (chart D A z))).toLinearMap) = matrixRank X
    rw [e.apply_symm_apply, chart_rank D A h, hr]
  · have hc : ContinuousAt ψ X := (coord_continuousAt D A hi).comp e.continuous.continuousAt
    have he : ψ X = 0 := by
      have hl := coord_chart D A hz.self_of_nhds
      rw [h0] at hl
      exact hl
    exact he ▸ hc.continuousWithinAt
  · filter_upwards [hz] with z h
    rw [show ψ (φ z) = coord D A (e (e.symm (chart D A z))) from rfl, e.apply_symm_apply,
      coord_chart D A h]
  · have hc : ContinuousAt (fun Y => part D (e Y)) X :=
      (part_contDiff D).continuous.continuousAt.comp e.continuous.continuousAt
    have he : ∀ᶠ Y in 𝓝 X, Function.Injective (part D (e Y)) :=
      hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with Y hy hm
    have heqY := part_range D (e Y) hy (Eq.trans (show matrixRank Y = matrixRank X from hm) hr)
    exact (congrArg e.symm (chart_coord D A (e Y) hy heqY)).trans (e.symm_apply_apply Y)
  · intro T
    rw [hφ, ← mem_deriv_iff D A hi heq (e T)]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, (e.apply_symm_apply _).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (congrArg e.symm hz).trans (e.symm_apply_apply _)⟩

theorem mem_posTangentConeAt_fixedRank_iff {X T : EuclideanSpace ℝ (ι × κ)} :
    T ∈ posTangentConeAt (fixedRank X) X ↔
      ∀ v ∈ LinearMap.ker (frobeniusEquiv ι κ X).toLinearMap,
        frobeniusEquiv ι κ T v ∈ LinearMap.range (frobeniusEquiv ι κ X).toLinearMap := by
  obtain ⟨_, _, _, _, φ, ψ, h, he⟩ := exists_fixedRank_chart X
  rw [h.posTangentConeAt_eq]
  exact he T

theorem mem_regularNormalConeAt_fixedRank_iff {X Z : EuclideanSpace ℝ (ι × κ)} :
    Z ∈ regularNormalConeAt (fixedRank X) X ↔
      LinearMap.range (frobeniusEquiv ι κ X).adjoint.toLinearMap ≤
        LinearMap.ker (frobeniusEquiv ι κ Z).toLinearMap ∧
      LinearMap.range (frobeniusEquiv ι κ Z).toLinearMap ≤
        (LinearMap.range (frobeniusEquiv ι κ X).toLinearMap)ᗮ := by
  obtain ⟨_, _, _, _, φ, ψ, h, he⟩ := exists_fixedRank_chart X
  rw [h.regularNormalConeAt_eq]
  let e := frobeniusEquiv ι κ
  let A := e X
  let B := e Z
  constructor
  · intro hz
    have ho (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ)
        (ht : ∀ x ∈ LinearMap.ker A.toLinearMap,
          InnerProductSpace.rankOne ℝ u v x ∈ LinearMap.range A.toLinearMap) :
        ⟪B v, u⟫ = 0 := by
      rw [show B = frobeniusEquiv ι κ Z from rfl, ← frobenius_inner_rankOne, real_inner_comm]
      apply hz
      apply (he _).mpr
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ht
    constructor
    · rintro _ ⟨u, rfl⟩
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      refine ho (B (A.adjoint u)) (A.adjoint u) ?_
      intro x hx
      rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left,
        show A x = 0 from hx, inner_zero_right, zero_smul]
      exact Submodule.zero_mem _
    · rintro _ ⟨v, rfl⟩ u hu
      rw [real_inner_comm]
      exact ho u v fun _ _ => Submodule.smul_mem _ _ hu
  · rintro ⟨hk, hr⟩ T ht
    have ht' := (he T).mp ht
    have hp := (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSymmetric
    let b := hp.eigenvectorBasis rfl
    rw [frobenius_inner_eq_sum _ _ b]
    apply Finset.sum_eq_zero
    intro i _
    let r := hp.eigenvalues rfl i
    have hev : A.adjoint (A (b i)) = r • b i := hp.apply_eigenvectorBasis rfl i
    by_cases hzero : r = 0
    · rw [hzero, zero_smul] at hev
      have hh := A.adjoint_inner_left (b i) (A (b i))
      rw [hev, inner_zero_left] at hh
      exact hr (show B (b i) ∈ LinearMap.range B.toLinearMap from ⟨b i, rfl⟩) _
        (ht' _ ((inner_self_eq_zero (𝕜 := ℝ)).mp hh.symm))
    · have hv : b i ∈ LinearMap.range A.adjoint.toLinearMap :=
        ⟨r⁻¹ • A (b i), by change A.adjoint _ = _; rw [map_smul, hev, inv_smul_smul₀ hzero]⟩
      rw [show frobeniusEquiv ι κ Z (b i) = 0 from hk hv, inner_zero_right]

end Optimlib
