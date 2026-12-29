module

public import Mathlib.Analysis.Convex.Extreme
public import Optimlib.Algorithm.ProximalIdentification
public import Optimlib.Convex.Polyhedron
public import Optimlib.Variational.ConvexNormal
public import Optimlib.Variational.Hoffman
import Optimlib.Algorithm.HalfspaceCorrection
import Optimlib.Convex.Epigraph

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C F : Set H} {p x : H}

def minimalFaceAt (C : Set H) (p : H) : Set H :=
  ⋂₀ {F | Convex ℝ F ∧ IsExtreme ℝ C F ∧ p ∈ F}

theorem mem_minimalFaceAt (C : Set H) (p : H) : p ∈ minimalFaceAt C p :=
  Set.mem_sInter.mpr fun _ h => h.2.2

theorem convex_minimalFaceAt (C : Set H) (p : H) : Convex ℝ (minimalFaceAt C p) :=
  convex_sInter fun _ h => h.1

theorem isExtreme_minimalFaceAt (hc : Convex ℝ C) (hp : p ∈ C) :
    IsExtreme ℝ C (minimalFaceAt C p) :=
  isExtreme_sInter ⟨C, hc, IsExtreme.rfl, hp⟩ fun _ h => h.2.1

theorem minimalFaceAt_eq_of_mem_intrinsicInterior (hc : Convex ℝ F) (he : IsExtreme ℝ C F)
    (hp : p ∈ intrinsicInterior ℝ F) : minimalFaceAt C p = F := by
  refine Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨hc, he, intrinsicInterior_subset hp⟩) ?_
  intro x hx
  obtain ⟨y, hy, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hp hx
  exact Set.mem_sInter.mpr fun _ h =>
    h.2.1.left_mem_of_mem_openSegment (he.subset hx) (he.subset hy) h.2.2 hseg

namespace Mixed

variable {κ τ : Type*} {B : H →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : H →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}

def activeKernel (B : H →L[ℝ] EuclideanSpace ℝ κ) (A : H →L[ℝ] EuclideanSpace ℝ τ)
    (I : Set κ) : Submodule ℝ H where
  carrier := {v | A v = 0 ∧ ∀ i ∈ I, B v i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by simp [hx, hy], fun i hi => by simp [hx' i hi, hy' i hi]⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    exact ⟨by simp [hx], fun i hi => by simp [hx' i hi]⟩

theorem mem_activeKernel_iff {I : Set κ} :
    x ∈ activeKernel B A I ↔ A x = 0 ∧ ∀ i ∈ I, B x i = 0 := Iff.rfl

private def tightFace (B : H →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : H →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) (p : H) : Set H :=
  {x | x ∈ polyhedron B d A b ∧ {i | B p i = d i} ⊆ {i | B x i = d i}}

private theorem convex_tightFace : Convex ℝ (tightFace B d A b p) := by
  intro x hx y hy r s hr hs hrs
  refine ⟨convex_polyhedron hx.1 hy.1 hr hs hrs, fun i hi => ?_⟩
  have hx' : B x i = d i := hx.2 hi
  have hy' : B y i = d i := hy.2 hi
  change B (r • x + s • y) i = d i
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    hx', hy', ← add_smul, hrs, one_smul]

private theorem isExtreme_tightFace : IsExtreme ℝ (polyhedron B d A b) (tightFace B d A b p) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x hx y hy _ hz ⟨r, s, hr, hs, hrs, rfl⟩
  refine ⟨hx, fun i hi => ?_⟩
  have h : B (r • x + s • y) i = d i := hz.2 hi
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul] at h
  refine (show B x i ≤ d i from hx.1 i).eq_of_not_lt fun hlt => ?_
  have hlt' := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hr)
    (mul_le_mul_of_nonneg_left (show B y i ≤ d i from hy.1 i) hs.le)
  rw [h, ← add_mul, hrs, one_mul] at hlt'
  exact lt_irrefl _ hlt'

private theorem sub_mem_activeKernel (hp : p ∈ polyhedron B d A b) (hx : x ∈ tightFace B d A b p) :
    x - p ∈ activeKernel B A {i | B p i = d i} := by
  refine ⟨by rw [map_sub, hx.1.2, hp.2, sub_self], fun i hi => ?_⟩
  rw [map_sub, PiLp.sub_apply, show B x i = d i from hx.2 hi, show B p i = d i from hi, sub_self]

variable [Fintype κ]

private theorem eventually_mem_of_sub_mem_activeKernel (hp : p ∈ polyhedron B d A b) :
    ∀ᶠ x in 𝓝 p, x - p ∈ activeKernel B A {i | B p i = d i} →
      x ∈ polyhedron B d A b ∧ {i | B x i = d i} = {i | B p i = d i} := by
  have hslack : ∀ᶠ x in 𝓝 p, ∀ i, B p i ≠ d i → B x i < d i := by
    refine eventually_all.mpr fun i => ?_
    rcases (show B p i ≤ d i from hp.1 i).eq_or_lt with hi | hi
    · exact .of_forall fun _ h => (h hi).elim
    · have hc : Continuous (fun x => B x i) := ((EuclideanSpace.proj i).comp B).continuous
      filter_upwards [(hc.tendsto p).eventually_lt_const hi] with x hx
      exact fun _ => hx
  filter_upwards [hslack] with x hx
  rintro ⟨hA, hB⟩
  have he (i : κ) (hi : B p i = d i) : B x i = d i := by
    have h := hB i hi
    rwa [map_sub, PiLp.sub_apply, hi, sub_eq_zero] at h
  rw [map_sub, hp.2, sub_eq_zero] at hA
  refine ⟨⟨fun i => ?_, hA⟩, Set.ext fun i => ⟨fun h => ?_, he i⟩⟩
  · by_cases hi : B p i = d i
    · exact (he i hi).le
    · exact (hx i hi).le
  · exact by_contra fun hi => (hx i hi).ne h

private theorem mem_intrinsicInterior_tightFace (hp : p ∈ polyhedron B d A b) :
    p ∈ intrinsicInterior ℝ (tightFace B d A b p) := by
  have hle : affineSpan ℝ (tightFace B d A b p) ≤
      AffineSubspace.mk' p (activeKernel B A {i | B p i = d i}) :=
    affineSpan_le.mpr fun _ hx => AffineSubspace.mem_mk'.mpr (sub_mem_activeKernel hp hx)
  refine mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨⟨hp, Set.Subset.rfl⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_mem_of_sub_mem_activeKernel hp).filter_mono nhdsWithin_le_nhds] with x hx h
  obtain ⟨hxC, he⟩ := h (AffineSubspace.mem_mk'.mp (hle hx))
  exact ⟨hxC, he.symm.subset⟩

private theorem minimalFaceAt_eq_tightFace (hp : p ∈ polyhedron B d A b) :
    minimalFaceAt (polyhedron B d A b) p = tightFace B d A b p :=
  minimalFaceAt_eq_of_mem_intrinsicInterior convex_tightFace isExtreme_tightFace
    (mem_intrinsicInterior_tightFace hp)

theorem mem_minimalFaceAt_iff (hp : p ∈ polyhedron B d A b) :
    x ∈ minimalFaceAt (polyhedron B d A b) p ↔
      x ∈ polyhedron B d A b ∧ {i | B p i = d i} ⊆ {i | B x i = d i} := by
  rw [minimalFaceAt_eq_tightFace hp]
  rfl

theorem mem_intrinsicInterior_minimalFaceAt_iff (hp : p ∈ polyhedron B d A b) :
    x ∈ intrinsicInterior ℝ (minimalFaceAt (polyhedron B d A b) p) ↔
      x ∈ polyhedron B d A b ∧ {i | B x i = d i} = {i | B p i = d i} := by
  constructor
  · intro hx
    obtain ⟨hxC, h₁⟩ := (mem_minimalFaceAt_iff hp).mp (intrinsicInterior_subset hx)
    have he := minimalFaceAt_eq_of_mem_intrinsicInterior (convex_minimalFaceAt _ _)
      (isExtreme_minimalFaceAt convex_polyhedron hp) hx
    have hpx : p ∈ minimalFaceAt (polyhedron B d A b) x := he.symm ▸ mem_minimalFaceAt _ _
    exact ⟨hxC, Set.Subset.antisymm ((mem_minimalFaceAt_iff hxC).mp hpx).2 h₁⟩
  · rintro ⟨hx, he⟩
    have h : minimalFaceAt (polyhedron B d A b) p = tightFace B d A b x := by
      rw [minimalFaceAt_eq_tightFace hp, tightFace, tightFace, he]
    rw [h]
    exact mem_intrinsicInterior_tightFace hx

theorem eventually_mem_intrinsicInterior_minimalFaceAt_iff (hp : p ∈ polyhedron B d A b) :
    ∀ᶠ x in 𝓝 p, x ∈ intrinsicInterior ℝ (minimalFaceAt (polyhedron B d A b) p) ↔
      x - p ∈ activeKernel B A {i | B p i = d i} := by
  filter_upwards [eventually_mem_of_sub_mem_activeKernel hp] with x hx
  rw [mem_intrinsicInterior_minimalFaceAt_iff hp]
  exact ⟨fun h => sub_mem_activeKernel hp ⟨h.1, h.2.symm.subset⟩, hx⟩

variable [FiniteDimensional ℝ H]

theorem posTangentConeAt_intrinsicInterior_minimalFaceAt (hp : p ∈ polyhedron B d A b) :
    posTangentConeAt (intrinsicInterior ℝ (minimalFaceAt (polyhedron B d A b) p)) p =
      (activeKernel B A {i | B p i = d i} : Set H) := by
  let T := activeKernel B A {i | B p i = d i}
  have hd : HasFDerivAt (fun t : T => p + (t : H)) T.subtypeL 0 :=
    T.subtypeL.hasFDerivAt.const_add p
  have hc := IsEmbeddedChartAt.affine (eventually_mem_intrinsicInterior_minimalFaceAt_iff hp)
  rw [hc.posTangentConeAt_eq, hd.fderiv]
  exact congrArg SetLike.coe T.range_subtype

theorem regularNormalConeAt_polyhedron (hp : p ∈ polyhedron B d A b) :
    regularNormalConeAt (polyhedron B d A b) p =
      (conePolar (activeDirections B A {i | B p i = d i}) : Set H) := by
  ext v
  rw [mem_regularNormalConeAt_iff_of_convex convex_polyhedron, and_iff_right hp,
    SetLike.mem_coe, mem_conePolar]
  constructor
  · intro hv u hu
    obtain ⟨t, ht, hmem⟩ := exists_step_mem_polyhedron hp hu
    have h := hv _ hmem
    rw [add_sub_cancel_left, real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right h ht
  · intro hv y hy
    refine hv _ ⟨by rw [map_sub, hy.2, hp.2, sub_self], fun i hi => ?_⟩
    rw [map_sub, PiLp.sub_apply, show B p i = d i from hi, sub_nonpos]
    exact hy.1 i

theorem vectorSpan_regularNormalConeAt (hp : p ∈ polyhedron B d A b) :
    vectorSpan ℝ (regularNormalConeAt (polyhedron B d A b) p) =
      (activeKernel B A {i | B p i = d i})ᗮ := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (zero_mem_regularNormalConeAt_iff.mpr hp),
    regularNormalConeAt_polyhedron hp]
  simp only [vsub_eq_sub, sub_zero, Set.image_id']
  let I := {i | B p i = d i}
  have hsub : (activeKernel B A I : Set H) ⊆ activeDirections B A I :=
    fun _ h => ⟨h.1, fun i hi => (h.2 i hi).le⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr fun v hv => (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
    exact le_antisymm (mem_conePolar.mp hv u (hsub hu))
      (by simpa using mem_conePolar.mp hv (-u) (hsub ((activeKernel B A I).neg_mem hu)))
  · rw [← Submodule.orthogonal_le_orthogonal_iff, Submodule.orthogonal_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    refine ⟨PiLp.ext fun i => ?_, fun i hi => ?_⟩
    · change A v i = 0
      rw [← inner_rowNormal]
      refine hv _ (Submodule.subset_span (mem_conePolar.mpr fun u hu => ?_))
      rw [inner_rowNormal, hu.1]
      exact le_rfl
    · rw [← inner_rowNormal]
      refine hv _ (Submodule.subset_span (mem_conePolar.mpr fun u hu => ?_))
      rw [inner_rowNormal]
      exact hu.2 i hi

end Mixed

variable [FiniteDimensional ℝ H]

theorem IsPolyhedralSet.isPartlySmoothAt_convexIndicator (hC : IsPolyhedralSet C) (hp : p ∈ C) :
    IsPartlySmoothAt (convexIndicator C) (intrinsicInterior ℝ (minimalFaceAt C p)) p := by
  obtain ⟨κ, τ, _, _, B, d, A, b, rfl⟩ := isPolyhedralSet_iff_exists_polyhedron.mp hC
  refine IsPartlySmoothAt.of_affine (Mixed.eventually_mem_intrinsicInterior_minimalFaceAt_iff hp)
    (by simp [hp]) (by simp [hp]) 0 ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hxC := ((Mixed.mem_intrinsicInterior_minimalFaceAt_iff hp).mp hx).1
    simp [hp, hxC]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hxC, hI⟩ := (Mixed.mem_intrinsicInterior_minimalFaceAt_iff hp).mp hx
    rw [convexSubdiff_convexIndicator Mixed.convex_polyhedron,
      convexSubdiff_convexIndicator Mixed.convex_polyhedron,
      Mixed.regularNormalConeAt_polyhedron hxC, Mixed.regularNormalConeAt_polyhedron hp, hI]
  · rw [convexSubdiff_convexIndicator Mixed.convex_polyhedron,
      Mixed.vectorSpan_regularNormalConeAt hp]

theorem IsPolyhedralSet.identifies_minimalFaceAt (hC : IsPolyhedralSet C) {z v : ℕ → H} {u : H}
    (hz : Tendsto z atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 u))
    (hmem : ∀ᶠ k in atTop, v k ∈ regularNormalConeAt C (z k))
    (hu : u ∈ intrinsicInterior ℝ (regularNormalConeAt C p)) :
    ∀ᶠ k in atTop, z k ∈ intrinsicInterior ℝ (minimalFaceAt C p) ∧
      minimalFaceAt C (z k) = minimalFaceAt C p := by
  have hp := (intrinsicInterior_subset hu).1
  simp only [← convexSubdiff_convexIndicator hC.convex] at hmem hu
  filter_upwards [(hC.isPartlySmoothAt_convexIndicator hp).identifies hz hv hmem hu] with k hk
  exact ⟨hk, minimalFaceAt_eq_of_mem_intrinsicInterior (convex_minimalFaceAt _ _)
    (isExtreme_minimalFaceAt hC.convex hp) hk⟩

namespace Mixed

variable {κ τ : Type*} [Fintype κ] [Fintype τ] {B : H →L[ℝ] EuclideanSpace ℝ κ}
  {d : EuclideanSpace ℝ κ} {A : H →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}

theorem identifies_active {z v : ℕ → H} {u : H}
    (hz : Tendsto z atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 u))
    (hmem : ∀ᶠ k in atTop, v k ∈ regularNormalConeAt (polyhedron B d A b) (z k))
    (hu : u ∈ intrinsicInterior ℝ (regularNormalConeAt (polyhedron B d A b) p)) :
    ∀ᶠ k in atTop, z k ∈ intrinsicInterior ℝ (minimalFaceAt (polyhedron B d A b) p) ∧
      minimalFaceAt (polyhedron B d A b) (z k) = minimalFaceAt (polyhedron B d A b) p ∧
      {i | B (z k) i = d i} = {i | B p i = d i} := by
  have hC := isPolyhedralSet_polyhedron B d A b
  filter_upwards [hC.identifies_minimalFaceAt hz hv hmem hu] with k hk
  exact ⟨hk.1, hk.2, ((mem_intrinsicInterior_minimalFaceAt_iff
    (intrinsicInterior_subset hu).1).mp hk.1).2⟩

theorem proximalGradient_identifies {f : H → ℝ} {t : ℝ} {L : ℝ≥0} {z : ℕ → H}
    (hlip : LipschitzWith L (gradient f)) (ht : 0 < t)
    (hstep : ∀ k, z (k + 1) = proximalGradientStep f (convexIndicator (polyhedron B d A b)) t (z k))
    (hz : Tendsto z atTop (𝓝 p))
    (hu : -gradient f p ∈ intrinsicInterior ℝ (regularNormalConeAt (polyhedron B d A b) p)) :
    ∀ᶠ k in atTop, z k ∈ intrinsicInterior ℝ (minimalFaceAt (polyhedron B d A b) p) ∧
      minimalFaceAt (polyhedron B d A b) (z k) = minimalFaceAt (polyhedron B d A b) p ∧
      {i | B (z k) i = d i} = {i | B p i = d i} := by
  have hp := (intrinsicInterior_subset hu).1
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  refine identifies_active ((tendsto_add_atTop_iff_nat 1).mpr hz)
    (gradientMapping_sub_gradient_tendsto hlip hstep hz) (.of_forall fun k => ?_) hu
  rw [hstep, ← convexSubdiff_convexIndicator convex_polyhedron]
  refine gradientMapping_sub_gradient_mem_convexSubdiff
    (isProperFunction_convexIndicator_iff.mpr ⟨p, hp⟩)
    (convex_realEpigraph_convexIndicator convex_polyhedron) ?_ ht (z k)
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
  exact isClosed_polyhedron.prod isClosed_Ici

end Mixed

end Optimlib
