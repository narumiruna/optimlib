module

public import Optimlib.Algorithm.IdentifiedConvergence
public import Optimlib.Algorithm.ProximalIdentification
public import Mathlib.Basic.Real.Sign

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {ι : Type*} {r : ℝ} {p u w : EuclideanSpace ℝ ι}

def lassoManifold (p : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {w | ∀ j, Real.sign (w j) = Real.sign (p j)}

theorem zero_iff_of_mem_lassoManifold (hw : w ∈ lassoManifold p) (j : ι) :
    w j = 0 ↔ p j = 0 := by
  rw [← Real.sign_eq_zero_iff, hw j, Real.sign_eq_zero_iff]

theorem support_eq_of_mem_lassoManifold (hw : w ∈ lassoManifold p) :
    Function.support w.ofLp = Function.support p.ofLp := by
  ext j
  exact not_congr (zero_iff_of_mem_lassoManifold hw j)

noncomputable def lassoTangent (p : EuclideanSpace ℝ ι) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  ⨅ (j : ι) (_ : p j = 0), LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j)

theorem mem_lassoTangent_iff : w ∈ lassoTangent p ↔ ∀ j, p j = 0 → w j = 0 := by
  simp only [lassoTangent, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

variable [Fintype ι]

theorem mem_lassoTangent_orthogonal_iff :
    u ∈ (lassoTangent p)ᗮ ↔ ∀ j, p j ≠ 0 → u j = 0 := by
  classical
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hu j hj
    have he : EuclideanSpace.single j (1 : ℝ) ∈ lassoTangent p := by
      refine mem_lassoTangent_iff.mpr fun i hi => ?_
      have hne : i ≠ j := by rintro rfl; contradiction
      simp [EuclideanSpace.single, hne]
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hu _ he
  · intro hu d hd
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Real.inner_apply]
    by_cases hj : p j = 0
    · rw [mem_lassoTangent_iff.mp hd j hj, zero_mul]
    rw [hu j hj, mul_zero]

theorem eventually_mem_lassoManifold_iff (p : EuclideanSpace ℝ ι) :
    ∀ᶠ w in 𝓝 p, w ∈ lassoManifold p ↔ w - p ∈ lassoTangent p := by
  have hs : ∀ᶠ w in 𝓝 p, ∀ j, p j ≠ 0 → Real.sign (w j) = Real.sign (p j) := by
    refine eventually_all.mpr fun j => ?_
    have h := (PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).tendsto p
    rcases lt_trichotomy (p j) 0 with hj | hj | hj
    · filter_upwards [h.eventually_lt_const hj] with w hw _
      rw [Real.sign_of_neg hw, Real.sign_of_neg hj]
    · exact .of_forall fun _ hne => (hne hj).elim
    · filter_upwards [h.eventually_const_lt hj] with w hw _
      rw [Real.sign_of_pos hw, Real.sign_of_pos hj]
  filter_upwards [hs] with w hw
  rw [mem_lassoTangent_iff]
  constructor
  · intro hm j hj
    simp [(zero_iff_of_mem_lassoManifold hm j).mpr hj, hj]
  · intro ht j
    by_cases hj : p j = 0
    · rw [sub_eq_zero.mp (show w j - p j = 0 from ht j hj)]
    exact hw j hj

private theorem mem_lasso_subdiff_iff (hr : 0 < r) :
    u ∈ convexSubdiff (lassoPenalty r) p ↔
      ∀ j, |u j| ≤ r ∧ (p j ≠ 0 → u j = r * Real.sign (p j)) := by
  rw [mem_convexSubdiff_lassoPenalty_iff hr]
  refine forall_congr' fun j => and_congr_right fun _ => ?_
  by_cases hj : p j = 0
  · simp [hj]
  have he : Real.sign (p j) * p j = |p j| := by
    rcases lt_or_gt_of_ne hj with h | h
    · rw [Real.sign_of_neg h, neg_one_mul, abs_of_neg h]
    · rw [Real.sign_of_pos h, one_mul, abs_of_pos h]
  rw [← he, ← mul_assoc, mul_left_inj' hj, imp_iff_right hj]

private noncomputable def lassoCenter (r : ℝ) (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j => r * Real.sign (p j))

private theorem lassoCenter_mem (hr : 0 < r) (p : EuclideanSpace ℝ ι) :
    lassoCenter r p ∈ convexSubdiff (lassoPenalty r) p := by
  refine (mem_lasso_subdiff_iff hr).mpr fun j => ⟨?_, fun _ => rfl⟩
  change |r * Real.sign (p j)| ≤ r
  rcases Real.sign_apply_eq (p j) with h | h | h <;> simp [h, abs_of_pos hr, hr.le]

private theorem eventually_lasso_subdiff (hr : 0 < r)
    (hu : u ∈ convexSubdiff (lassoPenalty r) p) (hlt : ∀ j, p j = 0 → |u j| < r) :
    ∀ᶠ v in 𝓝 u, v - u ∈ (lassoTangent p)ᗮ → v ∈ convexSubdiff (lassoPenalty r) p := by
  have hs : ∀ᶠ v in 𝓝 u, ∀ j, p j = 0 → |v j| < r := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : p j = 0
    · have hc := (PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).abs.tendsto u
      exact (hc.eventually_lt_const (hlt j hj)).mono fun _ hv _ => hv
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [hs] with v hv hd
  refine (mem_lasso_subdiff_iff hr).mpr fun j => ?_
  by_cases hj : p j = 0
  · exact ⟨(hv j hj).le, fun h => (h hj).elim⟩
  have he : v j - u j = 0 := mem_lassoTangent_orthogonal_iff.mp hd j hj
  rw [sub_eq_zero.mp he]
  exact (mem_lasso_subdiff_iff hr).mp hu j

theorem vectorSpan_convexSubdiff_lassoPenalty (hr : 0 < r) (p : EuclideanSpace ℝ ι) :
    vectorSpan ℝ (convexSubdiff (lassoPenalty r) p) = (lassoTangent p)ᗮ := by
  have ha := lassoCenter_mem hr p
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ ha, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    refine mem_lassoTangent_orthogonal_iff.mpr fun j hj => ?_
    exact sub_eq_zero.mpr (((mem_lasso_subdiff_iff hr).mp hv j).2 hj)
  · intro d hd
    have hlim : Tendsto (fun t : ℝ => t • d + lassoCenter r p) (𝓝[>] 0) (𝓝 (lassoCenter r p)) := by
      have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using (h.smul_const d).add_const (lassoCenter r p)
    have hs := eventually_lasso_subdiff hr ha (fun j hj => by simpa [lassoCenter, hj] using hr)
    obtain ⟨t, ht, hv⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually hs)).exists
    have hv' := hv (by rw [add_sub_cancel_right]; exact Submodule.smul_mem _ _ hd)
    have hmem := vsub_mem_vectorSpan ℝ hv' ha
    rw [vsub_eq_sub, add_sub_cancel_right] at hmem
    simpa only [inv_smul_smul₀ (show 0 < t from ht).ne'] using
      (vectorSpan ℝ (convexSubdiff (lassoPenalty r) p)).smul_mem t⁻¹ hmem

theorem mem_intrinsicInterior_convexSubdiff_lassoPenalty_iff (hr : 0 < r) :
    u ∈ intrinsicInterior ℝ (convexSubdiff (lassoPenalty r) p) ↔
      u ∈ convexSubdiff (lassoPenalty r) p ∧ ∀ j, p j = 0 → |u j| < r := by
  constructor
  · intro hu
    refine ⟨intrinsicInterior_subset hu, ?_⟩
    obtain ⟨v, hv, a, b, ha, hb, hab, rfl⟩ :=
      exists_openSegment_of_mem_intrinsicInterior hu (lassoCenter_mem hr p)
    intro j hj
    have h0 : lassoCenter r p j = 0 := by simp [lassoCenter, hj]
    rw [PiLp.add_apply, PiLp.smul_apply, h0, smul_zero, zero_add, PiLp.smul_apply,
      smul_eq_mul, abs_mul, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left (((mem_lasso_subdiff_iff hr).mp hv j).1) hb.le).trans_lt
      (mul_lt_of_lt_one_left hr (by linarith))
  · rintro ⟨hu, hlt⟩
    refine mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨hu, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lasso_subdiff hr hu hlt).filter_mono nhdsWithin_le_nhds] with v hv h
    apply h
    rw [← vectorSpan_convexSubdiff_lassoPenalty hr]
    exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hv (subset_affineSpan ℝ _ hu)

theorem convexSubdiff_lassoPenalty_eq_of_mem_lassoManifold (hr : 0 < r) (hw : w ∈ lassoManifold p) :
    convexSubdiff (lassoPenalty r) w = convexSubdiff (lassoPenalty r) p := by
  ext v
  rw [mem_lasso_subdiff_iff hr, mem_lasso_subdiff_iff hr]
  refine forall_congr' fun j => ?_
  rw [hw j, ne_eq, zero_iff_of_mem_lassoManifold hw j]

private theorem lassoPenalty_eq_inner (hr : 0 < r) (hu : u ∈ convexSubdiff (lassoPenalty r) p) :
    lassoPenalty r p = (⟪u, p⟫ : ℝ) := by
  rw [lassoPenalty, EReal.coe_eq_coe_iff]
  change r * ∑ j, |p j| = ⟪u, p⟫
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply, ((mem_convexSubdiff_lassoPenalty_iff hr).mp hu j).2]

theorem isPartlySmoothAt_lassoPenalty (hr : 0 < r) (p : EuclideanSpace ℝ ι) :
    IsPartlySmoothAt (lassoPenalty r) (lassoManifold p) p := by
  have he : ∀ᶠ w in 𝓝[lassoManifold p] p,
      convexSubdiff (lassoPenalty r) w = convexSubdiff (lassoPenalty r) p := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact convexSubdiff_lassoPenalty_eq_of_mem_lassoManifold hr hw
  refine IsPartlySmoothAt.of_affine (eventually_mem_lassoManifold_iff p) (EReal.coe_ne_top _)
    (EReal.coe_ne_bot _) (lassoCenter r p) ?_ he (vectorSpan_convexSubdiff_lassoPenalty hr p)
  filter_upwards [he] with w hw
  have hu := lassoCenter_mem hr p
  rw [lassoPenalty_eq_inner hr (show lassoCenter r p ∈ convexSubdiff (lassoPenalty r) w by rwa [hw]),
    lassoPenalty_eq_inner hr hu, ← EReal.coe_add, inner_sub_right, add_sub_cancel]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {x : ℕ → EuclideanSpace ℝ ι} {t : ℝ}

theorem lasso_nondegenerate_iff (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) Set.univ p) :
    -gradient (lassoSmooth B b) p ∈ intrinsicInterior ℝ (convexSubdiff (lassoPenalty r) p) ↔
      ∀ j, p j = 0 → |B.adjoint (B p - b) j| < r := by
  rw [(hasGradientAt_lassoSmooth B b p).gradient, mem_intrinsicInterior_convexSubdiff_lassoPenalty_iff hr,
    and_iff_right ((lasso_minimizer_iff B b hr).mp hp)]
  simp only [PiLp.neg_apply, abs_neg]

theorem lasso_proximalGradient_tendsto (hr : 0 < r) (ht : 0 < t) (hLt : ‖B‖ ^ 2 * t ≤ 1)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t (x k)) :
    ∃ p, IsMinOn (lassoObjective B b r) Set.univ p ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨q, hq⟩ := exists_lasso_minimizer B b hr
  obtain ⟨p, hp, hx⟩ := proximalGradient_tendsto (convexOn_lassoSmooth B b)
    (differentiable_lassoSmooth B b) (lipschitzWith_gradient_lassoSmooth B b)
    (isProperFunction_lassoPenalty ι r) (convex_realEpigraph_lassoPenalty ι hr.le)
    (lowerSemicontinuous_lassoPenalty ι r) ht (by rw [NNReal.coe_pow]; exact hLt)
    ⟨q, (mem_minimizers_lassoSmooth_iff B b r q).mpr hq⟩ hstep
  exact ⟨p, (mem_minimizers_lassoSmooth_iff B b r p).mp hp, hx⟩

theorem lasso_identifies (hr : 0 < r) (ht : 0 < t)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t (x k))
    (hp : IsMinOn (lassoObjective B b r) Set.univ p) (hx : Tendsto x atTop (𝓝 p))
    (hstrict : ∀ j, p j = 0 → |B.adjoint (B p - b) j| < r) :
    ∀ᶠ k in atTop, x k ∈ lassoManifold p :=
  (isPartlySmoothAt_lassoPenalty hr p).identifies_proximalGradient
    (lipschitzWith_gradient_lassoSmooth B b) (isProperFunction_lassoPenalty ι r)
    (convex_realEpigraph_lassoPenalty ι hr.le) (lowerSemicontinuous_lassoPenalty ι r)
    ht hstep hx ((lasso_nondegenerate_iff B b hr hp).mpr hstrict)

end Optimlib
