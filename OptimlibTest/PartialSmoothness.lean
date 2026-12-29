import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.PartialSmoothness

noncomputable section

theorem affine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (T : Submodule ℝ H) (p : H) :
    IsPartlySmoothAt (convexIndicator {x | x - p ∈ T}) {x | x - p ∈ T} p := by
  let M := {x | x - p ∈ T}
  have hp : p ∈ M := by simp [M]
  have hsub {x} (hx : x ∈ M) : convexSubdiff (convexIndicator M) x = (Tᗮ : Set H) := by
    ext v
    rw [mem_convexSubdiff_convexIndicator_iff, and_iff_right hx, SetLike.mem_coe,
      Submodule.mem_orthogonal']
    constructor
    · intro hv
      have hle (a : H) (ha : a ∈ T) : ⟪v, a⟫ ≤ 0 := by
        have hmem : x + a ∈ M := by
          change x + a - p ∈ T
          rw [add_sub_right_comm]
          exact T.add_mem hx ha
        simpa using hv (x + a) hmem
      exact fun a ha => le_antisymm (hle a ha) (by simpa using hle (-a) (T.neg_mem ha))
    · intro hv y hy
      exact (hv _ (by simpa using T.sub_mem hy hx)).le
  refine IsPartlySmoothAt.of_affine (T := T) (.of_forall fun _ => Iff.rfl)
    (by simp) (by simp) 0 ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp [hx]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hsub hx).trans (hsub hp).symm
  · rw [hsub hp, vectorSpan_eq_span_vsub_set_right ℝ Tᗮ.zero_mem]
    simp [vsub_eq_sub]

private theorem linear_subdiff (x : ℝ) : convexSubdiff (fun y : ℝ => (y : EReal)) x = {1} := by
  ext v
  rw [mem_convexSubdiff_coe_iff, Set.mem_singleton_iff]
  simp only [Real.inner_apply]
  constructor
  · intro h
    have h₁ := h (x + 1)
    have h₂ := h (x - 1)
    linarith
  · rintro rfl y
    simp

theorem full_dimension :
    IsPartlySmoothAt (fun x : ℝ => (x : EReal)) (Set.Ioi 0) 1 := by
  refine IsPartlySmoothAt.of_affine (T := ⊤) ?_ (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    1 ?_ (.of_forall fun x => (linear_subdiff x).trans (linear_subdiff 1).symm) ?_
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    simp [hx]
  · exact .of_forall fun x => by rw [← EReal.coe_add]; simp
  · rw [linear_subdiff, vectorSpan_singleton, Submodule.top_orthogonal_eq_bot]

theorem full_identified {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1)) :
    ∀ᶠ k in atTop, 0 < z k := by
  refine full_dimension.identifies hz (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · exact .of_forall fun k => by rw [linear_subdiff]; rfl
  · rw [linear_subdiff, intrinsicInterior_singleton]
    rfl

private theorem abs_subdiff : convexSubdiff (fun x : ℝ => ↑|x|) 0 = Set.Icc (-1) 1 := by
  ext u
  rw [mem_convexSubdiff_coe_iff]
  simp only [abs_zero, sub_zero, Real.inner_apply, zero_add, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨by simpa [neg_le] using h (-1), by simpa using h 1⟩
  · intro hu y
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)

theorem zero_dimension : IsPartlySmoothAt (fun x : ℝ => ↑|x|) {0} 0 := by
  refine IsPartlySmoothAt.of_affine (T := ⊥) (.of_forall fun x => by simp)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _) 0 ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp [Set.mem_singleton_iff.mp hx]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_singleton_iff.mp hx]
  · rw [abs_subdiff, Submodule.bot_orthogonal_eq_top, eq_top_iff]
    intro x _
    have hmem : (1 : ℝ) ∈ vectorSpan ℝ (Set.Icc (-1 : ℝ) 1) := by
      simpa using vsub_mem_vectorSpan ℝ (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
        (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
    simpa using (vectorSpan ℝ (Set.Icc (-1 : ℝ) 1)).smul_mem x hmem

theorem zero_identified {z v : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) (h : ∀ᶠ k in atTop, v k ∈ convexSubdiff (fun x : ℝ => ↑|x|) (z k)) :
    ∀ᶠ k in atTop, z k = 0 := by
  refine zero_dimension.identifies hz hv h ?_
  rw [abs_subdiff]
  exact interior_subset_intrinsicInterior (by norm_num [interior_Icc])

theorem boundary_fails :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧
      (∀ k, (1 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) (z k)) ∧ (∀ k, z k ≠ 0) ∧
      (1 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) 0 ∧
      (1 : ℝ) ∉ intrinsicInterior ℝ (convexSubdiff (fun x : ℝ => ↑|x|) 0) := by
  let z (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (k : ℕ) : 0 < z k := by unfold z; positivity
  have hs (k : ℕ) : (1 : ℝ) ∈ convexSubdiff (fun x : ℝ => ↑|x|) (z k) := by
    rw [mem_convexSubdiff_coe_iff]
    intro y
    simpa [abs_of_pos (hp k), Real.inner_apply] using le_abs_self y
  refine ⟨z, hz, hs, fun k => (hp k).ne', by rw [abs_subdiff]; norm_num, fun h => ?_⟩
  obtain ⟨k, hk⟩ := (zero_dimension.identifies hz tendsto_const_nhds (.of_forall hs) h).exists
  exact (hp k).ne' hk

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → Plane)

def parabola : Set Plane := {x | x.snd = x.fst ^ 2}

def epigraph : Set Plane := {x | x.fst ^ 2 ≤ x.snd}

def param (t : ℝ) : Plane := vec (t, t ^ 2)

private theorem param_deriv (t : ℝ) : fderiv ℝ param 0 t = vec (t, 0) := by
  have hs : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd : HasDerivAt param (vec (1, 0)) 0 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' _).prodMk hs)
  rw [hd.hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton, WithLp.ext_iff]

theorem parabola_chart : IsEmbeddedChartAt parabola 0 param WithLp.fst := by
  refine ⟨by simp [param, WithLp.ext_iff], ?_, ?_, .of_forall fun _ => rfl,
    (WithLp.continuous_fst 2 ℝ ℝ).continuousWithinAt, .of_forall fun _ => rfl, ?_⟩
  · have hs : ContDiffAt ℝ 2 (fun r : ℝ => (r, r ^ 2)) 0 := by fun_prop
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.contDiffAt.comp 0 hs
  · intro s t h
    rw [param_deriv, param_deriv] at h
    exact congrArg WithLp.fst h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change x.snd = x.fst ^ 2 at hx
    simp [param, WithLp.ext_iff, Prod.ext_iff, hx]

theorem parabola_normal (v : Plane) : v ∈ (fderiv ℝ param 0).rangeᗮ ↔ v.fst = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h
    have he := h (fderiv ℝ param 0 1) ⟨1, rfl⟩
    rw [param_deriv] at he
    simpa [WithLp.prod_inner_apply] using he
  · rintro hv _ ⟨a, rfl⟩
    change ⟪v, fderiv ℝ param 0 a⟫ = 0
    rw [param_deriv]
    simp [WithLp.prod_inner_apply, hv]

theorem parabola_projection : ∃ t : Plane → ℝ, Tendsto t (𝓝 0) (𝓝 0) ∧
    ∀ᶠ z in 𝓝 0, IsLocalMinOn (dist z) parabola (param (t z)) := by
  obtain ⟨t, ht, h⟩ := parabola_chart.exists_localProjection
  exact ⟨t, ht, h.mono fun _ hz => hz.2.1⟩

private theorem mem_epi {x : Plane} (hx : x ∈ parabola) : x ∈ epigraph :=
  (show x.snd = x.fst ^ 2 from hx).ge

theorem epigraph_indicator : IsProperFunction (convexIndicator epigraph) ∧
    LowerSemicontinuous (convexIndicator epigraph) ∧
    Convex ℝ (realEpigraph (convexIndicator epigraph)) := by
  refine ⟨isProperFunction_convexIndicator_iff.mpr ⟨0, mem_epi parabola_chart.mem⟩, ?_,
    convex_realEpigraph_convexIndicator ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact (isClosed_le ((WithLp.continuous_fst 2 ℝ ℝ).pow 2)
      (WithLp.continuous_snd 2 ℝ ℝ)).prod isClosed_Ici
  · intro x hx y hy a b ha hb hab
    change x.fst ^ 2 ≤ x.snd at hx
    change y.fst ^ 2 ≤ y.snd at hy
    change (a • x + b • y).fst ^ 2 ≤ (a • x + b • y).snd
    rw [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_fst,
      WithLp.smul_snd, WithLp.smul_snd]
    exact (even_two.convexOn_pow.2 (Set.mem_univ x.fst) (Set.mem_univ y.fst) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

private theorem support {x : Plane} (hx : x ∈ parabola) {b : ℝ} (hb : b ≤ 0) :
    vec (-2 * x.fst * b, b) ∈ convexSubdiff (convexIndicator epigraph) x := by
  refine mem_convexSubdiff_convexIndicator_iff.mpr ⟨mem_epi hx, fun y hy => ?_⟩
  change x.snd = x.fst ^ 2 at hx
  change y.fst ^ 2 ≤ y.snd at hy
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst,
    WithLp.sub_snd, Real.inner_apply, hx]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg (y.fst - x.fst)),
    mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hy)]

theorem parabola_subdiff (v : Plane) : v ∈ convexSubdiff (convexIndicator epigraph) 0 ↔
    v.fst = 0 ∧ v.snd ≤ 0 := by
  constructor
  · intro h
    have hs := (mem_convexSubdiff_convexIndicator_iff.mp h).2
    have hm := mem_regularNormalConeAt_of_inner_nonpos parabola_chart.mem
      (fun y hy => hs y (mem_epi hy))
    rw [parabola_chart.regularNormalConeAt_eq, SetLike.mem_coe, parabola_normal] at hm
    refine ⟨hm, ?_⟩
    simpa [WithLp.prod_inner_apply] using hs (vec (0, 1)) (by simp [epigraph])
  · rintro ⟨hv, hb⟩
    have he : vec (-2 * (0 : Plane).fst * v.snd, v.snd) = v := by
      simp [WithLp.ext_iff, Prod.ext_iff, hv]
    exact he ▸ support parabola_chart.mem hb

private theorem parabola_sharp :
    vectorSpan ℝ (convexSubdiff (convexIndicator epigraph) 0) = (fderiv ℝ param 0).rangeᗮ := by
  have h0 : (0 : Plane) ∈ convexSubdiff (convexIndicator epigraph) 0 :=
    (parabola_subdiff _).mpr (by simp)
  rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
  simp only [vsub_eq_sub, sub_zero, Set.image_id']
  apply le_antisymm
  · exact Submodule.span_le.mpr fun v hv => (parabola_normal v).mpr ((parabola_subdiff v).mp hv).1
  · intro v hv
    have he : (-v.snd) • vec (0, -1) = v := by
      simp [WithLp.ext_iff, Prod.ext_iff, (parabola_normal v).mp hv]
    rw [← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ((parabola_subdiff _).mpr (by norm_num)))

theorem parabola_smooth : IsPartlySmoothAt (convexIndicator epigraph) parabola 0 := by
  refine IsPartlySmoothAt.of_chart parabola_chart ?_ ?_ ?_ parabola_sharp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [convexIndicator_of_mem (mem_epi hx)]
    exact ⟨EReal.zero_ne_top, EReal.zero_ne_bot⟩
  · have he : ∀ t, convexIndicator epigraph (param t) = 0 := fun t =>
      convexIndicator_of_mem (mem_epi (show param t ∈ parabola from rfl))
    simp_rw [he]
    exact contDiffAt_const
  · intro v hv ε hε
    obtain ⟨hv₁, hv₂⟩ := (parabola_subdiff v).mp hv
    have hlim : Tendsto (fun x : Plane => vec (-2 * x.fst * v.snd, v.snd)) (𝓝[parabola] 0)
        (𝓝 v) := by
      have hfst := (parabola_chart.inverse.const_mul (-2)).mul_const v.snd
      have hl := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
        (hfst.prodMk_nhds (tendsto_const_nhds (x := v.snd)))
      have he : vec (-2 * 0 * v.snd, v.snd) = v := by
        simp [WithLp.ext_iff, Prod.ext_iff, hv₁]
      exact he ▸ hl
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hlim ε hε] with x hx hdist
    exact ⟨_, support hx hv₂, by rwa [← dist_eq_norm]⟩

theorem parabola_identified {z v : ℕ → Plane} (hz : Tendsto z atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 (vec (0, -1))))
    (h : ∀ᶠ k in atTop, v k ∈ convexSubdiff (convexIndicator epigraph) (z k)) :
    ∀ᶠ k in atTop, (z k).snd = (z k).fst ^ 2 := by
  refine parabola_smooth.identifies hz hv h ?_
  refine mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨(parabola_subdiff _).mpr (by norm_num), ?_⟩
  have hneg := ((WithLp.continuous_snd 2 ℝ ℝ).tendsto (vec (0, -1))).eventually_lt_const
    (show (vec (0, -1)).snd < 0 by norm_num)
  filter_upwards [self_mem_nhdsWithin, hneg.filter_mono nhdsWithin_le_nhds] with x hx hxneg
  have hdir := AffineSubspace.vsub_mem_direction hx
    (subset_affineSpan ℝ _ ((parabola_subdiff 0).mpr (by simp)))
  rw [direction_affineSpan, parabola_sharp, vsub_eq_sub, sub_zero, parabola_normal] at hdir
  exact (parabola_subdiff x).mpr ⟨hdir, hxneg.le⟩

end

end Optimlib.Examples.PartialSmoothness

#print axioms Optimlib.IsEmbeddedChartAt
#print axioms Optimlib.IsEmbeddedChartAt.mem
#print axioms Optimlib.IsEmbeddedChartAt.tendsto
#print axioms Optimlib.IsEmbeddedChartAt.map_nhds_eq
#print axioms Optimlib.IsEmbeddedChartAt.eventually_continuousWithinAt
#print axioms Optimlib.IsEmbeddedChartAt.posTangentConeAt_eq
#print axioms Optimlib.IsEmbeddedChartAt.regularNormalConeAt_eq
#print axioms Optimlib.IsEmbeddedChartAt.exists_localProjection
#print axioms Optimlib.IsEmbeddedChartAt.affine
#print axioms Optimlib.IsPartlySmoothAt
#print axioms Optimlib.IsPartlySmoothAt.of_chart
#print axioms Optimlib.IsPartlySmoothAt.of_affine
#print axioms Optimlib.IsPartlySmoothAt.identifies
#print axioms Optimlib.Examples.PartialSmoothness.affine
#print axioms Optimlib.Examples.PartialSmoothness.full_dimension
#print axioms Optimlib.Examples.PartialSmoothness.full_identified
#print axioms Optimlib.Examples.PartialSmoothness.zero_dimension
#print axioms Optimlib.Examples.PartialSmoothness.zero_identified
#print axioms Optimlib.Examples.PartialSmoothness.boundary_fails
#print axioms Optimlib.Examples.PartialSmoothness.parabola_chart
#print axioms Optimlib.Examples.PartialSmoothness.parabola_normal
#print axioms Optimlib.Examples.PartialSmoothness.parabola_projection
#print axioms Optimlib.Examples.PartialSmoothness.epigraph_indicator
#print axioms Optimlib.Examples.PartialSmoothness.parabola_subdiff
#print axioms Optimlib.Examples.PartialSmoothness.parabola_smooth
#print axioms Optimlib.Examples.PartialSmoothness.parabola_identified
