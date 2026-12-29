import Optimlib

set_option autoImplicit false

open Metric Set

namespace Optimlib.Examples.SubdiffErrorBound

local notation "F" => (fun x : ℝ => ((|x| : ℝ) : EReal))

theorem abs_solutions : {y | IsMinOn F univ y} = {0} := by
  ext y
  simp only [mem_ofPred_eq, mem_singleton_iff, isMinOn_univ_iff, EReal.coe_le_coe_iff]
  refine ⟨fun hy => ?_, fun h x => by rw [h, abs_zero]; exact abs_nonneg _⟩
  simpa using hy 0

theorem abs_local_growth : HasLocalQuadraticGrowth F 0 2 := by
  refine ⟨show 0 ∈ {y | IsMinOn F univ y} by rw [abs_solutions]; exact rfl,
    two_pos, 1, one_pos, fun x hx => ?_⟩
  simp only [abs_solutions, infDist_singleton, abs_zero, EReal.coe_zero, zero_add,
    EReal.coe_le_coe_iff]
  rw [dist_zero_right, Real.norm_eq_abs] at hx ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)]

theorem abs_subregular : MetricSubregularAt (convexSubdiff F) 0 0 1 := by
  simpa using abs_local_growth.metricSubregularAt (isProperFunction_coe _)

theorem abs_pointwise_growth : HasQuadraticGrowthOn abs univ (0 : ℝ) := by
  simpa using abs_local_growth.hasQuadraticGrowthOn (isProperFunction_coe _) abs_solutions

theorem abs_no_global_growth :
    ¬ ∃ α : ℝ, 0 < α ∧ ∀ x, F 0 + ↑(α * infDist x {y | IsMinOn F univ y} ^ 2 / 2 : ℝ) ≤ F x := by
  rintro ⟨α, hα, h⟩
  specialize h (4 / α)
  simp only [abs_solutions, infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_zero,
    EReal.coe_zero, zero_add, EReal.coe_le_coe_iff, abs_of_pos (show 0 < 4 / α by positivity)] at h
  field_simp at h
  norm_num at h

theorem abs_approx_bounds :
    ∃ r > 0, ∀ x ε δ : ℝ, 0 < δ → |x| + δ < r → |x| ≤ ε →
      |x| ≤ Real.sqrt ε ∧ |x| ≤ δ + ε / δ := by
  have hf := isProperFunction_coe (abs : ℝ → ℝ)
  have hc : Convex ℝ (realEpigraph F) := by
    rw [convex_realEpigraph_coe_iff]
    exact convexOn_norm convex_univ
  have hl : LowerSemicontinuous F :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  obtain ⟨r, hr, hd⟩ := abs_local_growth.infDist_le_of_approxMin hf
  obtain ⟨s, hs, hb⟩ := abs_subregular.infDist_le_of_approxMin hf hc hl
  refine ⟨min r s, lt_min hr hs, fun x ε δ hδ hx hε => ?_⟩
  obtain ⟨hxr, hxs⟩ := lt_min_iff.mp hx
  have hgap : F x ≤ F 0 + ε := by simpa using hε
  have hdist : dist x 0 = |x| := by rw [dist_zero_right, Real.norm_eq_abs]
  have h₁ := hd (by rw [hdist]; linarith only [hxr, hδ]) hgap
  have h₂ := hb ((abs_nonneg x).trans hε) hδ (by rwa [hdist]) hgap
  simpa [abs_solutions, Real.norm_eq_abs] using And.intro h₁ h₂

theorem abs_far_approx_failure :
    F 9 ≤ F 0 + ↑(9 : ℝ) ∧
      ¬ infDist 9 {y | IsMinOn F univ y} ≤ 3 + (1 : ℝ) * 9 / 3 := by
  norm_num [abs_solutions, Real.norm_eq_abs]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

noncomputable def axis : Submodule ℝ Plane := (EuclideanSpace.proj 1).ker

local notation "I" => convexIndicator (axis : Set Plane)

theorem axis_solutions : {y | IsMinOn I univ y} = axis := by
  ext y
  simp only [mem_ofPred_eq, isMinOn_univ_iff]
  constructor
  · intro hy
    by_contra hn
    simpa [hn, axis.zero_mem] using hy 0
  · intro hy x
    by_cases hx : x ∈ axis <;> simp [hy, hx]

theorem axis_empty_subdiff {x : Plane} (hx : x ∉ axis) :
    I x = ⊤ ∧ convexSubdiff I x = ∅ ∧ infEDist 0 (convexSubdiff I x) = ⊤ := by
  have ht := convexIndicator_of_notMem hx
  have he : convexSubdiff I x = ∅ := eq_empty_of_forall_notMem fun _ hv => hv.1 ht
  exact ⟨ht, he, by rw [he, infEDist_empty]⟩

theorem axis_growth : HasLocalQuadraticGrowth I 0 2 := by
  refine ⟨show 0 ∈ {y | IsMinOn I univ y} by rw [axis_solutions]; exact axis.zero_mem,
    two_pos, 1, one_pos, fun x _ => ?_⟩
  rw [axis_solutions, convexIndicator_of_mem axis.zero_mem]
  by_cases hx : x ∈ axis
  · rw [infDist_zero_of_mem hx, convexIndicator_of_mem hx]
    simp
  · rw [(axis_empty_subdiff hx).1]
    exact le_top

theorem axis_subregular_and_growth :
    MetricSubregularAt (convexSubdiff I) 0 0 1 ∧ HasLocalQuadraticGrowth I 0 (1 / 2) ∧
      ¬ ∃ α, HasLocalQuadraticGrowth I !₂[0, 1] α := by
  have hf : IsProperFunction I := isProperFunction_convexIndicator_iff.mpr ⟨0, axis.zero_mem⟩
  have hc := convex_realEpigraph_convexIndicator axis.convex
  have hl : LowerSemicontinuous I := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact axis.isClosed_of_finiteDimensional.prod isClosed_Ici
  have h : MetricSubregularAt (convexSubdiff I) 0 0 1 := by
    simpa using axis_growth.metricSubregularAt hf
  refine ⟨h, by simpa using h.hasLocalQuadraticGrowth hf hc hl, ?_⟩
  rw [exists_hasLocalQuadraticGrowth_iff_metricSubregularAt hf hc hl]
  rintro ⟨κ, hv, _⟩
  have hx : (!₂[0, 1] : Plane) ∉ axis := one_ne_zero
  rw [(axis_empty_subdiff hx).2.1] at hv
  exact hv

theorem axis_no_pointwise_growth :
    ¬ HasQuadraticGrowthOn (fun x => (I x).toReal) (effectiveDomain I) 0 := by
  intro h
  obtain ⟨r, hr, hstrict⟩ := mem_nhdsWithin_iff.mp h.isStrictLocalMinOn.2
  let y : Plane := !₂[r / 2, 0]
  have hy : y ∈ axis := rfl
  have hne : y ≠ 0 := fun he => (half_pos hr).ne' (congrArg (fun z : Plane => z 0) he)
  have hb : y ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simpa [y, Fin.sum_univ_two, Real.sqrt_sq (half_pos hr).le] using half_lt_self hr
  have hd : y ∈ effectiveDomain I := by rw [effectiveDomain_convexIndicator]; exact hy
  have hlt := hstrict ⟨hb, hd⟩ hne
  simp [convexIndicator_of_mem hy] at hlt

end Optimlib.Examples.SubdiffErrorBound

#print axioms Optimlib.HasLocalQuadraticGrowth
#print axioms Optimlib.HasLocalQuadraticGrowth.hasQuadraticGrowthOn
#print axioms Optimlib.HasLocalQuadraticGrowth.infDist_le_of_approxMin
#print axioms Optimlib.HasLocalQuadraticGrowth.metricSubregularAt
#print axioms Optimlib.MetricSubregularAt.hasLocalQuadraticGrowth
#print axioms Optimlib.exists_hasLocalQuadraticGrowth_iff_metricSubregularAt
#print axioms Optimlib.MetricSubregularAt.infDist_le_of_approxMin
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_solutions
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_local_growth
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_subregular
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_pointwise_growth
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_no_global_growth
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_approx_bounds
#print axioms Optimlib.Examples.SubdiffErrorBound.abs_far_approx_failure
#print axioms Optimlib.Examples.SubdiffErrorBound.axis
#print axioms Optimlib.Examples.SubdiffErrorBound.axis_solutions
#print axioms Optimlib.Examples.SubdiffErrorBound.axis_empty_subdiff
#print axioms Optimlib.Examples.SubdiffErrorBound.axis_growth
#print axioms Optimlib.Examples.SubdiffErrorBound.axis_subregular_and_growth
#print axioms Optimlib.Examples.SubdiffErrorBound.axis_no_pointwise_growth
