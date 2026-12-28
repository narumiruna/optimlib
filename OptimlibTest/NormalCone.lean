/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace Pointwise

namespace Optimlib.Examples

/-! ## The two coordinate axes -/

private abbrev NormalPlane := EuclideanSpace ℝ (Fin 2)

def normalAxes : Set NormalPlane := {x | x 0 = 0 ∨ x 1 = 0}

theorem normalAxes_regular_origin : regularNormalConeAt normalAxes 0 = {0} := by
  have hx : (0 : NormalPlane) ∈ normalAxes := Or.inl rfl
  ext v
  rw [Set.mem_singleton_iff]
  refine ⟨fun hv => ?_, by rintro rfl; exact zero_mem_regularNormalConeAt_iff.mpr hx⟩
  rw [regularNormalConeAt_eq_conePolar hx, SetLike.mem_coe, mem_conePolar] at hv
  apply PiLp.ext
  intro i
  have hd : EuclideanSpace.single i (v i) ∈ posTangentConeAt normalAxes 0 := by
    obtain ⟨h, hh⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    refine mem_posTangentConeAt_of_tendsto hh tendsto_const_nhds (.of_forall fun n => ?_)
    by_cases hi : 0 = i
    · subst i
      exact Or.inr (by simp [EuclideanSpace.single])
    · exact Or.inl (by simp [EuclideanSpace.single, hi])
  simpa [EuclideanSpace.inner_single_right, ← sq, sq_nonpos_iff] using hv _ hd

/-- On the punctured horizontal axis the vertical unit vector is a regular normal. -/
private theorem normalAxes_regular_horizontal {t : ℝ} (ht : 0 < t) :
    EuclideanSpace.single 1 1 ∈ regularNormalConeAt normalAxes
      (t • EuclideanSpace.single 0 1) := by
  let p : NormalPlane := t • EuclideanSpace.single 0 1
  have hp : p 0 ≠ 0 := by simpa [p, EuclideanSpace.single] using ht.ne'
  have hp' : p 1 = 0 := by simp [p, EuclideanSpace.single]
  refine ⟨Or.inr hp', fun ε hε => eventually_nhdsWithin_iff.mpr ?_⟩
  have hlim : Tendsto (fun y : NormalPlane => y 0) (𝓝 p) (𝓝 (p 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).tendsto p
  filter_upwards [hlim.eventually_ne hp] with y hy hyS
  have hy' : y 1 = 0 := Or.resolve_left hyS hy
  change ⟪EuclideanSpace.single 1 1, y - p⟫ ≤ ε * ‖y - p‖
  rw [EuclideanSpace.inner_single_left, PiLp.sub_apply, hp', hy', sub_zero, mul_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

theorem normalAxes_vertical_limiting :
    EuclideanSpace.single 1 1 ∈ limitingNormalConeAt normalAxes 0 := by
  obtain ⟨t, _, ht, ht₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨Or.inl rfl, fun n => t n • EuclideanSpace.single 0 1,
    fun _ => EuclideanSpace.single 1 1, ?_, tendsto_const_nhds,
    fun n => normalAxes_regular_horizontal (ht n)⟩
  simpa using ht₀.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

theorem normalAxes_vertical_not_regular :
    EuclideanSpace.single 1 1 ∉ regularNormalConeAt normalAxes 0 := by
  rw [normalAxes_regular_origin, Set.mem_singleton_iff]
  intro h
  have h₁ := congrArg (fun x : NormalPlane => x 1) h
  simp [EuclideanSpace.single] at h₁

theorem normalAxes_vertical_inner :
    EuclideanSpace.single 1 1 ∈ innerTangentConeAt normalAxes 0 := by
  intro h _
  refine ⟨_, tendsto_const_nhds, .of_forall fun n => Or.inl ?_⟩
  simp [EuclideanSpace.single]

theorem normalAxes_vertical_not_clarke :
    EuclideanSpace.single 1 1 ∉ clarkeTangentConeAt normalAxes 0 := by
  intro hd
  have hv := limitingNormalConeAt_subset_clarkeNormalConeAt normalAxes 0
    normalAxes_vertical_limiting
  exact normalAxes_vertical_not_regular (by
    rw [real_inner_self_nonpos.mp (hv.2 _ hd), normalAxes_regular_origin]
    exact rfl)

/-! ## Outward signs for convex sets -/

section HalfSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a x : H}

theorem normalHalfSpace_outward (a x : H) :
    a ∈ regularNormalConeAt {y | ⟪a, y⟫ ≤ ⟪a, x⟫} x := by
  refine mem_regularNormalConeAt_of_inner_nonpos (by simp) fun y hy => ?_
  rw [inner_sub_right, sub_nonpos]
  exact hy

theorem normalHalfSpace_not_inward (ha : a ≠ 0) (x : H) :
    -a ∉ clarkeNormalConeAt {y | ⟪a, y⟫ ≤ ⟪a, x⟫} x := by
  have hc : Convex ℝ {y | ⟪a, y⟫ ≤ ⟪a, x⟫} :=
    convex_halfSpace_le (innerₗ H a).isLinear _
  have h : x + -a ∈ {y | ⟪a, y⟫ ≤ ⟪a, x⟫} := by
    simp [inner_add_right, inner_neg_right]
  rw [mem_clarkeNormalConeAt_iff_of_convex hc]
  intro hv
  have hbad := hv.2 _ h
  rw [add_sub_cancel_left, real_inner_self_nonpos] at hbad
  exact ha (neg_eq_zero.mp hbad)

end HalfSpace

theorem normalOrthant_vertex :
    limitingNormalConeAt (nonnegOrthant (Fin 2) : Set NormalPlane) 0 =
      -(nonnegOrthant (Fin 2) : Set NormalPlane) := by
  rw [limitingNormalConeAt_eq_regularNormalConeAt (nonnegOrthant (Fin 2)).convex,
    regularNormalConeAt_zero_eq_conePolar, conePolar_eq_neg_innerDual, innerDual_nonnegOrthant]

theorem normalOrthant_vertex_negative :
    -EuclideanSpace.single 0 1 ∈
      limitingNormalConeAt (nonnegOrthant (Fin 2) : Set NormalPlane) 0 := by
  rw [normalOrthant_vertex, Set.neg_mem_neg, SetLike.mem_coe, mem_nonnegOrthant]
  intro i
  rw [EuclideanSpace.single, PiLp.single_apply]
  split <;> simp

theorem normalOrthant_vertex_not_positive :
    EuclideanSpace.single 0 1 ∉
      limitingNormalConeAt (nonnegOrthant (Fin 2) : Set NormalPlane) 0 := by
  rw [normalOrthant_vertex, Set.mem_neg, SetLike.mem_coe, mem_nonnegOrthant]
  intro h
  apply not_le.mpr (one_pos : (0 : ℝ) < 1)
  simpa [EuclideanSpace.single] using h 0

theorem normalInterior_zero :
    clarkeNormalConeAt (Set.Ici (0 : ℝ)) 1 = {0} := by
  apply clarkeNormalConeAt_of_mem_interior
  rw [interior_Ici]
  exact (one_pos : (0 : ℝ) < 1)

theorem normalInterior_not_outward : (-1 : ℝ) ∉ regularNormalConeAt (Set.Ici 0) 1 := by
  rw [← clarkeNormalConeAt_eq_regularNormalConeAt (convex_Ici _), normalInterior_zero]
  simp

theorem normalIndicator_vertex :
    (-1 : ℝ) ∈ convexSubdiff (convexIndicator (Set.Ici 0)) 0 := by
  rw [convexSubdiff_convexIndicator (convex_Ici _), mem_regularNormalConeAt_iff_of_convex
    (convex_Ici _)]
  exact ⟨by simp, fun y hy => by simpa [Real.inner_apply] using hy⟩

theorem normalProjection_vertex :
    (0 : ℝ) ∈ minimizers (halfSquaredDist (-1)) (Set.Ici 0) := by
  rw [mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt (convex_Ici _), sub_zero,
    ← convexSubdiff_convexIndicator (convex_Ici _)]
  exact normalIndicator_vertex

theorem normalProjection_reversed :
    (0 : ℝ) ∉ minimizers (halfSquaredDist 1) (Set.Ici 0) := by
  rw [mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt (convex_Ici _),
    mem_regularNormalConeAt_iff_of_convex (convex_Ici _)]
  intro h
  apply not_le.mpr (one_pos : (0 : ℝ) < 1)
  simpa [Real.inner_apply] using h.2 1 (show (0 : ℝ) ≤ 1 from zero_le_one)

theorem normalConeProjection_vertex :
    coneProjection (ProperCone.nonneg ℝ ℝ) (-1) = 0 := by
  rw [coneProjection_eq_iff_mem_regularNormalConeAt, sub_zero]
  have h := normalIndicator_vertex
  rw [convexSubdiff_convexIndicator (convex_Ici _)] at h
  exact h

theorem normalIndicator_infeasible :
    (0 : ℝ) ∉ convexSubdiff (convexIndicator (Set.Ioi 0)) 0 := by
  rw [mem_convexSubdiff_convexIndicator_iff]
  simp

end Optimlib.Examples

#print axioms Optimlib.clarkeTangentConeAt
#print axioms Optimlib.clarkeTangentConeAt_subset_innerTangentConeAt
#print axioms Optimlib.clarkeTangentConeAt_subset_posTangentConeAt
#print axioms Optimlib.clarkeTangentConeAt_of_mem_interior
#print axioms Optimlib.regularNormalConeAt
#print axioms Optimlib.mem_regularNormalConeAt_iff
#print axioms Optimlib.limitingNormalConeAt
#print axioms Optimlib.mem_limitingNormalConeAt_iff
#print axioms Optimlib.clarkeNormalConeAt
#print axioms Optimlib.mem_clarkeNormalConeAt_iff
#print axioms Optimlib.clarkeNormalConeAt_eq_conePolar
#print axioms Optimlib.regularNormalConeAt_subset_limitingNormalConeAt
#print axioms Optimlib.inner_nonpos_of_mem_regularNormalConeAt
#print axioms Optimlib.regularNormalConeAt_eq_conePolar
#print axioms Optimlib.limitingNormalConeAt_subset_clarkeNormalConeAt
#print axioms Optimlib.zero_mem_regularNormalConeAt_iff
#print axioms Optimlib.clarkeNormalConeAt_of_mem_interior
#print axioms Optimlib.limitingNormalConeAt_of_mem_interior
#print axioms Optimlib.regularNormalConeAt_of_mem_interior
#print axioms Optimlib.sub_mem_clarkeTangentConeAt_of_convex
#print axioms Optimlib.mem_regularNormalConeAt_of_inner_nonpos
#print axioms Optimlib.clarkeNormalConeAt_eq_regularNormalConeAt
#print axioms Optimlib.limitingNormalConeAt_eq_regularNormalConeAt
#print axioms Optimlib.mem_regularNormalConeAt_iff_of_convex
#print axioms Optimlib.mem_limitingNormalConeAt_iff_of_convex
#print axioms Optimlib.mem_clarkeNormalConeAt_iff_of_convex
#print axioms Optimlib.mem_convexSubdiff_convexIndicator_iff
#print axioms Optimlib.convexSubdiff_convexIndicator
#print axioms Optimlib.mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt
#print axioms Optimlib.regularNormalConeAt_zero_eq_conePolar
#print axioms Optimlib.existsUnique_sub_mem_regularNormalConeAt
#print axioms Optimlib.coneProjection_eq_iff_mem_regularNormalConeAt
#print axioms Optimlib.Examples.normalAxes
#print axioms Optimlib.Examples.normalAxes_regular_origin
#print axioms Optimlib.Examples.normalAxes_vertical_limiting
#print axioms Optimlib.Examples.normalAxes_vertical_not_regular
#print axioms Optimlib.Examples.normalAxes_vertical_inner
#print axioms Optimlib.Examples.normalAxes_vertical_not_clarke
#print axioms Optimlib.Examples.normalHalfSpace_outward
#print axioms Optimlib.Examples.normalHalfSpace_not_inward
#print axioms Optimlib.Examples.normalOrthant_vertex
#print axioms Optimlib.Examples.normalOrthant_vertex_negative
#print axioms Optimlib.Examples.normalOrthant_vertex_not_positive
#print axioms Optimlib.Examples.normalInterior_zero
#print axioms Optimlib.Examples.normalInterior_not_outward
#print axioms Optimlib.Examples.normalIndicator_vertex
#print axioms Optimlib.Examples.normalProjection_vertex
#print axioms Optimlib.Examples.normalProjection_reversed
#print axioms Optimlib.Examples.normalConeProjection_vertex
#print axioms Optimlib.Examples.normalIndicator_infeasible
