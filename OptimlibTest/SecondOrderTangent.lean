/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Optimlib.Examples

local notation "S₂" => secondOrderTangentSet
local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → Plane)
local notation "pt" => (WithLp.toLp 2 : ℝ × Plane → V)
local notation "K" => (secondOrderCone Plane : Set V)
local notation "Ω" => socComplementaritySet Plane
local notation "n" => vec (1, 0)
local notation "m" => vec (0, 1)
local notation "e" => socUnit Plane
local notation "x" => pt (1, n)
local notation "y" => pt (1, -n)
local notation "v" => pt (0, m)

theorem secondTangent_empty :
    (0 : ℝ) ∉ S₂ ∅ 0 0 ∧ (0 : ℝ) ∉ innerSecondOrderTangentSet ∅ 0 0 := by
  have h : (0 : ℝ) ∉ S₂ ∅ 0 0 := by
    rintro ⟨_, _, _, _, h⟩
    obtain ⟨_, hi⟩ := h.exists
    exact hi
  exact ⟨h, fun hi => h (innerSecondOrderTangentSet_subset_secondOrderTangentSet _ _ _ hi)⟩

private theorem x_boundary : (x).fst = ‖(x).snd‖ := by
  norm_num [WithLp.prod_norm_eq_of_L2]

private theorem x_positive : 0 < (x).fst := one_pos

private theorem v_tangent : ⟪socReflect x, v⟫ = 0 := by
  norm_num [socReflect, WithLp.prod_inner_apply]

private theorem unit_interior : ‖(e).snd‖ < (e).fst := by simp [socUnit]

private theorem xy_complementary : (x, y) ∈ Ω := by
  norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply,
    Real.inner_apply]

/-- A unit transverse speed requires unit normal acceleration, also after reflection. -/
theorem secondTangent_curvature :
    (0 : V) ∉ S₂ K x v ∧ e ∈ frontier (S₂ K x v) ∧
      -e ∈ frontier (S₂ (-K) (-x) (-v)) := by
  have hn : (-x).fst = -‖(-x).snd‖ := by rw [WithLp.neg_fst, WithLp.neg_snd, norm_neg, x_boundary]
  have hv : ⟪socReflect (-x), -v⟫ = 0 := by rw [socReflect_neg, inner_neg_neg, v_tangent]
  rw [mem_secondOrderTangentSet_soc_boundary x_boundary x_positive v_tangent,
    mem_frontier_secondOrderTangentSet_soc_boundary x_boundary x_positive v_tangent,
    mem_frontier_secondOrderTangentSet_neg_soc_boundary hn (neg_neg_of_pos x_positive) hv]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2]

theorem secondTangent_outer_distance :
    ∃ h : ℕ → ℝ, StrictAnti h ∧ (∀ i, 0 < h i) ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto (fun i => Metric.infDist (x + h i • v + (h i ^ 2 / 2) • e) K / h i ^ 2)
        atTop (𝓝 0) := by
  have hx : x ∈ K := xy_complementary.1
  rw [← mem_secondOrderTangentSet_iff_exists_strictAnti_tendsto_infDist hx,
    mem_secondOrderTangentSet_soc_boundary x_boundary x_positive v_tangent]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2]

/-- Theorem 4.5 (i) and (ii): the free acceleration can be outside the cone. -/
theorem secondTangent_interiors :
    (-e, 0) ∈ S₂ Ω (e, 0) (v, 0) ∧ (-e, e) ∉ S₂ Ω (e, 0) (v, 0) ∧
    (0, -e) ∈ S₂ Ω (0, e) (0, v) ∧ (e, -e) ∉ S₂ Ω (0, e) (0, v) := by
  simp only [mem_secondOrderTangentSet_socComplementaritySet_interior_left unit_interior,
    mem_secondOrderTangentSet_socComplementaritySet_interior_right unit_interior]
  simp [socUnit, WithLp.ext_iff]

local notation "d" => pt (1, n + m)
local notation "w" => pt (0, -m)
local notation "p" => pt (0, -n + (2 : ℝ) • m)
local notation "q" => pt (0, n)

private theorem xy_tangent : (d, w) ∈ posTangentConeAt Ω (x, y) := by
  rw [mem_posTangentConeAt_socComplementaritySet_both xy_complementary x_positive one_pos]
  refine ⟨?_, ?_, -1, ?_⟩
  · norm_num [WithLp.prod_inner_apply, Real.inner_apply]
  · norm_num [WithLp.prod_inner_apply, Real.inner_apply]
  · norm_num [socReflect, WithLp.ext_iff]

/-- Theorem 4.5 (iii): the scalar velocities differ, so the coupling
includes a transverse cross term. -/
theorem secondTangent_both :
    (p, q) ∈ S₂ Ω (x, y) (d, w) ∧
    p ∈ frontier (S₂ K x d) ∧ pt (0, n + m) ∈ frontier (S₂ K y w) ∧
    (p, pt (0, n + m)) ∉ S₂ Ω (x, y) (d, w) := by
  have h := mem_secondOrderTangentSet_socComplementaritySet_both xy_complementary x_positive
    one_pos xy_tangent
  have hd : ⟪socReflect x, d⟫ = 0 := by
    norm_num [socReflect, WithLp.prod_inner_apply, Real.inner_apply]
  have hw : ⟪socReflect y, w⟫ = 0 := by norm_num [socReflect, WithLp.prod_inner_apply]
  simp only [h, mem_frontier_secondOrderTangentSet_soc_boundary x_boundary x_positive hd,
    mem_frontier_secondOrderTangentSet_soc_boundary (by simp) one_pos hw]
  norm_num [socReflect, unitFirst, radialFirst, NormedSpace.normalize, WithLp.prod_inner_apply,
    WithLp.prod_norm_eq_of_L2, WithLp.ext_iff, Real.inner_apply]

theorem secondTangent_inner_distance :
    Tendsto (fun h : ℝ =>
      Metric.infDist ((x, y) + h • (d, w) + (h ^ 2 / 2) • (p, q)) Ω / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  rw [← mem_innerSecondOrderTangentSet_iff_tendsto_infDist xy_complementary,
    innerSecondOrderTangentSet_socComplementaritySet_eq xy_complementary xy_tangent]
  exact secondTangent_both.1

theorem secondTangent_projection :
    socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q) = p :=
  (mem_secondOrderTangentSet_socComplementaritySet_iff xy_complementary xy_tangent p q).mp
    secondTangent_both.1

/-- Theorem 4.5 (iv), strictly inward direction. -/
theorem secondTangent_inward :
    (-e, 0) ∈ S₂ Ω (x, 0) (e, 0) ∧ (-e, y) ∉ S₂ Ω (x, 0) (e, 0) := by
  have he : 0 < ⟪socReflect x, e⟫ := by simp [socReflect, socUnit, WithLp.prod_inner_apply]
  simp [mem_secondOrderTangentSet_socComplementaritySet_left_interior x_boundary x_positive he,
    WithLp.ext_iff]

/-- When the second velocity is zero, a nonzero normal acceleration requires equality
in the curvature condition, and the normal multiplier cannot be negative. -/
theorem secondTangent_zero_normal :
    ((2 : ℝ) • e, 0) ∈ S₂ Ω (x, 0) (v, 0) ∧
    (e, y) ∈ S₂ Ω (x, 0) (v, 0) ∧
    (0, 0) ∉ S₂ Ω (x, 0) (v, 0) ∧
    ((2 : ℝ) • e, y) ∉ S₂ Ω (x, 0) (v, 0) ∧
    (e, -y) ∉ S₂ Ω (x, 0) (v, 0) := by
  simp only [mem_secondOrderTangentSet_socComplementaritySet_left_zero x_boundary x_positive
    v_tangent, mem_secondOrderTangentSet_soc_boundary x_boundary x_positive v_tangent,
    mem_frontier_secondOrderTangentSet_soc_boundary x_boundary x_positive v_tangent]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.prod_norm_eq_of_L2, WithLp.ext_iff]

local notation "a" => pt (0, -n)
local notation "b" => pt (0, (-2 : ℝ) • m)

/-- With unit normal velocity and zero scalar acceleration, the cross term is `-2m`. -/
theorem secondTangent_positive_normal :
    (a, b) ∈ S₂ Ω (x, 0) (v, y) ∧ (a, 0) ∉ S₂ Ω (x, 0) (v, y) := by
  have hy : ∃ c : ℝ, 0 < c ∧ y = c • socReflect x := ⟨1, one_pos, (one_smul ℝ _).symm⟩
  simp only [mem_secondOrderTangentSet_socComplementaritySet_left_pos x_boundary x_positive
    v_tangent hy, mem_frontier_secondOrderTangentSet_soc_boundary x_boundary x_positive v_tangent]
  norm_num [socReflect, unitFirst, radialFirst, NormedSpace.normalize, WithLp.prod_inner_apply,
    WithLp.prod_norm_eq_of_L2, WithLp.ext_iff]

/-- Theorem 4.5 (v): all three pairs must be swapped. -/
theorem secondTangent_swap :
    (b, a) ∈ S₂ Ω (0, x) (y, v) ∧ (0, a) ∉ S₂ Ω (0, x) (y, v) := by
  simpa only [mem_secondOrderTangentSet_socComplementaritySet_swap x 0 v y] using
    secondTangent_positive_normal

/-- Apply the six-case criterion to a zero first velocity and a nonzero first
acceleration on the reflected ray. -/
theorem secondTangent_cases :
    ((2 : ℝ) • y, e) ∈ S₂ Ω (0, x) (0, v) := by
  have hx : (0, x) ∈ Ω := ⟨(secondOrderCone Plane).zero_mem, xy_complementary.1,
    inner_zero_left _⟩
  have hv : (0, v) ∈ posTangentConeAt Ω (0, x) := by
    rw [mem_posTangentConeAt_socComplementaritySet_right x_boundary x_positive]
    exact .inl ⟨(mem_posTangentConeAt_soc_boundary x_boundary x_positive v).mpr v_tangent.ge, rfl⟩
  rw [mem_secondOrderTangentSet_socComplementaritySet_cases hx hv]
  right; right; right; right; left
  refine ⟨rfl, x_boundary, x_positive, .inr (.inl ⟨v_tangent, rfl, .inr ?_⟩)⟩
  exact ⟨secondTangent_curvature.2.1, 2, by norm_num, rfl⟩

/-- Theorem 4.5 (vi): the set at the origin depends on the velocity. -/
theorem secondTangent_origin :
    S₂ Ω (0, 0) (0, 0) = Ω ∧ S₂ Ω (0, 0) (e, 0) = Set.univ ×ˢ {0} := by
  have h₀ : ((0 : V), 0) ∈ Ω := by simp [socComplementaritySet]
  have he : (e, 0) ∈ Ω := by simp [socComplementaritySet, socUnit]
  constructor <;> ext ⟨u, z⟩
  · rw [mem_secondOrderTangentSet_socComplementaritySet_zero h₀,
      mem_posTangentConeAt_socComplementaritySet_zero]
  · rw [mem_secondOrderTangentSet_socComplementaritySet_zero he,
      mem_posTangentConeAt_socComplementaritySet_interior_left unit_interior]
    simp

end Optimlib.Examples
