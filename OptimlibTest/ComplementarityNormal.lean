/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section ComplementarityNormal

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "R" => WithLp 2 (ℝ × Ray)
local notation "rayPair" => (WithLp.toLp 2 : R × R → WithLp 2 (R × R))
local notation "e₀" => socUnit Ray

/-- On the two open axes the regular and Clarke tests select the opposite axis. -/
theorem soc_normal_ray_interiors (a b : R) :
    let S := socComplementarityPairs Ray
    (rayPair (a, b) ∈ regularNormalConeAt S (rayPair (e₀, 0)) ↔ a = 0) ∧
    (rayPair (a, b) ∈ clarkeNormalConeAt S (rayPair (e₀, 0)) ↔ a = 0) ∧
    (rayPair (a, b) ∈ regularNormalConeAt S (rayPair (0, e₀)) ↔ b = 0) ∧
    (rayPair (a, b) ∈ clarkeNormalConeAt S (rayPair (0, e₀)) ↔ b = 0) := by
  have hx : ‖(e₀).snd‖ < (e₀).fst := by simp [socUnit]
  exact ⟨mem_regularNormalConeAt_socComplementarityPairs_interior_left hx a b,
    mem_clarkeNormalConeAt_socComplementarityPairs_interior_left hx a b,
    mem_regularNormalConeAt_socComplementarityPairs_interior_right hx a b,
    mem_clarkeNormalConeAt_socComplementarityPairs_interior_right hx a b⟩

/-- The two interior polar tests reproduce the identity and zero coderivatives. -/
theorem soc_normal_ray_graph_axes (u v : R) :
    (u ∈ socProjectionRegularCoderivative e₀ v ↔ u = v) ∧
    (u ∈ socProjectionRegularCoderivative (-e₀) v ↔ u = 0) := by
  have hx : ‖(e₀).snd‖ < (e₀).fst := by simp [socUnit]
  have h : (e₀, 0) ∈ socComplementaritySet Ray := by simp [socComplementaritySet, socUnit]
  have hl := mem_socProjectionRegularCoderivative_iff_normal h u v
  have hr := mem_socProjectionRegularCoderivative_iff_normal
    ((mem_socComplementaritySet_swap _ _).mpr h) u v
  rw [sub_zero, mem_regularNormalConeAt_socComplementarityPairs_interior_left hx,
    sub_eq_zero] at hl
  rw [zero_sub, mem_regularNormalConeAt_socComplementarityPairs_interior_right hx,
    neg_eq_zero] at hr
  exact ⟨hl, hr⟩

/-- At the ray vertex the regular polar is the negative quadrant, not its two axes. -/
theorem soc_normal_ray_vertex (a b : R) :
    rayPair (a, b) ∈ regularNormalConeAt (socComplementarityPairs Ray) (rayPair (0, 0)) ↔
      a.fst ≤ 0 ∧ b.fst ≤ 0 := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_zero]
  simp [Subsingleton.elim a.snd 0, Subsingleton.elim b.snd 0]

theorem soc_normal_ray_vertex_signs :
    let S := socComplementarityPairs Ray
    rayPair (-e₀, -e₀) ∈ regularNormalConeAt S (rayPair (0, 0)) ∧
    rayPair (e₀, -e₀) ∉ regularNormalConeAt S (rayPair (0, 0)) ∧
    rayPair (e₀, -e₀) ∈ clarkeNormalConeAt S (rayPair (0, 0)) := by
  refine ⟨?_, ?_, mem_clarkeNormalConeAt_socComplementarityPairs_zero _ _⟩ <;>
    simp [soc_normal_ray_vertex, socUnit]

theorem soc_normal_ray_graph_vertex (u v : R) :
    u ∈ socProjectionRegularCoderivative 0 v ↔ 0 ≤ u.fst ∧ u.fst ≤ v.fst := by
  have h : ((0 : R), 0) ∈ socComplementaritySet Ray := by simp [socComplementaritySet]
  have hr := mem_socProjectionRegularCoderivative_iff_normal h u v
  rw [sub_zero, soc_normal_ray_vertex, WithLp.sub_fst, WithLp.neg_fst,
    neg_nonpos, sub_nonpos, and_comm] at hr
  exact hr

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "pair" => (WithLp.toLp 2 : V × V → WithLp 2 (V × V))
local notation "S" => socComplementarityPairs Plane
local notation "X" => (WithLp.toLp 2 (1, WithLp.toLp 2 (1, 0)) : V)
local notation "Y" => (WithLp.toLp 2 (1, WithLp.toLp 2 (-1, 0)) : V)
local notation "D" => (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1)) : V)
local notation "U" => socUnit Plane

private theorem soc_normal_boundary : (X).fst = ‖(X).snd‖ := by
  norm_num [WithLp.prod_norm_eq_of_L2]

private theorem soc_normal_reflection : socReflect X = Y := by
  simp [WithLp.ext_iff, socReflect]

/-- Each side admits a strictly negative reflected multiplier. -/
theorem soc_normal_single_boundaries :
    pair (-Y, -U) ∈ regularNormalConeAt S (pair (X, 0)) ∧
    pair (-U, -Y) ∈ regularNormalConeAt S (pair (0, X)) := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_left soc_normal_boundary (by simp),
    mem_regularNormalConeAt_socComplementarityPairs_right soc_normal_boundary (by simp),
    soc_normal_reflection, and_self]
  refine ⟨⟨1, zero_le_one, by simp⟩, ?_⟩
  norm_num [socUnit, WithLp.prod_inner_apply]

/-- The sign of the reflected multiplier is essential for regular normals only. -/
theorem soc_normal_single_wrong_multiplier :
    pair (Y, 0) ∉ regularNormalConeAt S (pair (X, 0)) ∧
    pair (Y, 0) ∈ clarkeNormalConeAt S (pair (X, 0)) := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_left soc_normal_boundary (by simp),
    mem_clarkeNormalConeAt_socComplementarityPairs_left soc_normal_boundary (by simp),
    soc_normal_reflection]
  refine ⟨?_, 1, by simp⟩
  rintro ⟨⟨τ, hτ, he⟩, _⟩
  have h := congrArg WithLp.fst he
  simp only [WithLp.toLp_fst, WithLp.smul_fst, smul_eq_mul, mul_one] at h
  exact one_pos.not_ge (h.trans_le (neg_nonpos.mpr hτ))

/-- Dropping the reflected-ray branch would wrongly admit this regular normal. -/
theorem soc_normal_single_missing_ray :
    pair (U, -Y) ∉ regularNormalConeAt S (pair (0, X)) ∧
    pair (U, -Y) ∈ clarkeNormalConeAt S (pair (0, X)) := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_right soc_normal_boundary (by simp),
    mem_clarkeNormalConeAt_socComplementarityPairs_right soc_normal_boundary (by simp),
    soc_normal_reflection]
  refine ⟨fun h => ?_, -1, by simp⟩
  norm_num [socUnit, WithLp.prod_inner_apply] at h

theorem soc_normal_single_transverse :
    pair (D, 0) ∉ clarkeNormalConeAt S (pair (X, 0)) := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_left soc_normal_boundary (by simp),
    soc_normal_reflection]
  rintro ⟨τ, he⟩
  have h := congrArg (fun v : V => v.snd.snd) he
  simp at h

/-- The graph transform uses different dual variables on opposite boundaries. -/
theorem soc_normal_graph_boundaries (u v : V) :
    (u ∈ socProjectionRegularCoderivative X v ↔
      (∃ τ : ℝ, 0 ≤ τ ∧ u - v = -τ • Y) ∧ 0 ≤ ⟪u, Y⟫) ∧
    (u ∈ socProjectionRegularCoderivative (-X) v ↔
      (∃ τ : ℝ, 0 ≤ τ ∧ u = τ • Y) ∧ ⟪u - v, Y⟫ ≤ 0) := by
  have h : (X, 0) ∈ socComplementaritySet Plane := by
    norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2]
  have hl := mem_socProjectionRegularCoderivative_iff_normal h u v
  have hr := mem_socProjectionRegularCoderivative_iff_normal
    ((mem_socComplementaritySet_swap _ _).mpr h) u v
  rw [sub_zero, mem_regularNormalConeAt_socComplementarityPairs_left soc_normal_boundary (by simp),
    soc_normal_reflection, inner_neg_left, neg_nonpos] at hl
  rw [zero_sub, mem_regularNormalConeAt_socComplementarityPairs_right soc_normal_boundary (by simp),
    soc_normal_reflection] at hr
  exact ⟨hl, by simpa only [neg_smul, neg_inj] using hr⟩

private theorem soc_normal_xy : (X, Y) ∈ socComplementaritySet Plane := by
  norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply]

/-- The transverse tangent components cancel, so equal normal components are allowed. -/
theorem soc_normal_coupled : pair (D, D) ∈ regularNormalConeAt S (pair (X, Y)) := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_both soc_normal_xy (by simp) (by simp)]
  rintro d w _ _ ⟨c, hc⟩
  have h := congrArg (fun v : V => v.snd.snd) hc
  simp [socReflect] at h
  simp [WithLp.prod_inner_apply]
  linarith

/-- Opposite normal components fail on the tangent `(D,-D)`. -/
theorem soc_normal_uncoupled : pair (D, -D) ∉ clarkeNormalConeAt S (pair (X, Y)) := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_both soc_normal_xy (by simp) (by simp)]
  intro hn
  have h := hn D (-D) (by norm_num [WithLp.prod_inner_apply])
    (by norm_num [WithLp.prod_inner_apply]) ⟨0, by norm_num [socReflect, WithLp.ext_iff]⟩
  norm_num [WithLp.prod_inner_apply] at h

/-- The inverse graph transform agrees with the smooth coderivative at a nonzero pair. -/
theorem soc_normal_graph_coupled (a b : V) :
    pair (a, b) ∈ regularNormalConeAt S (pair (X, Y)) ↔
      -b = socProjectionDirectionalDeriv (X - Y) (-b - a) := by
  have h : 0 < ‖(X - Y).snd‖ := by
    rw [norm_pos_iff]
    norm_num [WithLp.ext_iff]
  rw [mem_regularNormalConeAt_socComplementarityPairs_iff_coderivative soc_normal_xy,
    mem_socProjectionRegularCoderivative_smooth (by simpa using h.ne) (by simpa using h.ne')]

end ComplementarityNormal

end Optimlib.Examples

#print axioms Optimlib.mem_posTangentConeAt_socComplementarityPairs_iff
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementarityPairs_iff
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_iff
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_iff_coderivative
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_iff
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_swap
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_swap
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_interior_left
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_interior_right
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_interior_left
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_interior_right
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_zero
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_zero
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_left
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_right
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_left
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_right
#print axioms Optimlib.mem_clarkeNormalConeAt_socComplementarityPairs_both
#print axioms Optimlib.mem_regularNormalConeAt_socComplementarityPairs_both
#print axioms Optimlib.Examples.soc_normal_ray_interiors
#print axioms Optimlib.Examples.soc_normal_ray_graph_axes
#print axioms Optimlib.Examples.soc_normal_ray_vertex
#print axioms Optimlib.Examples.soc_normal_ray_vertex_signs
#print axioms Optimlib.Examples.soc_normal_ray_graph_vertex
#print axioms Optimlib.Examples.soc_normal_single_boundaries
#print axioms Optimlib.Examples.soc_normal_single_wrong_multiplier
#print axioms Optimlib.Examples.soc_normal_single_missing_ray
#print axioms Optimlib.Examples.soc_normal_single_transverse
#print axioms Optimlib.Examples.soc_normal_graph_boundaries
#print axioms Optimlib.Examples.soc_normal_coupled
#print axioms Optimlib.Examples.soc_normal_uncoupled
#print axioms Optimlib.Examples.soc_normal_graph_coupled
