/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples

section ComplementarityLimitingNormal

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "R" => WithLp 2 (ℝ × Ray)
local notation "rayPair" => (WithLp.toLp 2 : R × R → WithLp 2 (R × R))

theorem soc_limiting_normal_ray_axes (a b : R) :
    let S := socComplementarityPairs Ray
    (rayPair (a, b) ∈ limitingNormalConeAt S (rayPair (socUnit Ray, 0)) ↔ a = 0) ∧
    (rayPair (a, b) ∈ limitingNormalConeAt S (rayPair (0, socUnit Ray)) ↔ b = 0) := by
  have hx : ‖(socUnit Ray).snd‖ < (socUnit Ray).fst := by simp [socUnit]
  exact ⟨mem_limitingNormalConeAt_socComplementarityPairs_interior_left hx a b,
    mem_limitingNormalConeAt_socComplementarityPairs_interior_right hx a b⟩

/-- With no unit spatial direction the vertex union reduces to the axes and
the negative quadrant. -/
theorem soc_limiting_normal_ray_vertex (a b : R) :
    rayPair (a, b) ∈ limitingNormalConeAt (socComplementarityPairs Ray) (rayPair (0, 0)) ↔
      a = 0 ∨ b = 0 ∨ a.fst ≤ 0 ∧ b.fst ≤ 0 := by
  have hw (w : Ray) : ‖w‖ ≠ 1 := by simp [Subsingleton.elim w 0]
  rw [mem_limitingNormalConeAt_socComplementarityPairs_zero]
  simp [socComplementarityVertexNormal, hw, Subsingleton.elim a.snd 0, Subsingleton.elim b.snd 0]

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "pair" => (WithLp.toLp 2 : V × V → WithLp 2 (V × V))
local notation "S" => socComplementarityPairs ℝ
local notation "X" => (WithLp.toLp 2 (1, 1) : V)
local notation "Y" => (WithLp.toLp 2 (1, -1) : V)
local notation "U" => socUnit ℝ

private theorem soc_limiting_normal_boundary : (X).fst = ‖(X).snd‖ := by simp

/-- A positive reflected multiplier and an orthogonal second component select
the mixed limit, not a regular normal. -/
theorem soc_limiting_normal_not_regular :
    pair (Y, X) ∈ limitingNormalConeAt S (pair (X, 0)) ∧
    pair (Y, X) ∉ regularNormalConeAt S (pair (X, 0)) := by
  rw [mem_limitingNormalConeAt_socComplementarityPairs_left soc_limiting_normal_boundary (by simp),
    mem_regularNormalConeAt_socComplementarityPairs_left soc_limiting_normal_boundary (by simp)]
  refine ⟨.inr (.inl ⟨?_, 1, by simp [socReflect]⟩), ?_⟩
  · norm_num [socReflect, WithLp.prod_inner_apply]
  · rintro ⟨⟨τ, hτ, he⟩, -⟩
    have hf := congrArg WithLp.fst he
    simp [socReflect] at hf
    linarith

/-- A strictly positive pairing excludes the mixed and regular branches alike. -/
theorem soc_clarke_normal_not_limiting :
    pair (U, -Y) ∈ clarkeNormalConeAt S (pair (0, X)) ∧
    pair (U, -Y) ∉ limitingNormalConeAt S (pair (0, X)) := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_right soc_limiting_normal_boundary (by simp),
    mem_limitingNormalConeAt_socComplementarityPairs_right soc_limiting_normal_boundary (by simp)]
  refine ⟨⟨-1, by simp [socReflect]⟩, ?_⟩
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.toLp_eq_zero]

/-- The normal (-Y,-U) gives output U and input U+Y. Changing the output
sign, the input sign or the base point sign loses membership. -/
theorem soc_limiting_normal_dual_signs :
    U ∈ socProjectionLimitingCoderivative X (U + Y) ∧
    -U ∉ socProjectionLimitingCoderivative X (U + Y) ∧
    U ∉ socProjectionLimitingCoderivative X (-(U + Y)) ∧
    U ∉ socProjectionLimitingCoderivative (-X) (U + Y) := by
  have h : (X, 0) ∈ socComplementaritySet ℝ := by simp [socComplementaritySet]
  have hl (u : V) := mem_socProjectionLimitingCoderivative_iff_normal h u (U + Y)
  have hv := mem_socProjectionLimitingCoderivative_iff_normal h U (-(U + Y))
  have hr := mem_socProjectionLimitingCoderivative_iff_normal
    ((mem_socComplementaritySet_swap _ _).mpr h) U (U + Y)
  simp only [sub_zero, mem_limitingNormalConeAt_socComplementarityPairs_left
    soc_limiting_normal_boundary (by simp)] at hl hv
  rw [zero_sub, mem_limitingNormalConeAt_socComplementarityPairs_right
    soc_limiting_normal_boundary (by simp)] at hr
  rw [hl, hl, hv, hr]
  refine ⟨.inr (.inr ⟨⟨1, zero_le_one, by simp [socReflect]⟩, ?_⟩), ?_, ?_, ?_⟩
  all_goals norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.ext_iff]

/-- The vertex includes the nonzero boundary families on both sides. The
second component of the first pair is outside the negative cone. -/
theorem soc_limiting_normal_vertex_boundary :
    let B : V := WithLp.toLp 2 (0, 1)
    pair (-Y, B) ∈ limitingNormalConeAt S (pair (0, 0)) ∧
    pair (B, -Y) ∈ limitingNormalConeAt S (pair (0, 0)) := by
  have h : ((0 : V), 0) ∈ socComplementaritySet ℝ := by simp [socComplementaritySet]
  dsimp only
  rw [mem_limitingNormalConeAt_socComplementarityPairs_swap h (-Y), and_self,
    mem_limitingNormalConeAt_socComplementarityPairs_zero]
  refine .inr (.inr (.inr ⟨1, by norm_num, .inr (.inl ⟨⟨2, by norm_num, ?_⟩, ?_⟩)⟩))
  · norm_num [socFrameMin, WithLp.ext_iff]
  · norm_num [socFrameMin, WithLp.prod_inner_apply]

local notation "W" => WithLp 2 (ℝ × V)
local notation "p" => (WithLp.toLp 2 (1, WithLp.toLp 2 (1, 0)) : W)
local notation "q" => (WithLp.toLp 2 (2, WithLp.toLp 2 (-2, 0)) : W)
local notation "d" => (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1)) : W)
local notation "pair₃" => (WithLp.toLp 2 : W × W → WithLp 2 (W × W))

/-- The transverse weight is 1/3, not 2/3. -/
theorem soc_limiting_normal_mixed_weight :
    let N := limitingNormalConeAt (socComplementarityPairs V) (pair₃ (p, q))
    pair₃ ((2 : ℝ) • d, d) ∈ N ∧ pair₃ (d, (2 : ℝ) • d) ∉ N := by
  have hpq : (p, q) ∈ socComplementaritySet V := by
    norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply,
      Real.sqrt_le_iff]
  have hn : ‖(p).snd‖ = 1 := by norm_num
  dsimp only
  rw [mem_limitingNormalConeAt_socComplementarityPairs_both hpq (by simp) (by simp),
    mem_limitingNormalConeAt_socComplementarityPairs_both hpq (by simp) (by simp),
    normalize_eq_self_of_norm_eq_one hn]
  norm_num [socProjectionMixedDeriv, WithLp.prod_inner_apply, WithLp.ext_iff]

/-- The same transverse pair occurs at the vertex via the mixed branch. -/
theorem soc_limiting_normal_vertex_mixed :
    pair₃ ((2 : ℝ) • d, d) ∈ limitingNormalConeAt (socComplementarityPairs V) (pair₃ (0, 0)) := by
  rw [mem_limitingNormalConeAt_socComplementarityPairs_zero]
  refine .inr (.inr (.inr ⟨(p).snd, by norm_num, .inl ⟨1 / 3, ?_, ?_⟩⟩))
  · norm_num [Set.mem_Icc]
  · norm_num [socProjectionMixedDeriv, WithLp.prod_inner_apply, WithLp.ext_iff]

end ComplementarityLimitingNormal

end Optimlib.Examples

#print axioms Optimlib.socComplementarityVertexNormal
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_iff_coderivative
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_swap
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_interior_left
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_interior_right
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_both
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_left
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_right
#print axioms Optimlib.mem_limitingNormalConeAt_socComplementarityPairs_zero
#print axioms Optimlib.Examples.soc_limiting_normal_ray_axes
#print axioms Optimlib.Examples.soc_limiting_normal_ray_vertex
#print axioms Optimlib.Examples.soc_limiting_normal_not_regular
#print axioms Optimlib.Examples.soc_clarke_normal_not_limiting
#print axioms Optimlib.Examples.soc_limiting_normal_dual_signs
#print axioms Optimlib.Examples.soc_limiting_normal_vertex_boundary
#print axioms Optimlib.Examples.soc_limiting_normal_mixed_weight
#print axioms Optimlib.Examples.soc_limiting_normal_vertex_mixed
