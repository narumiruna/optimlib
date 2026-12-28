/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "R" => WithLp 2 (ℝ × Ray)
local notation "ray" => (fun a : ℝ => WithLp.toLp 2 (a, (0 : Ray)))

/-- Direct test against the two slopes of the scalar positive part. -/
theorem regular_vertex_fin_zero (u v : R) :
    u ∈ socProjectionRegularCoderivative 0 v ↔ 0 ≤ u.fst ∧ u.fst ≤ v.fst := by
  have hi (x y : R) : ⟪x, y⟫ = y.fst * x.fst := by
    rw [WithLp.prod_inner_apply, show x.ofLp.2 = 0 from Subsingleton.elim _ _,
      inner_zero_left, add_zero, Real.inner_apply, mul_comm]
    rfl
  have hd (d : R) : (socProjectionDirectionalDeriv 0 d).fst = max d.fst 0 := by
    simp [socProjectionDirectionalDeriv, socPosPart,
      socSpectralMap_of_snd_eq_zero _ d (Subsingleton.elim _ _)]
  rw [mem_socProjectionRegularCoderivative_iff]
  simp only [hi, hd]
  constructor
  · intro h
    exact ⟨by simpa using h (ray (-1)), by simpa using h (ray 1)⟩
  · rintro ⟨hu, hv⟩ d
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hu).trans
      (mul_le_mul_of_nonneg_left hv (le_max_right _ _))

/-- Independent scalar check via the positive, negative and zero base points,
without using the vertex union theorem. -/
theorem limiting_vertex_fin_zero (u v : R) :
    u ∈ socProjectionLimitingCoderivative 0 v ↔
      u = v ∨ u = 0 ∨ 0 ≤ u.fst ∧ u.fst ≤ v.fst := by
  rw [mem_socProjectionLimitingCoderivative_iff]
  constructor
  · rintro ⟨a, b, c, -, hb, hc, h⟩
    have hs : IsClosed {p : R × R | p.1 = p.2 ∨ p.1 = 0 ∨
        0 ≤ p.1.fst ∧ p.1.fst ≤ p.2.fst} := by
      simp only [Set.ofPred_or, Set.ofPred_and]
      exact (isClosed_eq continuous_fst continuous_snd).union
        ((isClosed_eq continuous_fst continuous_const).union
          ((isClosed_le continuous_const (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop))))
    apply hs.mem_of_tendsto (hb.prodMk_nhds hc)
    apply Filter.Eventually.of_forall
    intro n
    have hz : (a n).snd = 0 := Subsingleton.elim _ _
    have hm := h n
    rcases lt_trichotomy (a n).fst 0 with hn | he | hp
    · rw [mem_socProjectionRegularCoderivative_neg_interior (by simpa [hz] using hn)] at hm
      exact Or.inr (Or.inl hm)
    · have he' : a n = 0 := WithLp.ofLp_injective 2 (Prod.ext he hz)
      rw [he', regular_vertex_fin_zero] at hm
      exact Or.inr (Or.inr hm)
    · rw [mem_socProjectionRegularCoderivative_interior (by simpa [hz] using hp)] at hm
      exact Or.inl hm
  · obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have hc : Continuous ray := by fun_prop
    have h0 : Filter.Tendsto (fun n => ray (r n)) Filter.atTop (nhds 0) :=
      (hc.tendsto 0).comp hr0
    rintro (rfl | rfl | h)
    · exact ⟨_, _, _, h0, tendsto_const_nhds, tendsto_const_nhds, fun n =>
        (mem_socProjectionRegularCoderivative_interior (by simpa using hr n) _ _).mpr rfl⟩
    · have h0' := h0.neg
      rw [neg_zero] at h0'
      exact ⟨_, _, _, h0', tendsto_const_nhds, tendsto_const_nhds, fun n =>
        (mem_socProjectionRegularCoderivative_neg_interior (by simpa using hr n) _ _).mpr rfl⟩
    · exact ⟨_, _, _, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
        fun _ => (regular_vertex_fin_zero _ _).mpr h⟩

/-- On the scalar ray, the unit-direction branches disappear from the union. -/
theorem limiting_vertex_union_fin_zero (a b : ℝ) :
    ray a ∈ socProjectionLimitingCoderivative 0 (ray b) ↔
      a = b ∨ a = 0 ∨ 0 ≤ a ∧ a ≤ b := by
  have h (w : Ray) : ‖w‖ ≠ 1 := by simp [show w = 0 from Subsingleton.elim _ _]
  rw [mem_socProjectionLimitingCoderivative_zero]
  simp [h, WithLp.toLp_eq_zero]

theorem limiting_vertex_scalar_interval :
    ray 1 ∈ socProjectionLimitingCoderivative 0 (ray 2) := by
  norm_num [limiting_vertex_union_fin_zero]

/-- For a negative argument both endpoints survive but not their midpoint. -/
theorem limiting_vertex_scalar_not_midpoint {b : ℝ} (hb : b < 0) :
    ray b ∈ socProjectionLimitingCoderivative 0 (ray b) ∧
    ray 0 ∈ socProjectionLimitingCoderivative 0 (ray b) ∧
    ray (b / 2) ∉ socProjectionLimitingCoderivative 0 (ray b) := by
  simp [limiting_vertex_union_fin_zero]
  constructor <;> grind

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- The two nontrivial segment interiors from Outrata and Sun, Example 1,
with the argument scaled by four and the scalar coordinate first. -/
theorem limiting_vertex_two_segments :
    vec (-1, 3) ∈ socProjectionLimitingCoderivative 0 (vec (0, 4)) ∧
    vec (1, 1) ∈ socProjectionLimitingCoderivative 0 (vec (0, 4)) := by
  rw [mem_socProjectionLimitingCoderivative_zero, mem_socProjectionLimitingCoderivative_zero]
  constructor
  · refine .inr (.inr (.inr ⟨-1, by norm_num, .inr (.inl ⟨⟨2, by norm_num, ?_⟩, ?_⟩)⟩))
    · apply WithLp.ofLp_injective
      norm_num [socFrameMin]
    · norm_num [socFrameMin, WithLp.prod_inner_apply, Real.inner_apply]
  · refine .inr (.inr (.inr ⟨1, by norm_num, .inr (.inr ⟨⟨2, by norm_num, ?_⟩, ?_⟩)⟩))
    · apply WithLp.ofLp_injective
      norm_num [socFrameMax]
    · norm_num [socFrameMax, WithLp.prod_inner_apply, Real.inner_apply]

/-- The transverse coordinate records the full closed interval of mixed weights.
The two endpoint operators are distinct here, unlike on a plane. -/
theorem limiting_vertex_mixed_weights {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    WithLp.toLp 2 (-1, vec (-1, 4 * t)) ∈
      socProjectionLimitingCoderivative 0 (WithLp.toLp 2 (0, vec (-2, 4))) := by
  have hw : ‖vec (1, 0)‖ = 1 := by norm_num
  rw [mem_socProjectionLimitingCoderivative_zero]
  refine .inr (.inr (.inr ⟨vec (1, 0), hw, .inl ⟨t, ht, ?_⟩⟩))
  apply WithLp.ofLp_injective
  norm_num [socProjectionMixedDeriv, socFrameMax, WithLp.prod_inner_apply, Real.inner_apply]
  apply WithLp.ofLp_injective
  norm_num [mul_comm]

/-- A convex hull of the limiting values would incorrectly include this midpoint. -/
theorem limiting_vertex_not_segment_hull :
    vec (0, 2) ∉ socProjectionLimitingCoderivative 0 (vec (0, 4)) := by
  rw [mem_socProjectionLimitingCoderivative_zero]
  rintro (h | h | ⟨h, -⟩ | ⟨w, hw, (⟨t, -, h⟩ | ⟨⟨a, -, h⟩, -⟩ | ⟨⟨a, -, h⟩, -⟩)⟩)
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · have hf := congrArg WithLp.fst h
    norm_num [socProjectionMixedDeriv, socFrameMax, Real.inner_apply] at hf
    have : w = 0 := by linarith
    simp [this] at hw
  · have hf := congrArg WithLp.fst h
    norm_num [socFrameMin] at hf
    norm_num [hf, sub_eq_zero] at h
  · have hf := congrArg WithLp.fst h
    norm_num [socFrameMax] at hf
    norm_num [hf, sub_eq_zero] at h

end Optimlib.Examples

#print axioms Optimlib.mem_socProjectionLimitingCoderivative_zero
#print axioms Optimlib.Examples.regular_vertex_fin_zero
#print axioms Optimlib.Examples.limiting_vertex_fin_zero
#print axioms Optimlib.Examples.limiting_vertex_union_fin_zero
#print axioms Optimlib.Examples.limiting_vertex_scalar_interval
#print axioms Optimlib.Examples.limiting_vertex_scalar_not_midpoint
#print axioms Optimlib.Examples.limiting_vertex_two_segments
#print axioms Optimlib.Examples.limiting_vertex_mixed_weights
#print axioms Optimlib.Examples.limiting_vertex_not_segment_hull
