/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open Filter Topology Asymptotics

namespace Optimlib.Examples

/-- A remainder of either sign stays negligible after taking the positive part. -/
theorem max_zero_second_remainder {f : ℝ → ℝ} (hf : f =o[𝓝[>] 0] (fun t => t ^ 2)) :
    HasRightExpansion (fun t => max (f t) 0) 0 0 0 := by
  have h : HasRightExpansion f 0 0 0 := by
    have ht := hf.tendsto_div_nhds_zero.const_mul 2
    rw [mul_zero] at ht
    apply ht.congr
    intro t
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  simpa using h.max_zero

-- Keep the actual parabolic quotient in each limit, not just the formula for its value.
local notation "Q[" E "]" => (fun z d p : WithLp 2 (ℝ × E) => fun t : ℝ =>
  (t ^ 2 / 2)⁻¹ • (coneProjection (secondOrderCone E) (z + t • d + (t ^ 2 / 2) • p) -
    coneProjection (secondOrderCone E) z - t • socProjectionDirectionalDeriv z d))

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "V" => WithLp 2 (ℝ × E)

private theorem second_limit_of_eq {z d p q : V} (h : socProjectionSecondDirectionalDeriv z d p = q) :
    Tendsto (Q[E] z d p) (𝓝[>] 0) (𝓝 q) := by
  rw [← h]
  exact tendsto_socProjection_second z d p

theorem projection_second_interior (d p : V) :
    Tendsto (Q[E] (socUnit E) d p) (𝓝[>] 0) (𝓝 p) := by
  apply second_limit_of_eq
  exact socProjectionSecondDirectionalDeriv_of_interior (by simp [socUnit])

theorem projection_second_negative_interior (d p : V) :
    Tendsto (Q[E] (-socUnit E) d p) (𝓝[>] 0) (𝓝 0) := by
  apply second_limit_of_eq
  exact socProjectionSecondDirectionalDeriv_of_neg_interior (by simp [socUnit])

theorem projection_second_vertex (d p : V) :
    Tendsto (Q[E] 0 d p) (𝓝[>] 0) (𝓝 (socProjectionDirectionalDeriv d p)) :=
  second_limit_of_eq (socProjectionSecondDirectionalDeriv_zero d p)

theorem projection_second_vertex_zero (p : V) :
    Tendsto (Q[E] 0 0 p) (𝓝[>] 0) (𝓝 (coneProjection (secondOrderCone E) p)) :=
  second_limit_of_eq (socProjectionSecondDirectionalDeriv_zero_zero p)

end General

local notation "Ray" => EuclideanSpace ℝ (Fin 0)

theorem projection_second_fin_zero (b : ℝ) :
    Tendsto (Q[Ray] 0 0 (WithLp.toLp 2 (b, 0))) (𝓝[>] 0) (𝓝 (WithLp.toLp 2 (max b 0, 0))) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_zero_zero, coneProjection_secondOrderCone_eq_socPosPart,
    socPosPart, socSpectralMap_of_snd_eq_zero _ _ rfl]
  rfl

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "pt" => (WithLp.toLp 2 : ℝ × Plane → V)
local notation "n" => (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
local notation "m" => (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))

attribute [local simp] WithLp.prod_norm_eq_of_L2 WithLp.prod_inner_apply NormedSpace.normalize
  radialFirst unitFirst radialSecond unitSecond

private theorem mixed_plane (t a : ℝ) :
    socProjectionSecondMixed (pt (t, n)) (pt (a, m)) 0 =
      pt (1/2, WithLp.toLp 2 (-t/2, a)) := by
  apply WithLp.ofLp_injective
  norm_num [socProjectionSecondMixed, socFrameMax]
  apply WithLp.ofLp_injective
  norm_num
  ring

theorem projection_second_positive_inward (p : V) :
    Tendsto (Q[Plane] (pt (1, n)) (pt (1, m)) p) (𝓝[>] 0) (𝓝 p) := by
  apply second_limit_of_eq
  apply socProjectionSecondDirectionalDeriv_of_boundary_inward <;> norm_num

theorem projection_second_negative_inward (p : V) :
    Tendsto (Q[Plane] (pt (-1, n)) (pt (-1, m)) p) (𝓝[>] 0) (𝓝 0) := by
  apply second_limit_of_eq
  apply socProjectionSecondDirectionalDeriv_of_neg_boundary_inward <;> norm_num

theorem projection_second_positive_outward :
    Tendsto (Q[Plane] (pt (1, n)) (pt (-1, m)) 0) (𝓝[>] 0)
      (𝓝 (pt (1/2, WithLp.toLp 2 (-1/2, -1)))) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_boundary_outward, mixed_plane] <;> norm_num

theorem projection_second_negative_outward :
    Tendsto (Q[Plane] (pt (-1, n)) (pt (1, m)) 0) (𝓝[>] 0)
      (𝓝 (pt (1/2, WithLp.toLp 2 (1/2, 1)))) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_outward, mixed_plane] <;> norm_num

theorem projection_second_positive_tangent :
    Tendsto (Q[Plane] (pt (1, n)) (pt (0, m)) 0) (𝓝[>] 0) (𝓝 (socFrameMin n)) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_boundary_tangent] <;> norm_num

theorem projection_second_negative_tangent :
    Tendsto (Q[Plane] (pt (-1, n)) (pt (0, m)) 0) (𝓝[>] 0) (𝓝 (socFrameMax n)) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent] <;> norm_num

/-- The moving frame contributes `m`, even though the acceleration is zero. -/
theorem projection_second_mixed_cross_term :
    Tendsto (Q[Plane] (pt (0, n)) (pt (1, m)) 0) (𝓝[>] 0) (𝓝 (pt (1/2, m))) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_middle, mixed_plane] <;> norm_num

/-- At and above the curvature threshold, the acceleration is unchanged. -/
theorem projection_second_positive_tangent_identity (b : ℝ) (hb : 1 ≤ b) :
    Tendsto (Q[Plane] (pt (1, n)) (pt (0, m)) (pt (b, 0))) (𝓝[>] 0) (𝓝 (pt (b, 0))) := by
  apply second_limit_of_eq
  apply socProjectionSecondDirectionalDeriv_of_boundary_tangent_le <;> norm_num [hb]

/-- The mixed formula gives the same answer at equality. -/
theorem projection_second_positive_threshold :
    Tendsto (Q[Plane] (pt (1, n)) (pt (0, m)) (pt (1, 0))) (𝓝[>] 0) (𝓝 (pt (1, 0))) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_boundary_tangent_ge,
    socProjectionSecondMixed_of_boundary] <;> norm_num

/-- In the negative cone, the threshold is `-1`, not `1`. -/
theorem projection_second_negative_tangent_zero (b : ℝ) (hb : b ≤ -1) :
    Tendsto (Q[Plane] (pt (-1, n)) (pt (0, m)) (pt (b, 0))) (𝓝[>] 0) (𝓝 0) := by
  apply second_limit_of_eq
  apply socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent_le <;> norm_num
  linarith

theorem projection_second_negative_threshold :
    Tendsto (Q[Plane] (pt (-1, n)) (pt (0, m)) (pt (-1, 0))) (𝓝[>] 0) (𝓝 0) := by
  apply second_limit_of_eq
  rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent_ge,
    socProjectionSecondMixed] <;> norm_num

/-- A nonconstant acceleration tending to the positive threshold. -/
theorem projection_second_varying_acceleration :
    Tendsto (fun t : ℝ => Q[Plane] (pt (1, n)) (pt (0, m)) (pt (1, 0) + t • pt (0, m)) t)
      (𝓝[>] 0) (𝓝 (pt (1, 0))) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have ht := hi.mono_right nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => pt (1, 0) + t • pt (0, m)) (𝓝[>] 0) (𝓝 (pt (1, 0))) := by
    simpa using (tendsto_const_nhds (x := pt (1, 0))).add
      (ht.smul (tendsto_const_nhds (x := pt (0, m))))
  have h := (tendsto_socProjection_second_hadamard (pt (1, n)) (pt (0, m)) (pt (1, 0))).comp
    (hi.prodMk hp)
  rw [socProjectionSecondDirectionalDeriv_of_boundary_tangent_le] at h
  · exact h
  all_goals norm_num

end Optimlib.Examples
