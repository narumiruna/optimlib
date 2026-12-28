/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ProjectionGraph

/-!
# Regular coderivative of the second-order cone projection

Outrata and Sun (2008), Theorem 1, in scalar-first coordinates. The two nonzero
boundaries reduce to the same inequality for a frame element of squared norm `1/2`.
At the vertex self-duality suffices, including when the cone is a ray.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- In the region of opposite spectral signs, `w` is the unit spatial direction
and `t` is the weight of the spatial component perpendicular to `w`. We include
both endpoint weights to describe limits from this region. -/
def socProjectionMixedDeriv (w : E) (t : ℝ) (v : V) : V :=
  (v.fst + ⟪w, v.snd⟫) • socFrameMax w +
    WithLp.toLp 2 (0, t • (v.snd - ⟪w, v.snd⟫ • w))

theorem two_mul_inner_socFrameMax (w : E) (v : V) :
    2 * ⟪v, socFrameMax w⟫ = v.fst + ⟪w, v.snd⟫ := by
  rw [real_inner_comm, socFrameMax, real_inner_smul_left, WithLp.prod_inner_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, Real.inner_apply]
  ring

theorem two_mul_inner_socFrameMin (w : E) (v : V) :
    2 * ⟪v, socFrameMin w⟫ = v.fst - ⟪w, v.snd⟫ := by
  rw [← socFrameMax_neg, two_mul_inner_socFrameMax, inner_neg_left, sub_eq_add_neg]

/-- The mixed derivative acts as its own adjoint. -/
theorem socProjectionMixedDeriv_inner (w : E) (t : ℝ) (u v : V) :
    ⟪socProjectionMixedDeriv w t u, v⟫ = ⟪u, socProjectionMixedDeriv w t v⟫ := by
  rw [socProjectionMixedDeriv, socProjectionMixedDeriv, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v (socFrameMax w),
    ← two_mul_inner_socFrameMax, ← two_mul_inner_socFrameMax]
  congr 1
  · ring
  · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(0 : ℝ), v.fst⟫ + ⟪t • (u.snd - ⟪w, u.snd⟫ • w), v.snd⟫ =
      ⟪u.fst, (0 : ℝ)⟫ + ⟪u.snd, t • (v.snd - ⟪w, v.snd⟫ • w)⟫
    rw [inner_zero_left, inner_zero_right, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w u.snd]
    ring

/-- At weight zero only the maximum frame component remains. -/
theorem socProjectionMixedDeriv_zero (w : E) (v : V) :
    socProjectionMixedDeriv w 0 v = (2 * ⟪v, socFrameMax w⟫) • socFrameMax w := by
  rw [socProjectionMixedDeriv, zero_smul, two_mul_inner_socFrameMax]
  exact add_zero _

/-- At weight one only the minimum frame component is removed. -/
theorem socProjectionMixedDeriv_one (w : E) (v : V) :
    socProjectionMixedDeriv w 1 v = v - (2 * ⟪v, socFrameMin w⟫) • socFrameMin w := by
  rw [socProjectionMixedDeriv, one_smul, two_mul_inner_socFrameMin, eq_sub_iff_add_eq,
    add_comm, ← add_assoc, socFrame_linear_combination]
  rw [show (v.fst - ⟪w, v.snd⟫ + (v.fst + ⟪w, v.snd⟫)) / 2 = v.fst by ring,
    show (v.fst + ⟪w, v.snd⟫ - (v.fst - ⟪w, v.snd⟫)) / 2 = ⟪w, v.snd⟫ by ring]
  apply WithLp.ofLp_injective 2
  simp
  rfl

theorem socProjectionDirectionalDeriv_middle {z : V}
    (hl : -‖z.snd‖ < z.fst) (hu : z.fst < ‖z.snd‖) (d : V) :
    socProjectionDirectionalDeriv z d =
      socProjectionMixedDeriv (normalize z.snd) ((z.fst + ‖z.snd‖) / (2 * ‖z.snd‖)) d := by
  have hr : ‖z.snd‖ ≠ 0 := by linarith
  rw [socProjectionDirectionalDeriv, ite_eq_right hu.not_gt, ite_eq_right hl.not_gt,
    ite_eq_right hr, ite_eq_right hu.ne, ite_eq_right hl.ne']
  rfl

private theorem forall_inner_le_iff_eq (u v : V) :
    (∀ d : V, ⟪u, d⟫ ≤ ⟪v, d⟫) ↔ u = v := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    rw [inner_sub_left]
    exact sub_nonpos.mpr (h _)
  · rintro rfl d
    exact le_rfl

/-- The scalar positive part along a frame element gives an interval on its ray.
Testing the residual orthogonal to `c` forces membership in the span of `c`. -/
private theorem frame_ineq_iff {c : V} (hc : ‖c‖ ^ 2 = 1 / 2) (u v : V) :
    (∀ d : V, ⟪u, d⟫ ≤ max (2 * ⟪d, c⟫) 0 * ⟪v, c⟫) ↔
      (∃ a : ℝ, 0 ≤ a ∧ u = a • c) ∧ 0 ≤ ⟪v - u, c⟫ := by
  have hcc : ⟪c, c⟫ = 1 / 2 := (real_inner_self_eq_norm_sq c).trans hc
  constructor
  · intro h
    have hn := h (-c)
    have hp := h c
    rw [inner_neg_left, inner_neg_right, hcc, max_eq_right (by norm_num), zero_mul] at hn
    rw [hcc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, max_eq_left zero_le_one, one_mul] at hp
    refine ⟨⟨2 * ⟪u, c⟫, mul_nonneg zero_le_two (neg_nonpos.mp hn), ?_⟩,
      by rwa [inner_sub_left, sub_nonneg]⟩
    let r := u - (2 * ⟪u, c⟫) • c
    have hr : ⟪r, c⟫ = 0 := by
      unfold r
      rw [inner_sub_left, real_inner_smul_left, hcc]
      ring
    have hu := h r
    rw [hr, mul_zero, max_self, zero_mul] at hu
    apply sub_eq_zero.mp
    apply real_inner_self_nonpos.mp
    change ⟪u - (2 * ⟪u, c⟫) • c, r⟫ ≤ 0
    rwa [inner_sub_left, real_inner_smul_left, real_inner_comm r c, hr, mul_zero, sub_zero]
  · rintro ⟨⟨a, ha, rfl⟩, hv⟩ d
    rw [inner_sub_left, real_inner_smul_left, hcc, sub_nonneg] at hv
    rw [real_inner_smul_left, real_inner_comm d c]
    rcases le_total ⟪d, c⟫ 0 with hd | hd
    · rw [max_eq_right (by linarith : 2 * ⟪d, c⟫ ≤ 0), zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ha hd
    · rw [max_eq_left (by positivity)]
      calc
        a * ⟪d, c⟫ = 2 * ⟪d, c⟫ * (a * (1 / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

variable [FiniteDimensional ℝ E]

/-- In the open cone the projection is locally the identity. -/
theorem mem_socProjectionRegularCoderivative_interior {z : V} (hz : ‖z.snd‖ < z.fst)
    (u v : V) : u ∈ socProjectionRegularCoderivative z v ↔ u = v := by
  rw [mem_socProjectionRegularCoderivative_iff]
  simp only [socProjectionDirectionalDeriv, hz, ↓reduceIte, forall_inner_le_iff_eq]

/-- In the open negative cone the projection is locally zero. -/
theorem mem_socProjectionRegularCoderivative_neg_interior {z : V} (hz : z.fst < -‖z.snd‖)
    (u v : V) : u ∈ socProjectionRegularCoderivative z v ↔ u = 0 := by
  have h : ¬‖z.snd‖ < z.fst := by linarith [norm_nonneg z.snd]
  rw [mem_socProjectionRegularCoderivative_iff, ← forall_inner_le_iff_eq]
  simp only [socProjectionDirectionalDeriv, h, hz, ↓reduceIte, inner_zero_left, inner_zero_right]

/-- Opposite spectral signs give a singleton with the mixed derivative weight. -/
theorem mem_socProjectionRegularCoderivative_middle {z : V}
    (hl : -‖z.snd‖ < z.fst) (hu : z.fst < ‖z.snd‖) (u v : V) :
    u ∈ socProjectionRegularCoderivative z v ↔
      u = socProjectionMixedDeriv (normalize z.snd) ((z.fst + ‖z.snd‖) / (2 * ‖z.snd‖)) v := by
  rw [mem_socProjectionRegularCoderivative_iff]
  simp only [socProjectionDirectionalDeriv_middle hl hu, ← socProjectionMixedDeriv_inner,
    forall_inner_le_iff_eq]

/-- Outrata and Sun, Theorem 1(i): off the two frontiers the adjoint equals the derivative. -/
theorem mem_socProjectionRegularCoderivative_smooth {z : V}
    (hp : z.fst ≠ ‖z.snd‖) (hn : z.fst ≠ -‖z.snd‖) (u v : V) :
    u ∈ socProjectionRegularCoderivative z v ↔ u = socProjectionDirectionalDeriv z v := by
  rcases hp.lt_or_gt with hu | hu
  · rcases hn.lt_or_gt with hl | hl
    · rw [mem_socProjectionRegularCoderivative_neg_interior hl, socProjectionDirectionalDeriv,
        ite_eq_right hu.not_gt, ite_eq_left hl]
    · rw [mem_socProjectionRegularCoderivative_middle hl hu,
        socProjectionDirectionalDeriv_middle hl hu]
  · rw [mem_socProjectionRegularCoderivative_interior hu, socProjectionDirectionalDeriv,
      ite_eq_left hu]

/-- Outrata and Sun, Theorem 1(ii): the gap lies on the minimum frame ray. -/
theorem mem_socProjectionRegularCoderivative_boundary {z : V}
    (hz : z.fst = ‖z.snd‖) (hp : 0 < z.fst) (u v : V) :
    u ∈ socProjectionRegularCoderivative z v ↔
      (∃ a : ℝ, 0 ≤ a ∧ v - u = a • socFrameMin (normalize z.snd)) ∧
        0 ≤ ⟪u, socFrameMin (normalize z.snd)⟫ := by
  have hr : 0 < ‖z.snd‖ := hz ▸ hp
  have hc := norm_socFrameMin_sq (norm_normalize (norm_pos_iff.mp hr))
  have h := frame_ineq_iff hc (v - u) v
  rw [sub_sub_cancel] at h
  rw [mem_socProjectionRegularCoderivative_iff, ← h, neg_surjective.forall]
  refine forall_congr' fun d => ?_
  rw [socProjectionDirectionalDeriv, ite_eq_right (not_lt.mpr hz.le),
    ite_eq_right (by linarith : ¬z.fst < -‖z.snd‖), ite_eq_right hr.ne', ite_eq_left hz,
    inner_add_right, real_inner_smul_right, WithLp.neg_snd, WithLp.neg_fst]
  simp only [inner_neg_right]
  rw [neg_sub_neg, two_mul_inner_socFrameMin, inner_sub_left,
    neg_add_eq_sub, le_sub_iff_add_le, add_comm, ← sub_eq_add_neg]

/-- Outrata and Sun, Theorem 1(iii): the input normal lies on the maximum frame ray. -/
theorem mem_socProjectionRegularCoderivative_neg_boundary {z : V}
    (hz : z.fst = -‖z.snd‖) (hp : z.fst < 0) (u v : V) :
    u ∈ socProjectionRegularCoderivative z v ↔
      (∃ a : ℝ, 0 ≤ a ∧ u = a • socFrameMax (normalize z.snd)) ∧
        0 ≤ ⟪v - u, socFrameMax (normalize z.snd)⟫ := by
  have hr : 0 < ‖z.snd‖ := by linarith
  have hc := norm_socFrameMax_sq (norm_normalize (norm_pos_iff.mp hr))
  rw [mem_socProjectionRegularCoderivative_iff, ← frame_ineq_iff hc]
  refine forall_congr' fun d => ?_
  rw [socProjectionDirectionalDeriv, ite_eq_right (hp.trans hr).not_gt,
    ite_eq_right (not_lt.mpr hz.ge), ite_eq_right hr.ne', ite_eq_right (hp.trans hr).ne,
    ite_eq_left hz, real_inner_smul_right, two_mul_inner_socFrameMax]

/-- Outrata and Sun, Theorem 1(iv): the vertex formula is a cone order interval. -/
theorem mem_socProjectionRegularCoderivative_zero (u v : V) :
    u ∈ socProjectionRegularCoderivative 0 v ↔
      u ∈ secondOrderCone E ∧ v - u ∈ secondOrderCone E := by
  rw [mem_socProjectionRegularCoderivative_iff, mem_secondOrderCone_iff_inner_nonneg E u,
    mem_secondOrderCone_iff_inner_nonneg E (v - u)]
  simp only [socProjectionDirectionalDeriv, WithLp.zero_snd, norm_zero, WithLp.zero_fst,
    neg_zero, lt_self_iff_false, ↓reduceIte]
  constructor
  · intro h
    constructor
    · intro d hd
      have hn := h (-d)
      rw [socPosPart_of_neg_mem (by rwa [neg_neg]), inner_neg_right, inner_zero_right] at hn
      exact neg_nonpos.mp hn
    · intro d hd
      rw [inner_sub_left, sub_nonneg]
      simpa only [socPosPart_of_mem hd] using h d
  · rintro ⟨hu, hv⟩ d
    have hp := hv _ (socPosPart_mem d)
    rw [inner_sub_left] at hp
    have hn := hu _ (socNegPart_mem d)
    calc
      ⟪u, d⟫ = ⟪u, socPosPart d⟫ - ⟪u, socNegPart d⟫ := by
        rw [← inner_sub_right, socPosPart_sub_socNegPart]
      _ ≤ ⟪v, socPosPart d⟫ := (sub_le_self _ hn).trans (sub_nonneg.mp hp)

end Optimlib
