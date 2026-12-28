/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityTangent
public import Optimlib.Cone.SecondOrder.SecondOrderTangent
public import Optimlib.Cone.SecondOrder.SecondTangentCriterion

/-!
# Second-order complementarity at a nonzero boundary point paired with zero

The first-order direction determines whether the normal correction vanishes,
is truncated at zero, or changes along the moving frame (Chen et al., Theorem 4.5(iv)).
-/

@[expose] public section

noncomputable section

namespace Optimlib

open scoped RealInnerProductSpace
open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
local notation "Ω" => socComplementaritySet E

private theorem boundary_radial_sub {x d v : V}
    (hg : unitFirst x.snd v.snd = unitFirst x.snd d.snd) (p q : V) :
    radialSecond x.snd v.snd (p - q).snd - (p - q).fst =
      radialSecond x.snd d.snd p.snd - p.fst + (q.fst - ⟪normalize x.snd, q.snd⟫) := by
  simp [radialSecond, hg, inner_sub_right]
  ring

-- The mixed formula adds a tangential displacement k to the normal correction.
-- Its scalar component determines the coefficient of the normal; taking the
-- inner product with n then forces the curvature residual a to vanish.
private theorem boundary_mixed_iff {n k : E} (hn : ⟪n, n⟫ = 1) (hk : ⟪n, k⟫ = 0)
    (p q : V) (a : ℝ) :
    p - q + (a + (q.fst - ⟪n, q.snd⟫)) • socFrameMin n + WithLp.toLp 2 (0, k) = p ↔
      a = 0 ∧ q.snd = (-q.fst) • n + k := by
  rw [add_assoc, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj, eq_comm,
    WithLp.ext_iff, Prod.ext_iff]
  simp [socFrameMin, smul_smul]
  refine (and_congr_right ?_).trans (and_congr_left ?_)
  · intro hf
    rw [← hf]
  · intro hs
    rw [hs, inner_add_right, inner_neg_right, real_inner_smul_right, hn, hk]
    constructor <;> intro <;> linarith

private theorem boundary_complementarity {x : V} (hx : x.fst = ‖x.snd‖) : (x, 0) ∈ Ω :=
  ⟨(mem_secondOrderCone x).mpr hx.ge, (secondOrderCone E).zero_mem, inner_zero_right _⟩

variable [CompleteSpace E]

/-- A strictly inward first direction leaves the first acceleration unrestricted. -/
theorem mem_secondOrderTangentSet_socComplementaritySet_left_interior {x d : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hd : 0 < ⟪socReflect x, d⟫) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, 0) ↔ q = 0 := by
  have ht := (mem_posTangentConeAt_socComplementaritySet_left hx hp d 0).mpr
    (.inl ⟨(mem_posTangentConeAt_soc_boundary hx hp d).mpr hd.le, rfl⟩)
  rw [socReflect_inner_radial hx, mul_pos_iff_of_pos_left hp, sub_pos] at hd
  rw [mem_secondOrderTangentSet_socComplementaritySet_iff (boundary_complementarity hx) ht,
    sub_zero, sub_zero, socProjectionSecondDirectionalDeriv_of_boundary_inward hx (hx ▸ hp) hd,
    sub_eq_self]

/-- For a tangent first direction and zero second direction, a nonzero normal
acceleration requires the first acceleration to lie on the curvature boundary. -/
theorem mem_secondOrderTangentSet_socComplementaritySet_left_zero {x d : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, 0) ↔
      (p ∈ secondOrderTangentSet K x d ∧ q = 0) ∨
      (p ∈ frontier (secondOrderTangentSet K x d) ∧
        ∃ c : ℝ, 0 ≤ c ∧ q = c • socReflect x) := by
  have hr : 0 < ‖x.snd‖ := hx ▸ hp
  have ht := (mem_posTangentConeAt_socComplementaritySet_left hx hp d 0).mpr
    (.inl ⟨(mem_posTangentConeAt_soc_boundary hx hp d).mpr hd.ge, rfl⟩)
  have hb := hd
  rw [socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero] at hb
  -- Subtract the curvature from the scalar component. The projection equation
  -- then becomes exactly the first-order equation for (v, q).
  let v := WithLp.toLp 2 (p.fst - ‖x.snd‖ * ‖unitFirst x.snd d.snd‖ ^ 2, p.snd)
  have hreduce : (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, 0) ↔
      (v, q) ∈ posTangentConeAt Ω (x, 0) := by
    have hgap : radialSecond x.snd d.snd (p - q).snd - (p - q).fst =
        ⟪normalize x.snd, (v - q).snd⟫ - (v - q).fst := by
      simp [v, radialSecond]
      ring
    rw [mem_secondOrderTangentSet_socComplementaritySet_iff (boundary_complementarity hx) ht,
      mem_posTangentConeAt_socComplementaritySet_iff (boundary_complementarity hx),
      sub_zero, sub_zero, socProjectionSecondDirectionalDeriv_of_boundary_tangent hx hr hb,
      hgap, socProjectionDirectionalDeriv]
    rw [ite_eq_right hx.not_gt, ite_eq_right (show ¬ x.fst < -‖x.snd‖ by linarith),
      ite_eq_right hr.ne', ite_eq_left hx]
    simp only [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  have hgap : v.fst - radialFirst x.snd v.snd = p.fst - radialSecond x.snd d.snd p.snd := by
    simp [v, radialSecond, radialFirst]
    ring
  rw [hreduce, mem_posTangentConeAt_socComplementaritySet_left hx hp,
    mem_posTangentConeAt_soc_boundary hx hp, socReflect_inner_radial hx, hgap,
    mul_nonneg_iff_of_pos_left hp, mul_eq_zero_iff_left hp.ne', sub_nonneg, sub_eq_zero,
    mem_secondOrderTangentSet_soc_boundary_radial hx hp hd,
    mem_frontier_secondOrderTangentSet_soc_boundary_radial hx hp hd, eq_comm (a := p.fst)]

/-- A positive first-order normal displacement forces the normal to move with
the boundary. Its change contributes twice the first variation of the unit vector. -/
theorem mem_secondOrderTangentSet_socComplementaritySet_left_pos {x d w : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0)
    (hw : ∃ c : ℝ, 0 < c ∧ w = c • socReflect x) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, 0) (d, w) ↔
      p ∈ frontier (secondOrderTangentSet K x d) ∧
        q.snd = (-q.fst) • normalize x.snd - (2 * w.fst) • unitFirst x.snd d.snd := by
  obtain ⟨c, hc, hw⟩ := hw
  have ht := (mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mpr
    (.inr ⟨hd, c, hc.le, hw⟩)
  have hr : 0 < ‖x.snd‖ := hx ▸ hp
  have hn : ⟪normalize x.snd, normalize x.snd⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_normalize (norm_pos_iff.mp hr), one_pow]
  have hb := hd
  rw [socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero] at hb
  have hw₁ : 0 < w.fst := by
    rw [hw]
    exact mul_pos hc hp
  have hw₂ : w.snd = (-w.fst) • normalize x.snd := by
    rw [hw]
    simp [socReflect, hx, mul_smul, norm_smul_normalize]
  -- Subtracting w increases the radial speed by w.fst but leaves the
  -- angular velocity unchanged. The scalar speed decreases by w.fst.
  have hβ : radialFirst x.snd (d - w).snd = d.fst + w.fst := by
    rw [hb, radialFirst, radialFirst, WithLp.sub_snd, hw₂, inner_sub_right,
      real_inner_smul_right, hn, mul_one, sub_neg_eq_add]
  have hg : unitFirst x.snd (d - w).snd = unitFirst x.snd d.snd := by
    rw [unitFirst, unitFirst, hβ, ← hb, WithLp.sub_snd, hw₂, neg_smul, sub_neg_eq_add,
      add_smul, add_sub_add_right_eq_sub]
  have hdiff : (d - w).fst - radialFirst x.snd (d - w).snd = -(2 * w.fst) := by
    rw [hβ, WithLp.sub_fst]
    ring
  have hout : (d - w).fst < radialFirst x.snd (d - w).snd :=
    sub_neg.mp (hdiff.trans_lt (neg_neg_of_pos (by positivity)))
  have hk : ⟪normalize x.snd, (-(2 * w.fst)) • unitFirst x.snd d.snd⟫ = 0 := by
    rw [unitFirst, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, hn, radialFirst]
    ring
  rw [mem_secondOrderTangentSet_socComplementaritySet_iff (boundary_complementarity hx) ht,
    sub_zero, socProjectionSecondDirectionalDeriv_of_boundary_outward hx hr hout,
    socProjectionSecondMixed_of_boundary hx hr, hdiff, hg, boundary_radial_sub hg,
    boundary_mixed_iff hn hk, sub_eq_zero, neg_smul (2 * w.fst), ← sub_eq_add_neg,
    mem_frontier_secondOrderTangentSet_soc_boundary_radial hx hp hd]

end Optimlib
