/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Tangent
import Mathlib.Tactic.Module

/-!
# Tangent cones to the second-order cone complementarity set

The six cases of Chen, Ye, Zhang and Zhou (2019), Lemma 4.2. At a pair of nonzero
boundary points, the scalar and vector coordinates of the projection derivative
encode tangency to both boundaries and a coupling between the two directions.
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E

private theorem swap_tangent {x y d w : V} (h : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    (w, d) ∈ posTangentConeAt Ω (y, x) := by
  obtain ⟨c, u, hu, hmem, hcu⟩ := mem_tangentConeAt_iff_exists_seq.mp h
  refine mem_tangentConeAt_iff_exists_seq.mpr ⟨c, fun k => (u k).swap,
    (continuous_swap.tendsto _).comp hu, ?_, (continuous_swap.tendsto _).comp hcu⟩
  exact hmem.mono fun k hk => (mem_socComplementaritySet_swap (x + (u k).1) (y + (u k).2)).mpr hk

/-- Swapping both the point and the direction preserves tangency. -/
theorem mem_posTangentConeAt_socComplementaritySet_swap (x y d w : V) :
    (w, d) ∈ posTangentConeAt Ω (y, x) ↔ (d, w) ∈ posTangentConeAt Ω (x, y) :=
  ⟨swap_tangent, swap_tangent⟩

-- In the mixed region, take the inner product of the vector equation with the
-- unit normal to isolate its radial part. Clearing the remaining denominator
-- gives the coupling equation.
private theorem mixed_frame_iff {n : E} (hn : ‖n‖ = 1) {a b : ℝ} (hab : 0 < a + b)
    (d w : V) :
    ((d - w).fst + ⟪n, (d - w).snd⟫) • socFrameMax n +
      WithLp.toLp 2 (0, (a / (a + b)) • ((d - w).snd - ⟪n, (d - w).snd⟫ • n)) = d ↔
        ⟪n, d.snd⟫ = d.fst ∧ ⟪n, w.snd⟫ = -w.fst ∧
          a • (-w.snd) - b • d.snd = (a * w.fst - b * d.fst) • n := by
  rw [WithLp.ext_iff, Prod.ext_iff]
  simp [socFrameMax, smul_smul, inner_sub_right]
  constructor
  · rintro ⟨hs, hv⟩
    rw [hs] at hv
    have h := congrArg (fun v => ⟪n, v⟫) hv
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self, mul_zero, add_zero] at h
    refine ⟨h.symm, by linarith, ?_⟩
    have he : ⟪n, d.snd⟫ - ⟪n, w.snd⟫ = d.fst + w.fst := by linarith
    rw [he] at hv
    have hc := congrArg (fun v => (a + b) • v) hv
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hab.ne'] at hc
    linear_combination (norm := module) hc
  · rintro ⟨hd, hw, hc⟩
    rw [hd, hw, show (d.fst - w.fst + (d.fst - -w.fst)) * 2⁻¹ = d.fst by ring]
    refine ⟨rfl, smul_right_injective E hab.ne' ?_⟩
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hab.ne']
    linear_combination (norm := module) hc

private theorem coupling_iff {x : V} {n : E} (hx : 0 < x.fst) (hxn : x.snd = x.fst • n)
    (b : ℝ) (d w : V) :
    (∃ c : ℝ, x.fst • socReflect w - b • d = c • x) ↔
      x.fst • (-w.snd) - b • d.snd = (x.fst * w.fst - b * d.fst) • n := by
  simp [WithLp.ext_iff, Prod.ext_iff, socReflect, hxn, smul_smul]
  constructor
  · rintro ⟨c, hc, he⟩
    rwa [hc]
  · intro he
    refine ⟨(x.fst * w.fst - b * d.fst) / x.fst, ?_⟩
    rw [div_mul_cancel₀ _ hx.ne']
    exact ⟨rfl, he⟩

-- On the positive boundary, the derivative can add only a nonnegative
-- multiple of the smaller frame element. A nonzero correction forces tangency.
private theorem boundary_frame_iff {n : E} (hn : ‖n‖ = 1) (d w : V) :
    d - w + max (⟪n, (d - w).snd⟫ - (d - w).fst) 0 • socFrameMin n = d ↔
      (⟪n, d.snd⟫ ≤ d.fst ∧ w = 0) ∨
      (⟪n, d.snd⟫ = d.fst ∧ ∃ c : ℝ, 0 ≤ c ∧ w = c • socFrameMin n) := by
  let f := fun u : V => ⟪n, u.snd⟫ - u.fst
  change d - w + max (f (d - w)) 0 • socFrameMin n = d ↔ _
  have hf (c : ℝ) : f (d - c • socFrameMin n) = f d + c := by
    simp [f, socFrameMin, inner_add_right, real_inner_smul_right, hn]
    ring
  constructor
  · intro he
    have hw : w = max (f (d - w)) 0 • socFrameMin n := by
      rwa [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj, eq_comm] at he
    rcases le_or_gt (f (d - w)) 0 with h | h
    · rw [max_eq_right h, zero_smul] at hw
      rw [hw, sub_zero] at h
      exact Or.inl ⟨sub_nonpos.mp h, hw⟩
    · rw [max_eq_left h.le] at hw
      have heq := hf (f (d - w))
      rw [← hw] at heq
      exact Or.inr ⟨sub_eq_zero.mp (add_eq_right.mp heq.symm), _, h.le, hw⟩
  · rintro (⟨hd, rfl⟩ | ⟨hd, c, hc, rfl⟩)
    · rw [sub_zero, max_eq_right (show f d ≤ 0 from sub_nonpos.mpr hd), zero_smul, add_zero]
    · rw [hf, show f d = 0 from sub_eq_zero.mpr hd, zero_add, max_eq_left hc, sub_add_cancel]

/-- The smaller frame element at a nonzero boundary point generates the reflected ray. -/
private theorem socFrameMin_ray_iff {x : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (w : V) :
    (∃ c : ℝ, 0 ≤ c ∧ w = c • socFrameMin (normalize x.snd)) ↔
      ∃ c : ℝ, 0 ≤ c ∧ w = c • socReflect x := by
  have he : socReflect x = (2 * x.fst) • socFrameMin (normalize x.snd) := by
    rw [socFrameMin, smul_smul, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
    apply WithLp.ofLp_injective 2
    simp [socReflect, hx, norm_smul_normalize]
  have ht : 0 < 2 * x.fst := by positivity
  rw [he]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c / (2 * x.fst), div_nonneg hc ht.le, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ht.ne']
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c * (2 * x.fst), mul_nonneg hc ht.le, smul_smul _ _ _⟩

variable [CompleteSpace E]

/-- With the first point in the open cone, the second direction must vanish. -/
theorem mem_posTangentConeAt_socComplementaritySet_interior_left {x : V}
    (hx : ‖x.snd‖ < x.fst) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (x, 0) ↔ w = 0 := by
  have h : (x, 0) ∈ Ω :=
    ⟨(mem_secondOrderCone x).mpr hx.le, (secondOrderCone E).zero_mem, inner_zero_right _⟩
  rw [mem_posTangentConeAt_socComplementaritySet_iff h, sub_zero,
    socProjectionDirectionalDeriv, ite_eq_left hx, sub_eq_self]

/-- With the second point in the open cone, the first direction must vanish. -/
theorem mem_posTangentConeAt_socComplementaritySet_interior_right {y : V}
    (hy : ‖y.snd‖ < y.fst) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (0, y) ↔ d = 0 := by
  rw [mem_posTangentConeAt_socComplementaritySet_swap y 0 w d,
    mem_posTangentConeAt_socComplementaritySet_interior_left hy]

/-- The complementarity set is its own tangent cone at the vertex. -/
theorem mem_posTangentConeAt_socComplementaritySet_zero (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (0, 0) ↔ (d, w) ∈ Ω := by
  have h : (0, 0) ∈ Ω :=
    ⟨(secondOrderCone E).zero_mem, (secondOrderCone E).zero_mem, inner_zero_right _⟩
  rw [mem_posTangentConeAt_socComplementaritySet_iff h, sub_zero,
    mem_socComplementaritySet_iff, coneProjection_secondOrderCone_eq_socPosPart]
  simp [socProjectionDirectionalDeriv]

/-- At two nonzero complementary points, the directions must be tangent to their
respective boundaries and their vector components must satisfy a coupling condition. -/
theorem mem_posTangentConeAt_socComplementaritySet_both {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (x, y) ↔
      ⟪d, y⟫ = 0 ∧ ⟪w, x⟫ = 0 ∧ ∃ c : ℝ, x.fst • socReflect w - y.fst • d = c • x := by
  obtain ⟨hxb, hyb, _⟩ := socComplementarity_boundary hxy hx hy
  let n := normalize x.snd
  have hn : ‖n‖ = 1 := norm_normalize (norm_ne_zero_iff.mp (hxb ▸ hx).ne')
  have hxn : x.snd = x.fst • n := by rw [hxb]; exact (norm_smul_normalize _).symm
  have hyn : y.snd = y.fst • (-n) := by
    rw [← socComplementarity_normal hxy hx hy, hyb, norm_smul_normalize]
  have hab := add_pos hx hy
  obtain ⟨hr, hu⟩ := socComplementarity_sub_frame hxy hx hy
  have hd : ⟪d, y⟫ = 0 ↔ ⟪n, d.snd⟫ = d.fst := by
    rw [real_inner_comm, WithLp.prod_inner_apply, Real.inner_apply]
    change y.fst * d.fst + ⟪y.snd, d.snd⟫ = 0 ↔ _
    rw [hyn, real_inner_smul_left, inner_neg_left, mul_neg, ← sub_eq_add_neg, ← mul_sub,
      mul_eq_zero_iff_left hy.ne', sub_eq_zero, eq_comm]
  have hw : ⟪w, x⟫ = 0 ↔ ⟪n, w.snd⟫ = -w.fst := by
    rw [real_inner_comm, WithLp.prod_inner_apply, Real.inner_apply]
    change x.fst * w.fst + ⟪x.snd, w.snd⟫ = 0 ↔ _
    rw [hxn, real_inner_smul_left, ← mul_add, mul_eq_zero_iff_left hx.ne', add_comm,
      add_eq_zero_iff_eq_neg]
  have hl : -(x.fst + y.fst) < x.fst - y.fst := by linarith
  have hh : x.fst - y.fst < x.fst + y.fst := by linarith
  have hscale : (x.fst - y.fst + (x.fst + y.fst)) / (2 * (x.fst + y.fst)) =
      x.fst / (x.fst + y.fst) := by
    rw [show x.fst - y.fst + (x.fst + y.fst) = 2 * x.fst by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [mem_posTangentConeAt_socComplementaritySet_iff hxy, socProjectionDirectionalDeriv,
    hr, hu, WithLp.sub_fst, ite_eq_right hh.not_gt, ite_eq_right hl.not_gt,
    ite_eq_right hab.ne', ite_eq_right hh.ne, ite_eq_right hl.ne', hscale,
    mixed_frame_iff hn hab, hd, hw, coupling_iff hx hxn]

/-- At a nonzero boundary point paired with zero, either the second direction
vanishes or it lies on the reflected ray and the first direction is tangential. -/
theorem mem_posTangentConeAt_socComplementaritySet_left {x : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (x, 0) ↔
      (d ∈ posTangentConeAt (secondOrderCone E : Set V) x ∧ w = 0) ∨
      (⟪socReflect x, d⟫ = 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ w = c • socReflect x) := by
  have h : (x, 0) ∈ Ω :=
    ⟨(mem_secondOrderCone x).mpr hx.ge, (secondOrderCone E).zero_mem, inner_zero_right _⟩
  have hr : 0 < ‖x.snd‖ := hx ▸ hp
  have hn := norm_normalize (norm_ne_zero_iff.mp hr.ne')
  have hl : -‖x.snd‖ ≤ x.fst := (neg_nonpos.mpr hr.le).trans hp.le
  rw [mem_posTangentConeAt_socComplementaritySet_iff h, sub_zero,
    socProjectionDirectionalDeriv, ite_eq_right hx.not_gt, ite_eq_right hl.not_gt,
    ite_eq_right hr.ne', ite_eq_left hx, boundary_frame_iff hn,
    mem_posTangentConeAt_soc_boundary hx hp, socReflect_inner_normalize hx,
    mul_nonneg_iff_of_pos_left hp, sub_nonneg, mul_eq_zero_iff_left hp.ne', sub_eq_zero,
    eq_comm (a := d.fst), socFrameMin_ray_iff hx hp]

/-- The reflected-ray alternative with the first point at zero. -/
theorem mem_posTangentConeAt_socComplementaritySet_right {y : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (0, y) ↔
      (w ∈ posTangentConeAt (secondOrderCone E : Set V) y ∧ d = 0) ∨
      (⟪socReflect y, w⟫ = 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ d = c • socReflect y) := by
  rw [mem_posTangentConeAt_socComplementaritySet_swap y 0 w d,
    mem_posTangentConeAt_socComplementaritySet_left hy hp]

end Optimlib
