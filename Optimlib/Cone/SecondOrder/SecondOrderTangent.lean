/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Tangent
public import Optimlib.Cone.SecondOrder.SecondTangentCriterion

/-!
# Second-order tangent sets of the second-order cone and its negative

At a nonzero boundary point with tangential velocity, the curvature translates
the first-order half-space. We give both the radial and the coordinate criteria.
-/

@[expose] public section

noncomputable section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)

/-- The reflected inner product in terms of the first radial coefficient. -/
theorem socReflect_inner_radial {x : V} (hx : x.fst = ‖x.snd‖) (d : V) :
    ⟪socReflect x, d⟫ = x.fst * (d.fst - radialFirst x.snd d.snd) :=
  socReflect_inner_normalize hx d

private theorem radialFirst_eq_of_tangent {x d : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) : d.fst = radialFirst x.snd d.snd := by
  rwa [socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero] at hd

/-- Multiplying by the positive radius removes the denominators in the radial test. -/
private theorem soc_curvature {x d : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    x.fst * (p.fst - radialSecond x.snd d.snd p.snd) =
      ⟪socReflect x, p⟫ - (‖d.snd‖ ^ 2 - d.fst ^ 2) := by
  have hr : 0 < ‖x.snd‖ := hx ▸ hp
  rw [socReflect_inner, mul_sub, hx, norm_mul_radialSecond hr.ne',
    radialFirst_eq_of_tangent hx hp hd]
  ring

variable [CompleteSpace E]

/-- At an interior point every acceleration is feasible. -/
theorem secondOrderTangentSet_soc_interior {x : V} (hx : ‖x.snd‖ < x.fst) (d : V) :
    secondOrderTangentSet K x d = univ := by
  have hd : d ∈ posTangentConeAt K x := by
    rw [posTangentConeAt_soc_interior hx]
    exact mem_univ _
  ext p
  rw [mem_secondOrderTangentSet_soc_iff ((mem_secondOrderCone x).mpr hx.le) hd,
    socProjectionSecondDirectionalDeriv_of_interior hx]
  simp

/-- At the vertex the second-order tangent set is the tangent cone at the velocity. -/
theorem secondOrderTangentSet_soc_zero {d : V} (hd : d ∈ secondOrderCone E) :
    secondOrderTangentSet K 0 d = posTangentConeAt K d := by
  have ht : d ∈ posTangentConeAt K 0 := by rwa [posTangentConeAt_soc_zero]
  ext p
  rw [mem_secondOrderTangentSet_soc_iff (secondOrderCone E).zero_mem ht,
    socProjectionSecondDirectionalDeriv_zero, mem_posTangentConeAt_soc_iff hd]

/-- A strictly inward velocity leaves every acceleration feasible. -/
theorem secondOrderTangentSet_soc_inward {x d : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : 0 < ⟪socReflect x, d⟫) : secondOrderTangentSet K x d = univ := by
  have ht := (mem_posTangentConeAt_soc_boundary hx hp d).mpr hd.le
  rw [socReflect_inner_radial hx, mul_pos_iff_of_pos_left hp, sub_pos] at hd
  ext p
  rw [mem_secondOrderTangentSet_soc_iff ((mem_secondOrderCone x).mpr hx.ge) ht,
    socProjectionSecondDirectionalDeriv_of_boundary_inward hx (hx ▸ hp) hd]
  simp

/-- For a tangential velocity the scalar acceleration must dominate the radial one. -/
theorem mem_secondOrderTangentSet_soc_boundary_radial {x d : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    p ∈ secondOrderTangentSet K x d ↔ radialSecond x.snd d.snd p.snd ≤ p.fst := by
  have ht := (mem_posTangentConeAt_soc_boundary hx hp d).mpr hd.ge
  rw [mem_secondOrderTangentSet_soc_iff ((mem_secondOrderCone x).mpr hx.ge) ht,
    socProjectionSecondDirectionalDeriv_of_boundary_tangent hx (hx ▸ hp)
      (radialFirst_eq_of_tangent hx hp hd),
    add_eq_left, smul_eq_zero, or_iff_left (socFrameMin_ne_zero _), max_eq_right_iff, sub_nonpos]

/-- Curvature translates the tangent half-space by the squared transverse speed. -/
theorem mem_secondOrderTangentSet_soc_boundary {x d : V} (hx : x.fst = ‖x.snd‖)
    (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    p ∈ secondOrderTangentSet K x d ↔ ‖d.snd‖ ^ 2 - d.fst ^ 2 ≤ ⟪socReflect x, p⟫ := by
  rw [mem_secondOrderTangentSet_soc_boundary_radial hx hp hd, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_left hp, soc_curvature hx hp hd, sub_nonneg]

/-- Equality in the curvature inequality describes the frontier. -/
theorem mem_frontier_secondOrderTangentSet_soc_boundary {x d : V} (hx : x.fst = ‖x.snd‖)
    (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    p ∈ frontier (secondOrderTangentSet K x d) ↔ ‖d.snd‖ ^ 2 - d.fst ^ 2 = ⟪socReflect x, p⟫ := by
  have h : secondOrderTangentSet K x d = {v : V | ‖d.snd‖ ^ 2 - d.fst ^ 2 ≤ ⟪socReflect x, v⟫} :=
    Set.ext (mem_secondOrderTangentSet_soc_boundary hx hp hd)
  rw [h, mem_frontier_socReflect_halfSpace hp]

/-- On the frontier the scalar and radial accelerations agree. -/
theorem mem_frontier_secondOrderTangentSet_soc_boundary_radial {x d : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    p ∈ frontier (secondOrderTangentSet K x d) ↔ radialSecond x.snd d.snd p.snd = p.fst := by
  rw [mem_frontier_secondOrderTangentSet_soc_boundary hx hp hd, eq_comm, ← sub_eq_zero,
    ← soc_curvature hx hp hd, mul_eq_zero_iff_left hp.ne', sub_eq_zero, eq_comm]

/-! ### The negative cone -/

theorem secondOrderTangentSet_neg_soc_interior {x : V} (hx : x.fst < -‖x.snd‖) (d : V) :
    secondOrderTangentSet (-K) x d = univ := by
  have h := (soc_neg_interior_iff x).mpr hx
  rw [secondOrderTangentSet_neg, secondOrderTangentSet_soc_interior h, neg_univ]

theorem secondOrderTangentSet_neg_soc_zero {d : V} (hd : d ∈ -K) :
    secondOrderTangentSet (-K) 0 d = posTangentConeAt (-K) d := by
  rw [secondOrderTangentSet_neg, neg_zero, secondOrderTangentSet_soc_zero (mem_neg.mp hd),
    posTangentConeAt_neg]

theorem secondOrderTangentSet_neg_soc_inward {x d : V} (hx : x.fst = -‖x.snd‖)
    (hp : x.fst < 0) (hd : 0 < ⟪socReflect x, d⟫) :
    secondOrderTangentSet (-K) x d = univ := by
  have ht : 0 < ⟪socReflect (-x), -d⟫ := by rwa [socReflect_neg, inner_neg_neg]
  rw [secondOrderTangentSet_neg,
    secondOrderTangentSet_soc_inward ((soc_neg_boundary_iff x).mpr hx) (neg_pos.mpr hp) ht,
    neg_univ]

theorem mem_secondOrderTangentSet_neg_soc_boundary {x d : V} (hx : x.fst = -‖x.snd‖)
    (hp : x.fst < 0) (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    p ∈ secondOrderTangentSet (-K) x d ↔ ‖d.snd‖ ^ 2 - d.fst ^ 2 ≤ ⟪socReflect x, p⟫ := by
  have ht : ⟪socReflect (-x), -d⟫ = 0 := by rwa [socReflect_neg, inner_neg_neg]
  rw [secondOrderTangentSet_neg, mem_neg,
    mem_secondOrderTangentSet_soc_boundary ((soc_neg_boundary_iff x).mpr hx) (neg_pos.mpr hp) ht,
    WithLp.neg_snd, norm_neg, WithLp.neg_fst, neg_sq, socReflect_neg, inner_neg_neg]

theorem mem_frontier_secondOrderTangentSet_neg_soc_boundary {x d : V} (hx : x.fst = -‖x.snd‖)
    (hp : x.fst < 0) (hd : ⟪socReflect x, d⟫ = 0) (p : V) :
    p ∈ frontier (secondOrderTangentSet (-K) x d) ↔
      ‖d.snd‖ ^ 2 - d.fst ^ 2 = ⟪socReflect x, p⟫ := by
  have ht : ⟪socReflect (-x), -d⟫ = 0 := by rwa [socReflect_neg, inner_neg_neg]
  rw [secondOrderTangentSet_neg, frontier_neg_set, mem_neg,
    mem_frontier_secondOrderTangentSet_soc_boundary ((soc_neg_boundary_iff x).mpr hx)
      (neg_pos.mpr hp) ht,
    WithLp.neg_snd, norm_neg, WithLp.neg_fst, neg_sq, socReflect_neg, inner_neg_neg]

end Optimlib
