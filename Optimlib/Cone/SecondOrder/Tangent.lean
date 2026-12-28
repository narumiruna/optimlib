/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.TangentCriterion

/-!
# Tangent cones of the second-order cone and its negative

At a nonzero boundary point `x` the tangent cone is a half-space with inward
normal `socReflect x`. The same normal determines the translated half-space
that occurs at second order.
-/

@[expose] public section

noncomputable section

open Filter (Tendsto tendsto_id')
open Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)

private theorem exists_sub_socUnit_mem {s : Set V} {x : V} (hx : x ∈ interior s) :
    ∃ t : ℝ, 0 < t ∧ x - t • socUnit E ∈ s := by
  have h : Tendsto (fun t : ℝ => x - t • socUnit E) (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).sub (ht.smul (tendsto_const_nhds (x := socUnit E)))
  exact (eventually_mem_nhdsWithin.and (h.eventually (mem_interior_iff_mem_nhds.mp hx))).exists

/-- Strict inequality defines the open cone, also in dimension one. -/
theorem mem_interior_secondOrderCone (x : V) : x ∈ interior K ↔ ‖x.snd‖ < x.fst := by
  constructor
  · intro hx
    obtain ⟨t, ht, h⟩ := exists_sub_socUnit_mem hx
    replace h := (mem_secondOrderCone _).mp h
    change ‖x.snd - t • (0 : E)‖ ≤ x.fst - t * 1 at h
    rw [smul_zero, sub_zero, mul_one] at h
    exact h.trans_lt (sub_lt_self _ ht)
  · intro hx
    exact interior_maximal (s := K) (fun _ h => (mem_secondOrderCone _).mpr (le_of_lt h))
      (isOpen_lt (WithLp.continuous_snd 2 ℝ E).norm (WithLp.continuous_fst 2 ℝ E)) hx

/-- Equality of the scalar coordinate and the vector norm describes the frontier. -/
theorem mem_frontier_secondOrderCone (x : V) : x ∈ frontier K ↔ x.fst = ‖x.snd‖ := by
  rw [(secondOrderCone E).isClosed.frontier_eq, Set.mem_sdiff, mem_interior_secondOrderCone]
  change x ∈ secondOrderCone E ∧ ¬‖x.snd‖ < x.fst ↔ _
  rw [mem_secondOrderCone]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1, fun h => ⟨h.ge, not_lt.mpr h.le⟩⟩

/-- At the boundary the radius scales the difference between the scalar and radial speeds. -/
theorem socReflect_inner_normalize {x : V} (hx : x.fst = ‖x.snd‖) (d : V) :
    ⟪socReflect x, d⟫ = x.fst * (d.fst - ⟪NormedSpace.normalize x.snd, d.snd⟫) := by
  rw [socReflect_inner, mul_sub, hx, ← real_inner_smul_left, NormedSpace.norm_smul_normalize]

/-- The interior of a translated tangent half-space uses strict inequality. -/
theorem mem_interior_socReflect_halfSpace {x : V} (hp : 0 < x.fst) (c : ℝ) (d : V) :
    d ∈ interior {v : V | c ≤ ⟪socReflect x, v⟫} ↔ c < ⟪socReflect x, d⟫ := by
  constructor
  · intro hd
    obtain ⟨t, ht, h⟩ := exists_sub_socUnit_mem hd
    change c ≤ ⟪socReflect x, d - t • socUnit E⟫ at h
    rw [inner_sub_right, real_inner_smul_right, socReflect_inner x (socUnit E)] at h
    change c ≤ ⟪socReflect x, d⟫ - t * (x.fst * 1 - ⟪x.snd, (0 : E)⟫) at h
    rw [inner_zero_right, sub_zero, mul_one] at h
    exact h.trans_lt (sub_lt_self _ (mul_pos ht hp))
  · have ho : IsOpen {v : V | c < ⟪socReflect x, v⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    intro hd
    exact interior_maximal (s := {v : V | c ≤ ⟪socReflect x, v⟫})
      (fun v h => (show c < ⟪socReflect x, v⟫ from h).le) ho hd

/-- The frontier of a translated tangent half-space is the supporting hyperplane. -/
theorem mem_frontier_socReflect_halfSpace {x : V} (hp : 0 < x.fst) (c : ℝ) (d : V) :
    d ∈ frontier {v : V | c ≤ ⟪socReflect x, v⟫} ↔ c = ⟪socReflect x, d⟫ := by
  have hc : IsClosed {v : V | c ≤ ⟪socReflect x, v⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  rw [hc.frontier_eq, Set.mem_sdiff, mem_interior_socReflect_halfSpace hp, mem_ofPred_eq, not_lt,
    le_antisymm_iff]

/-- The scalar coordinate of the minimum frame element is always `1/2`. -/
theorem socFrameMin_ne_zero (w : E) : socFrameMin w ≠ 0 := by
  intro h
  have h' := congrArg WithLp.fst h
  change (1 / 2 : ℝ) * 1 = 0 at h'
  norm_num at h'

omit [InnerProductSpace ℝ E] in
theorem soc_neg_interior_iff (x : V) :
    ‖(-x).snd‖ < (-x).fst ↔ x.fst < -‖x.snd‖ := by
  rw [WithLp.neg_snd, norm_neg, WithLp.neg_fst, ← lt_neg]

omit [InnerProductSpace ℝ E] in
theorem soc_neg_boundary_iff (x : V) :
    (-x).fst = ‖(-x).snd‖ ↔ x.fst = -‖x.snd‖ := by
  rw [WithLp.neg_snd, norm_neg, WithLp.neg_fst, neg_eq_iff_eq_neg]

/-- The negative cone is the polar cone, not the positive dual. -/
theorem mem_neg_secondOrderCone (x : V) : x ∈ -K ↔ x.fst ≤ -‖x.snd‖ := by
  rw [mem_neg]
  exact (mem_secondOrderCone (-x)).trans (by
    rw [WithLp.neg_snd, norm_neg, WithLp.neg_fst, ← le_neg])

theorem mem_interior_neg_secondOrderCone (x : V) :
    x ∈ interior (-K) ↔ x.fst < -‖x.snd‖ := by
  rw [interior_neg_set, mem_neg, mem_interior_secondOrderCone, soc_neg_interior_iff]

theorem mem_frontier_neg_secondOrderCone (x : V) :
    x ∈ frontier (-K) ↔ x.fst = -‖x.snd‖ := by
  rw [frontier_neg_set, mem_neg, mem_frontier_secondOrderCone, soc_neg_boundary_iff]

variable [CompleteSpace E]

/-- All directions are tangent at an interior point. -/
theorem posTangentConeAt_soc_interior {x : V} (hx : ‖x.snd‖ < x.fst) :
    posTangentConeAt K x = univ := by
  ext d
  rw [mem_posTangentConeAt_soc_iff ((mem_secondOrderCone x).mpr hx.le),
    socProjectionDirectionalDeriv, ite_eq_left hx]
  simp

/-- The tangent cone at the vertex is the cone itself. -/
theorem posTangentConeAt_soc_zero : posTangentConeAt K 0 = K := by
  ext d
  rw [mem_posTangentConeAt_soc_iff (secondOrderCone E).zero_mem]
  have h0 : socProjectionDirectionalDeriv 0 d = socPosPart d := by
    simp [socProjectionDirectionalDeriv]
  rw [h0]
  exact ⟨fun h => h ▸ socPosPart_mem d, fun h => socPosPart_of_mem h⟩

/-- At a nonzero boundary point, the tangent cone is the inward half-space. -/
theorem mem_posTangentConeAt_soc_boundary {x : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (d : V) : d ∈ posTangentConeAt K x ↔ 0 ≤ ⟪socReflect x, d⟫ := by
  have hr : 0 < ‖x.snd‖ := hx ▸ hp
  rw [mem_posTangentConeAt_soc_iff ((mem_secondOrderCone x).mpr hx.ge),
    socReflect_inner_normalize hx, mul_nonneg_iff_of_pos_left hp, sub_nonneg]
  have hn : -‖x.snd‖ ≤ x.fst := (neg_nonpos.mpr hr.le).trans hp.le
  rw [socProjectionDirectionalDeriv, ite_eq_right (not_lt.mpr hx.le), ite_eq_right (not_lt.mpr hn),
    ite_eq_right hr.ne', ite_eq_left hx, add_eq_left, smul_eq_zero,
    or_iff_left (socFrameMin_ne_zero _), max_eq_right_iff, sub_nonpos]

theorem posTangentConeAt_soc_boundary {x : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) :
    posTangentConeAt K x = {d : V | 0 ≤ ⟪socReflect x, d⟫} :=
  Set.ext (mem_posTangentConeAt_soc_boundary hx hp)

/-- The strict inward directions are the interior of the tangent cone. -/
theorem mem_interior_posTangentConeAt_soc_boundary {x : V} (hx : x.fst = ‖x.snd‖)
    (hp : 0 < x.fst) (d : V) :
    d ∈ interior (posTangentConeAt K x) ↔ 0 < ⟪socReflect x, d⟫ := by
  rw [posTangentConeAt_soc_boundary hx hp]
  exact mem_interior_socReflect_halfSpace hp 0 d

/-- Directions on the tangent plane have zero reflected inner product. -/
theorem mem_frontier_posTangentConeAt_soc_boundary {x : V} (hx : x.fst = ‖x.snd‖)
    (hp : 0 < x.fst) (d : V) :
    d ∈ frontier (posTangentConeAt K x) ↔ ⟪socReflect x, d⟫ = 0 := by
  rw [posTangentConeAt_soc_boundary hx hp]
  exact (mem_frontier_socReflect_halfSpace hp 0 d).trans eq_comm

/-! ### The negative cone -/

theorem posTangentConeAt_neg_soc_interior {x : V} (hx : x.fst < -‖x.snd‖) :
    posTangentConeAt (-K) x = univ := by
  have h := (soc_neg_interior_iff x).mpr hx
  rw [posTangentConeAt_neg, posTangentConeAt_soc_interior h, neg_univ]

theorem posTangentConeAt_neg_soc_zero : posTangentConeAt (-K) 0 = -K := by
  rw [posTangentConeAt_neg, neg_zero, posTangentConeAt_soc_zero]

theorem mem_posTangentConeAt_neg_soc_boundary {x : V}
    (hx : x.fst = -‖x.snd‖) (hp : x.fst < 0) (d : V) :
    d ∈ posTangentConeAt (-K) x ↔ 0 ≤ ⟪socReflect x, d⟫ := by
  rw [posTangentConeAt_neg, mem_neg,
    mem_posTangentConeAt_soc_boundary ((soc_neg_boundary_iff x).mpr hx) (neg_pos.mpr hp),
    socReflect_neg, inner_neg_neg]

theorem mem_interior_posTangentConeAt_neg_soc_boundary {x : V}
    (hx : x.fst = -‖x.snd‖) (hp : x.fst < 0) (d : V) :
    d ∈ interior (posTangentConeAt (-K) x) ↔ 0 < ⟪socReflect x, d⟫ := by
  rw [posTangentConeAt_neg, interior_neg_set, mem_neg,
    mem_interior_posTangentConeAt_soc_boundary ((soc_neg_boundary_iff x).mpr hx) (neg_pos.mpr hp),
    socReflect_neg, inner_neg_neg]

theorem mem_frontier_posTangentConeAt_neg_soc_boundary {x : V}
    (hx : x.fst = -‖x.snd‖) (hp : x.fst < 0) (d : V) :
    d ∈ frontier (posTangentConeAt (-K) x) ↔ ⟪socReflect x, d⟫ = 0 := by
  rw [posTangentConeAt_neg, frontier_neg_set, mem_neg,
    mem_frontier_posTangentConeAt_soc_boundary ((soc_neg_boundary_iff x).mpr hx) (neg_pos.mpr hp),
    socReflect_neg, inner_neg_neg]

end Optimlib
