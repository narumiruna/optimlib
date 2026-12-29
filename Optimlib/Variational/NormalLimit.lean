/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.LocallyClosed
public import Optimlib.Variational.Coderivative

/-!
# Localization and limits of normals

Closing the graph of the regular normal cone gives the limiting normals only over feasible
points. Local closedness recovers feasibility at the limit and gives a compact truncation in a
proper metric space. Truncation does not change normals inside the ball.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

/-- A locally closed set has a compact closed-ball truncation in a proper space. -/
theorem exists_isCompact_inter_closedBall {E : Type*} [MetricSpace E] [ProperSpace E]
    {S : Set E} {x : E} (h : IsLocallyClosedAt S x) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (S ∩ Metric.closedBall x r) := by
  obtain ⟨r, hr, he⟩ :=
    (isLocallyClosedAt_iff_exists_eq_inter_closure_of_hasBasis Metric.nhds_basis_closedBall).mp h
  refine ⟨r, hr, ?_⟩
  rw [Set.inter_comm, he]
  exact (isCompact_closedBall _ _).inter_right isClosed_closure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S T : Set H} {x y v : H} {r : ℝ}

/-- Regular normals are invariant under nonnegative scaling. -/
theorem smul_mem_regularNormalConeAt (hr : 0 ≤ r) (hv : v ∈ regularNormalConeAt S x) :
    r • v ∈ regularNormalConeAt S x := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_smul]
    exact zero_mem_regularNormalConeAt_iff.mpr hv.1
  refine ⟨hv.1, fun ε hε => ?_⟩
  filter_upwards [hv.2 (ε / r) (div_pos hε h)] with y hy
  rw [real_inner_smul_left]
  simpa only [← mul_assoc, mul_div_cancel₀ ε h.ne'] using mul_le_mul_of_nonneg_left hy hr

/-- Limiting normals are invariant under nonnegative scaling. -/
theorem smul_mem_limitingNormalConeAt (hr : 0 ≤ r) (hv : v ∈ limitingNormalConeAt S x) :
    r • v ∈ limitingNormalConeAt S x := by
  obtain ⟨hx, z, w, hz, hw, h⟩ := hv
  exact ⟨hx, z, _, hz, hw.const_smul r, fun n => smul_mem_regularNormalConeAt hr (h n)⟩

/-- A limiting normal is a limit of regular normals with a feasible limiting base point. -/
theorem mem_limitingNormalConeAt_iff_mem_closure : v ∈ limitingNormalConeAt S x ↔
    x ∈ S ∧ WithLp.toLp 2 (x, v) ∈ closure (setValuedGraph (regularNormalConeAt S)) := by
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨hx, z, w, hz, hw, h⟩
    exact ⟨hx, fun n => WithLp.toLp 2 (z n, w n), h,
      ((WithLp.prod_continuous_toLp 2 H H).tendsto _).comp (hz.prodMk_nhds hw)⟩
  · rintro ⟨hx, p, hp, ht⟩
    exact ⟨hx, fun n => (p n).fst, fun n => (p n).snd,
      ((WithLp.continuous_fst 2 H H).tendsto _).comp ht,
      ((WithLp.continuous_snd 2 H H).tendsto _).comp ht, hp⟩

/-- The graph closure must be restricted to the original set of base points. -/
theorem setValuedGraph_limitingNormalConeAt (S : Set H) :
    setValuedGraph (limitingNormalConeAt S) =
      {p : WithLp 2 (H × H) | p.fst ∈ S} ∩ closure (setValuedGraph (regularNormalConeAt S)) := by
  ext p
  exact mem_limitingNormalConeAt_iff_mem_closure

variable {ι : Type*} {l : Filter ι} [l.NeBot] {z w : ι → H}

/-- Limits of limiting normals are limiting normals when the limit point is feasible. -/
theorem mem_limitingNormalConeAt_of_tendsto (hx : x ∈ S) (hz : Tendsto z l (𝓝 x))
    (hw : Tendsto w l (𝓝 v)) (h : ∀ᶠ i in l, w i ∈ limitingNormalConeAt S (z i)) :
    v ∈ limitingNormalConeAt S x := by
  refine mem_limitingNormalConeAt_iff_mem_closure.mpr ⟨hx, isClosed_closure.mem_of_tendsto
    (((WithLp.prod_continuous_toLp 2 H H).tendsto _).comp (hz.prodMk_nhds hw)) ?_⟩
  exact h.mono fun _ hi => (mem_limitingNormalConeAt_iff_mem_closure.mp hi).2

/-- Local closedness suffices for closedness of the normal graph at the limiting base point. -/
theorem mem_limitingNormalConeAt_of_isLocallyClosedAt (hc : IsLocallyClosedAt S x)
    (hz : Tendsto z l (𝓝 x)) (hw : Tendsto w l (𝓝 v))
    (h : ∀ᶠ i in l, w i ∈ limitingNormalConeAt S (z i)) : v ∈ limitingNormalConeAt S x := by
  obtain ⟨U, hU, hs⟩ := isLocallyClosedAt_iff_exists_inter_closure_subset.mp hc
  exact mem_limitingNormalConeAt_of_tendsto
    (hs ⟨mem_of_mem_nhds hU, mem_closure_of_tendsto hz (h.mono fun _ hi => hi.1)⟩) hz hw h

/-- Only the germ of a set at the base point matters for regular normals. -/
theorem regularNormalConeAt_congr (h : S =ᶠ[𝓝 x] T) :
    regularNormalConeAt S x = regularNormalConeAt T x := by
  ext v
  rw [mem_regularNormalConeAt_iff, mem_regularNormalConeAt_iff, h.mem_iff.self_of_nhds,
    nhdsWithin_eq_iff_eventuallyEqSet.mpr h]

private theorem limitingNormalConeAt_subset_of_eventuallyEq (h : S =ᶠ[𝓝 x] T) :
    limitingNormalConeAt S x ⊆ limitingNormalConeAt T x := by
  rintro v ⟨hx, z, w, hz, hw, hwS⟩
  refine mem_limitingNormalConeAt_of_tendsto (h.mem_iff.self_of_nhds.mp hx) hz hw ?_
  filter_upwards [hz.eventually (eventually_eventually_nhds.mpr h.mem_iff)] with n hn
  apply regularNormalConeAt_subset_limitingNormalConeAt
  rw [← regularNormalConeAt_congr (eventuallyEqSet_iff.mpr hn)]
  exact hwS n

/-- Only the germ of a set at the base point matters for limiting normals. -/
theorem limitingNormalConeAt_congr (h : S =ᶠ[𝓝 x] T) :
    limitingNormalConeAt S x = limitingNormalConeAt T x :=
  Set.Subset.antisymm (limitingNormalConeAt_subset_of_eventuallyEq h)
    (limitingNormalConeAt_subset_of_eventuallyEq h.symm)

private theorem inter_closedBall_eventuallyEq {E : Type*} [MetricSpace E] {x y : E}
    (S : Set E) (hy : y ∈ Metric.ball x r) :
    S ∩ Metric.closedBall x r =ᶠ[𝓝 y] S := by
  rw [eventuallyEqSet_iff]
  filter_upwards [Metric.closedBall_mem_nhds_of_mem hy] with z hz
  exact and_iff_left hz

/-- Cutting off the set does not change regular normals inside the ball. -/
theorem regularNormalConeAt_inter_closedBall (S : Set H) (hy : y ∈ Metric.ball x r) :
    regularNormalConeAt (S ∩ Metric.closedBall x r) y = regularNormalConeAt S y :=
  regularNormalConeAt_congr (inter_closedBall_eventuallyEq S hy)

/-- Cutting off the set does not change limiting normals inside the ball. -/
theorem limitingNormalConeAt_inter_closedBall (S : Set H) (hy : y ∈ Metric.ball x r) :
    limitingNormalConeAt (S ∩ Metric.closedBall x r) y = limitingNormalConeAt S y :=
  limitingNormalConeAt_congr (inter_closedBall_eventuallyEq S hy)

end Optimlib
