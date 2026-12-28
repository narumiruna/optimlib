/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (K : ProperCone ℝ H)

/-- A closed convex cone in a real Hilbert space has a unique nearest point to `z`. -/
theorem existsUnique_coneProjection (z : H) :
    ∃! p : H, p ∈ K ∧ ‖z - p‖ = ⨅ w : K, ‖z - (w : H)‖ := by
  obtain ⟨p, hp, hpmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex K.nonempty K.isClosed.isComplete K.convex z
  refine ⟨p, ⟨hp, hpmin⟩, ?_⟩
  rintro q ⟨hq, hqmin⟩
  have hpq := (norm_eq_iInf_iff_real_inner_le_zero K.convex hp).mp hpmin q hq
  have hqp := (norm_eq_iInf_iff_real_inner_le_zero K.convex hq).mp hqmin p hp
  rw [← neg_sub q p, inner_neg_right, neg_nonpos] at hqp
  have h := sub_nonpos.mpr (hpq.trans hqp)
  rwa [← inner_sub_left, sub_sub_sub_cancel_left, real_inner_self_nonpos, sub_eq_zero] at h

/-- Metric projection onto `K`, defined by distance minimization. -/
noncomputable def coneProjection (z : H) : H := (existsUnique_coneProjection K z).choose

/-- The projection equals `p` exactly when `p` attains the minimum distance. -/
theorem coneProjection_eq_iff (z p : H) :
    coneProjection K z = p ↔ p ∈ K ∧ ‖z - p‖ = ⨅ w : K, ‖z - (w : H)‖ :=
  (existsUnique_coneProjection K z).choose_eq_iff

/-- Variational characterization of the nearest point in `K`. -/
theorem coneProjection_eq_iff_inner_le_zero (z p : H) :
    coneProjection K z = p ↔ p ∈ K ∧ ∀ w ∈ K, ⟪z - p, w - p⟫ ≤ 0 := by
  rw [coneProjection_eq_iff]
  exact and_congr_right fun hp => norm_eq_iInf_iff_real_inner_le_zero K.convex hp

/-- Projection characterizes complementarity with the positive dual cone, not necessarily `K`. -/
theorem coneProjection_sub_eq_iff (x y : H) :
    coneProjection K (x - y) = x ↔
      x ∈ K ∧ y ∈ ProperCone.innerDual (K : Set H) ∧ ⟪x, y⟫ = 0 := by
  rw [coneProjection_eq_iff_inner_le_zero, sub_sub_cancel_left]
  refine and_congr_right fun hx => ?_
  simp_rw [inner_neg_left, neg_nonpos, real_inner_comm _ y, inner_sub_left, sub_nonneg]
  constructor
  · intro h
    have hxy : ⟪x, y⟫ = 0 := by
      apply le_antisymm
      · simpa using h 0 K.zero_mem
      · simpa [inner_add_left] using h (x + x) (K.add_mem hx hx)
    exact ⟨ProperCone.mem_innerDual.mpr fun _ hw => hxy.ge.trans (h _ hw), hxy⟩
  · rintro ⟨hy, hxy⟩ w hw
    exact hxy.le.trans (ProperCone.mem_innerDual.mp hy hw)

end Optimlib
