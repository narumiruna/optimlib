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

/-- The nearest point of a nonempty closed convex set is unique. -/
theorem existsUnique_norm_eq_iInf_of_closed_convex {S : Set H} (hne : S.Nonempty)
    (hcl : IsClosed S) (hc : Convex ℝ S) (z : H) :
    ∃! p : H, p ∈ S ∧ ‖z - p‖ = ⨅ w : S, ‖z - (w : H)‖ := by
  obtain ⟨p, hp, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hc z
  refine ⟨p, ⟨hp, hpmin⟩, ?_⟩
  rintro q ⟨hq, hqmin⟩
  have hpq := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hpmin q hq
  have hqp := (norm_eq_iInf_iff_real_inner_le_zero hc hq).mp hqmin p hp
  rw [← neg_sub q p, inner_neg_right, neg_nonpos] at hqp
  have h := sub_nonpos.mpr (hpq.trans hqp)
  rwa [← inner_sub_left, sub_sub_sub_cancel_left, real_inner_self_nonpos, sub_eq_zero] at h

variable (K : ProperCone ℝ H)

/-- A closed convex cone in a real Hilbert space has a unique nearest point to `z`. -/
theorem existsUnique_coneProjection (z : H) :
    ∃! p : H, p ∈ K ∧ ‖z - p‖ = ⨅ w : K, ‖z - (w : H)‖ :=
  existsUnique_norm_eq_iInf_of_closed_convex K.nonempty K.isClosed K.convex z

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

/-- The metric projection is firmly nonexpansive. -/
theorem coneProjection_norm_sub_sq_le_inner (x y : H) :
    ‖coneProjection K x - coneProjection K y‖ ^ 2 ≤
      ⟪x - y, coneProjection K x - coneProjection K y⟫ := by
  obtain ⟨hx, h⟩ := (coneProjection_eq_iff_inner_le_zero K x _).mp rfl
  obtain ⟨hy, h'⟩ := (coneProjection_eq_iff_inner_le_zero K y _).mp rfl
  specialize h _ hy
  rw [← neg_sub (coneProjection K x) (coneProjection K y), inner_neg_right, neg_nonpos] at h
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
  rw [inner_sub_left] at h
  specialize h' _ hx
  rw [inner_sub_left] at h'
  linarith

/-- Projecting onto a closed convex cone cannot increase distances. -/
theorem lipschitzWith_coneProjection : LipschitzWith 1 (coneProjection K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  by_cases h : coneProjection K x = coneProjection K y
  · simp [h]
  have hle := (coneProjection_norm_sub_sq_le_inner K x y).trans (real_inner_le_norm _ _)
  rw [pow_two] at hle
  exact le_of_mul_le_mul_right hle (norm_sub_pos_iff.mpr h)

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

open Filter Topology in
/-- Nonexpansiveness controls perturbations in a scaled difference quotient. Both
first-order steps and parabolic accelerations use the same estimate. -/
theorem tendsto_coneProjection_scaled {s : ℝ → ℝ} {u v : ℝ → H} {d p : H}
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t ≠ 0)
    (h : Tendsto (fun t => (s t)⁻¹ • (coneProjection K (u t + s t • d) - v t))
      (𝓝[>] 0) (𝓝 p)) :
    Tendsto (fun a : ℝ × H => (s a.1)⁻¹ • (coneProjection K (u a.1 + s a.1 • a.2) - v a.1))
      (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 p) := by
  apply (h.comp tendsto_fst).congr_dist
  have hd : Tendsto (fun a : ℝ × H => dist d a.2) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := d)).dist
      (tendsto_snd : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 d))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [tendsto_fst.eventually hs] with a ha
  simp only [Function.comp_apply, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ha)]
  have hle := (lipschitzWith_coneProjection K).dist_le_mul
    (u a.1 + s a.1 • d) (u a.1 + s a.1 • a.2)
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul] using hle

end Optimlib
