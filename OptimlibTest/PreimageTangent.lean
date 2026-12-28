/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples

section PreimageTangent

local notation "R" => Set.Ici (0 : ℝ)

private theorem ray_id_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (0 : ℝ), ∀ b ∈ R, ∃ u : ℝ,
      id u ∈ R ∧ ‖u - a‖ ≤ C * ‖id a - b‖ := by
  refine ⟨1, one_pos, .of_forall fun a b hb => ⟨b, hb, ?_⟩⟩
  rw [one_mul, id_eq, norm_sub_rev]

/-- A positive step into the ray lifts through the identity map. -/
theorem ray_id_tangent : 1 ∈ posTangentConeAt (id ⁻¹' R) 0 := by
  apply mem_posTangentConeAt_preimage_of_bound Set.self_mem_Ici contDiffAt_id ray_id_bound
  rw [fderiv_id, ContinuousLinearMap.id_apply]
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  refine mem_posTangentConeAt_of_tendsto ht tendsto_const_nhds ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i (hi : 0 < t i)
  simpa using hi.le

/-- At zero velocity, positive acceleration into the ray still lifts. -/
theorem ray_id_secondOrder : 1 ∈ secondOrderTangentSet (id ⁻¹' R) 0 0 := by
  apply mem_secondOrderTangentSet_preimage_of_bound Set.self_mem_Ici contDiffAt_id ray_id_bound
  rw [map_zero, map_zero, add_zero, fderiv_id, ContinuousLinearMap.id_apply]
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  refine ⟨t, ht, fun _ => 1, tendsto_const_nhds, .of_forall fun i => ?_⟩
  simp
  positivity

private theorem ray_id_min : IsLocalMinOn id R 0 :=
  IsMinOn.isLocalMinOn fun _ hy => hy

/-- The local minimum of the identity forces every feasible acceleration at rest
to be nonnegative. -/
theorem ray_secondOrder_nonneg {p : ℝ} (hp : p ∈ secondOrderTangentSet R 0 0) : 0 ≤ p := by
  have h := isLocalMinOn_secondOrder_nonneg ray_id_min contDiffAt_id (map_zero _) hp
  rwa [map_zero, add_zero, fderiv_id, ContinuousLinearMap.id_apply] at h

/-- Without criticality, a negative acceleration can be feasible at a minimum. -/
theorem ray_noncritical_acceleration :
    IsLocalMinOn id R 0 ∧ -1 ∈ secondOrderTangentSet R 0 1 ∧
      fderiv ℝ id (0 : ℝ) (-1) + directionalSecond id (0 : ℝ) 1 < 0 := by
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  refine ⟨ray_id_min, ⟨t, ht, fun _ => -1, tendsto_const_nhds, ?_⟩, ?_⟩
  · filter_upwards [hpos, ht₀.eventually_lt_const (by norm_num : (0 : ℝ) < 2)]
      with i (hi : 0 < t i) hlt
    simp only [Set.mem_Ici, smul_eq_mul, mul_one, zero_add, mul_neg]
    nlinarith
  · have he : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ :=
      funext fun _ => fderiv_id
    rw [directionalSecond_apply, he, fderiv_fun_const]
    norm_num

local notation "Q" => (fun z : ℝ => z ^ 2)
local notation "Z" => ({0} : Set ℝ)

private theorem square_zero_derivative : fderiv ℝ Q 0 = 0 := by
  simpa using ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 2).fderiv

/-- The derivative of the square vanishes at zero, but its zero level is isolated.
Thus linearized tangency alone does not give a lift. -/
theorem square_firstOrder_lift_fails :
    fderiv ℝ Q 0 1 ∈ posTangentConeAt Z (Q 0) ∧ 1 ∉ posTangentConeAt (Q ⁻¹' Z) 0 := by
  constructor
  · rw [square_zero_derivative, show (0 : ℝ →L[ℝ] ℝ) 1 = 0 from rfl]
    exact zero_mem_tangentConeAt (subset_closure (by simp))
  · intro hd
    obtain ⟨t, ht, v, hv, h⟩ := (mem_posTangentConeAt_iff_exists_tendsto (by simp)).mp hd
    obtain ⟨i, hi, hvi, hmem⟩ := ((ht.eventually self_mem_nhdsWithin).and
      ((hv.eventually_ne one_ne_zero).and h)).exists
    simp [hi.ne', hvi] at hmem

/-- At zero velocity the same example also obstructs the second-order lift. -/
theorem square_secondOrder_lift_fails :
    fderiv ℝ Q 0 1 + directionalSecond Q 0 0 ∈ secondOrderTangentSet Z (Q 0) (fderiv ℝ Q 0 0) ∧
      1 ∉ secondOrderTangentSet (Q ⁻¹' Z) 0 0 := by
  constructor
  · rw [square_zero_derivative, show (0 : ℝ →L[ℝ] ℝ) 1 = 0 from rfl, map_zero,
      map_zero, add_zero]
    obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    exact ⟨t, ht, fun _ => 0, tendsto_const_nhds, .of_forall fun _ => by simp⟩
  · rintro ⟨t, ht, v, hv, h⟩
    obtain ⟨i, hi, hvi, hmem⟩ := ((ht.eventually self_mem_nhdsWithin).and
      ((hv.eventually_ne one_ne_zero).and h)).exists
    simp [hi.ne', hvi] at hmem

/-- No local feasibility bound can hold for this smooth but degenerate map. -/
theorem square_bound_fails :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (0 : ℝ), ∀ b ∈ Z, ∃ u : ℝ,
      Q u ∈ Z ∧ ‖u - a‖ ≤ C * ‖Q a - b‖ := by
  intro hb
  exact square_firstOrder_lift_fails.2 (mem_posTangentConeAt_preimage_of_bound
    (by simp) (contDiffAt_id.pow 2) hb square_firstOrder_lift_fails.1)

end PreimageTangent

end Optimlib.Examples

#print axioms Optimlib.mem_posTangentConeAt_preimage_of_bound
#print axioms Optimlib.mem_secondOrderTangentSet_preimage_of_bound
#print axioms Optimlib.isLocalMinOn_secondOrder_nonneg
#print axioms Optimlib.Examples.ray_id_tangent
#print axioms Optimlib.Examples.ray_id_secondOrder
#print axioms Optimlib.Examples.ray_secondOrder_nonneg
#print axioms Optimlib.Examples.ray_noncritical_acceleration
#print axioms Optimlib.Examples.square_firstOrder_lift_fails
#print axioms Optimlib.Examples.square_secondOrder_lift_fails
#print axioms Optimlib.Examples.square_bound_fails
