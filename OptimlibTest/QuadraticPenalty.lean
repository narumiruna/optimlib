/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Exact scalar penalties: finite weights, divergence and tied solves -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib.Examples.QuadraticPenalty

local notation "cost" => halfSquaredDist (1 : ℝ)

/-- For `(x - 1)² / 2` with constraint `x = 0`, the subproblem is identity Tikhonov. -/
theorem scalar_minimizers {ρ : ℝ} (hρ : 0 < ρ) :
    minimizers (quadraticPenalty cost id ρ) univ = {1 / (1 + ρ)} := by
  change minimizers (tikhonov (ContinuousLinearMap.id ℝ ℝ) 1 ρ) univ = _
  rw [minimizers_tikhonov_id _ hρ.le, smul_eq_mul, mul_one, one_div]

/-- No finite positive weight attains feasibility, even with a unique subproblem solution. -/
theorem finite_weight_infeasible {ρ : ℝ} (hρ : 0 < ρ) :
    IsMinOn (quadraticPenalty cost id ρ) univ (1 / (1 + ρ)) ∧
      ∀ x, IsMinOn (quadraticPenalty cost id ρ) univ x → x ≠ 0 := by
  have hm : 1 / (1 + ρ) ∈ minimizers (quadraticPenalty cost id ρ) univ := by
    rw [scalar_minimizers hρ]
    exact mem_singleton_self _
  refine ⟨hm.2, fun x hx => ?_⟩
  have he : x ∈ minimizers (quadraticPenalty cost id ρ) univ := ⟨mem_univ _, hx⟩
  rw [scalar_minimizers hρ, mem_singleton_iff] at he
  rw [he]
  positivity

/-- For `ρₙ = n + 1`, the residual bound gives convergence. Apply the cluster theorem
on the even subsequence to recover constrained optimality. -/
theorem diverging_weights :
    let w (n : ℕ) := (n : ℝ) + 1
    let x (n : ℕ) := 1 / (1 + w n)
    (∀ n, x n ≠ 0 ∧ ‖x n‖ ^ 2 ≤ 1 / w n) ∧ Antitone (fun n => ‖x n‖) ∧
      Tendsto x atTop (𝓝 0) ∧ (0 : ℝ) ∈ minimizers cost {y | y = 0} := by
  intro w x
  have hw (n : ℕ) : 0 < w n := by unfold w; positivity
  have hi : StrictMono w := fun _ _ h => add_lt_add_left (Nat.cast_lt.mpr h) _
  have ht : Tendsto w atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx (n : ℕ) : IsMinOn (quadraticPenalty cost id (w n)) univ (x n) :=
    (finite_weight_infeasible (hw n)).1
  have hb (y : ℝ) : 0 ≤ cost y := by unfold halfSquaredDist; positivity
  have hz : id (0 : ℝ) = 0 := rfl
  have hlim : Tendsto x atTop (𝓝 0) := penalty_residual_tendsto (h := id) hb hz hw ht hx
  refine ⟨fun n => ⟨(finite_weight_infeasible (hw n)).2 _ (hx n), ?_⟩,
    penalty_violation_antitone (h := id) hi hx, hlim, ?_⟩
  · simpa [halfSquaredDist] using penalty_violation_sq_le hb hz (hw n) (hx n)
  · have hφ : StrictMono (fun n : ℕ => 2 * n) := fun _ _ h => mul_lt_mul_of_pos_left h two_pos
    exact penalty_cluster_minimizer (by unfold halfSquaredDist; fun_prop) continuous_id
      hb hz hw ht hx hφ (hlim.comp hφ.tendsto_atTop)

/-- Strict increase without divergence is not enough: weights approaching one
produce an infeasible cluster point at `1/2`. -/
theorem bounded_weights_failure :
    let w (n : ℕ) := 1 - 1 / ((n : ℝ) + 2)
    let x (n : ℕ) := 1 / (1 + w n)
    StrictMono w ∧ Tendsto w atTop (𝓝 1) ∧
      (∀ n, 0 < w n ∧ IsMinOn (quadraticPenalty cost id (w n)) univ (x n)) ∧
      Tendsto x atTop (𝓝 (1 / 2)) ∧ (1 / 2 : ℝ) ∉ minimizers cost {y | y = 0} := by
  intro w x
  have hi : StrictMono w := by
    intro i j hij
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (Nat.cast_lt.mpr hij) _)) _
  have hw (n : ℕ) : 0 < w n := lt_of_lt_of_le (by norm_num [w] : 0 < w 0)
    (hi.monotone (Nat.zero_le n))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hw' : Tendsto w atTop (𝓝 1) := by
    simpa only [sub_zero] using (ht.const_div_atTop 1).const_sub 1
  refine ⟨hi, hw', fun n => ⟨hw n, (finite_weight_infeasible (hw n)).1⟩, ?_, ?_⟩
  · have hx := (tendsto_const_nhds (x := (1 : ℝ))).div (hw'.const_add 1) (by norm_num)
    norm_num at hx
    exact hx
  · exact fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) h.1

/-- At equal weights, two different global minimizers can have increasing violation. -/
theorem tied_weights_failure :
    let f (x : ℝ) := max 0 (1 - x ^ 2) / 2
    IsMinOn (quadraticPenalty f id 1) univ 0 ∧ IsMinOn (quadraticPenalty f id 1) univ 1 ∧
      ‖(0 : ℝ)‖ < ‖(1 : ℝ)‖ := by
  intro f
  have hb (x : ℝ) : 1 / 2 ≤ quadraticPenalty f id 1 x := by
    simp only [quadraticPenalty, f, id_eq, Real.norm_eq_abs, sq_abs]
    linarith only [le_max_right (0 : ℝ) (1 - x ^ 2)]
  refine ⟨isMinOn_univ_iff.mpr fun x => ?_, isMinOn_univ_iff.mpr fun x => ?_, by norm_num⟩
  · exact le_trans (by norm_num [quadraticPenalty, f]) (hb x)
  · exact le_trans (by norm_num [quadraticPenalty, f]) (hb x)

end Optimlib.Examples.QuadraticPenalty

#print axioms Optimlib.quadraticPenalty
#print axioms Optimlib.penalty_violation_le
#print axioms Optimlib.quadraticPenalty_le_of_feasible
#print axioms Optimlib.penalty_violation_sq_le
#print axioms Optimlib.penalty_violation_antitone
#print axioms Optimlib.penalty_residual_tendsto
#print axioms Optimlib.penalty_cluster_minimizer
#print axioms Optimlib.Examples.QuadraticPenalty.scalar_minimizers
#print axioms Optimlib.Examples.QuadraticPenalty.finite_weight_infeasible
#print axioms Optimlib.Examples.QuadraticPenalty.diverging_weights
#print axioms Optimlib.Examples.QuadraticPenalty.bounded_weights_failure
#print axioms Optimlib.Examples.QuadraticPenalty.tied_weights_failure
