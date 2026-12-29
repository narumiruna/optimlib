import Optimlib

set_option autoImplicit false

open Metric Set Optimlib.AdaptiveRestart
open scoped NNReal

namespace Optimlib.Examples.AdaptiveRestart

local notation "Q" => (fun x : ℝ => x ^ 2)
local notation "Z" => (fun _ : ℝ => (0 : EReal))
local notation "S" => (initial Q Z (1 / 6) 1 1)
local notation "U" => (run Q Z (1 / 6) 1 1)

private theorem grad (x : ℝ) : HasGradientAt Q (2 * x) x := by
  apply HasDerivAt.hasGradientAt'
  simpa using (hasDerivAt_id' x).fun_pow 2

private theorem grad_lipschitz : LipschitzWith 2 (gradient Q) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rw [(grad x).gradient, (grad y).gradient, ← mul_sub, norm_mul]
  norm_num

private theorem mapping (x : ℝ) : gradientMapping Q Z (1 / 6) x = 2 * x := by
  rw [gradientMapping_zero (by norm_num), (grad x).gradient]

private theorem first (x : ℝ) : acceleratedProximalGradient Q Z (1 / 6) x 1 = 2 / 3 * x := by
  change acceleratedProximalGradient Q Z (1 / 6) x (0 + 1) = _
  rw [acceleratedProximalGradient_succ_of_zero Q (by norm_num),
    acceleratedExtrapolate_zero, acceleratedProximalGradient_zero, (grad x).gradient, smul_eq_mul]
  ring

private theorem second (x : ℝ) : acceleratedProximalGradient Q Z (1 / 6) x 2 = 4 / 9 * x := by
  change acceleratedProximalGradient Q Z (1 / 6) x (1 + 1) = _
  rw [acceleratedProximalGradient_succ_of_zero Q (by norm_num),
    (grad _).gradient, acceleratedExtrapolate, first]
  norm_num
  ring

theorem reject_despite_decrease :
    (S).trial.point = 2 / 3 ∧ compositeValue Q Z (S).trial.point < compositeValue Q Z (S).point ∧
      (S).residual / 2 < (S).trial.residual ∧ ¬accepts S (S).trial ∧ U 1 = (S).reject := by
  have hr : (S).residual / 2 < (S).trial.residual := by
    norm_num [State.trial, initial, first, mapping, Real.norm_eq_abs]
  have ha : ¬accepts S (S).trial := fun h => hr.not_ge h.2
  refine ⟨?_, ?_, hr, ha, ?_⟩
  · norm_num [State.trial, initial, first]
  · norm_num [State.trial, initial, first, compositeValue]
  · change step S = (S).reject
    exact step_of_reject (by norm_num [initial, mapping]) ha

theorem retry_accepted :
    (U 1).point = 1 ∧ (U 1).length = 2 ∧ accepts (U 1) (U 1).trial ∧
      U 2 = (S).reject.trial ∧ (U 2).point = 4 / 9 ∧ (U 2).length = 2 ∧
      (U 2).rejected = 1 ∧ (U 2).accepted = 1 ∧ (U 2).iterations = 3 ∧
      (U 2).evaluations = 3 ∧ (U 2).work = 6 := by
  have he := reject_despite_decrease.2.2.2.2
  have ha : accepts (S).reject (S).reject.trial := by
    norm_num [accepts, State.trial, State.reject, initial, second, mapping,
      compositeObjective, Real.norm_eq_abs]
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    norm_num
  have h2 : U 2 = (S).reject.trial := by
    rw [run_succ 1, he]
    exact step_of_accepts (by norm_num [State.reject, initial, mapping]) ha
  rw [he, h2]
  refine ⟨rfl, rfl, ha, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  norm_num [State.trial, State.reject, initial, second]

theorem zero_stops (n : ℕ) :
    run Q Z (1 / 6) 0 1 n = initial Q Z (1 / 6) 0 1 ∧ (run Q Z (1 / 6) 0 1 n).work = 1 := by
  suffices h : run Q Z (1 / 6) 0 1 n = initial Q Z (1 / 6) 0 1 from ⟨h, by rw [h]; rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih]
    exact step_of_zero (by norm_num [initial, mapping])

private theorem min_zero : 0 ∈ minimizers (compositeValue Q Z) (effectiveDomain Z) := by
  refine ⟨EReal.zero_ne_top, isMinOn_iff.mpr fun x _ => ?_⟩
  simp [compositeValue, sq_nonneg]

theorem quadratic_bound : HasStartBound Q Z (1 / 6) 1 1 (1 / 2) := by
  have hb : HasLuoTsengErrorBound Q Z (1 / 6) (1 / 2) 2 1 := by
    refine ⟨⟨0, min_zero⟩, fun x _ _ => (infDist_le_dist_of_mem min_zero).trans ?_⟩
    rw [mapping, dist_zero_right, norm_mul]
    norm_num
    linarith
  exact startBound_of_luoTseng (isProperFunction_zero _) (convex_realEpigraph_zero _)
    lowerSemicontinuous_const (by norm_num) one_pos hb ⟨EReal.zero_ne_top, by norm_num [compositeValue]⟩
    (by norm_num [mapping])

theorem accepted_rates (n : ℕ) :
    let s := U n
    s.residual ≤ 2 / 2 ^ s.accepted ∧
      infDist s.point (minimizers (compositeValue Q Z) (effectiveDomain Z)) ≤ 1 / 2 ^ s.accepted ∧
      (0 < s.accepted → s.point ^ 2 ≤ 3 * (1 / 2 ^ (s.accepted - 1)) ^ 2) := by
  intro s
  refine ⟨?_, ?_, fun ha => ?_⟩
  · rw [s.residual_eq]
    refine (residual_le Q Z (1 / 6) 1 1 n).trans ?_
    rw [mapping, mul_one, Real.norm_of_nonneg two_pos.le]
  · refine (distance_le quadratic_bound (by norm_num) n).trans ?_
    rw [mapping, mul_one, Real.norm_of_nonneg two_pos.le]
    exact le_of_eq (by ring)
  · have h := gap_le (even_two.convexOn_pow (𝕜 := ℝ)) (fun x => (grad x).differentiableAt)
      grad_lipschitz (isProperFunction_zero _) (convex_realEpigraph_zero _) lowerSemicontinuous_const
      (by norm_num) (by norm_num) quadratic_bound (by norm_num) one_pos min_zero n ha
    norm_num [compositeValue, mapping] at h
    exact h.trans_eq (by ring)

theorem work_to_one : ∃ n ≤ 5, (U n).residual ≤ 1 ∧ (U n).work ≤ 37 := by
  have h := complexity_residual (even_two.convexOn_pow (𝕜 := ℝ))
    (fun x => (grad x).differentiableAt) grad_lipschitz (isProperFunction_zero _)
    (convex_realEpigraph_zero _) lowerSemicontinuous_const (by norm_num) (by norm_num)
    quadratic_bound one_pos EReal.zero_ne_top one_pos
  norm_num [mapping, rejectionLimit, show Nat.clog 2 11 = 4 by decide,
    show Nat.clog 2 2 = 1 by decide] at h
  obtain ⟨n, hn, hr, hw⟩ := h
  refine ⟨n, hn, ?_, by omega⟩
  rw [State.residual_eq, mapping]
  norm_num
  exact hr

end Optimlib.Examples.AdaptiveRestart

#print axioms Optimlib.AdaptiveRestart.State
#print axioms Optimlib.AdaptiveRestart.initial
#print axioms Optimlib.AdaptiveRestart.State.trial
#print axioms Optimlib.AdaptiveRestart.State.reject
#print axioms Optimlib.AdaptiveRestart.accepts
#print axioms Optimlib.AdaptiveRestart.step
#print axioms Optimlib.AdaptiveRestart.run
#print axioms Optimlib.AdaptiveRestart.State.evaluations
#print axioms Optimlib.AdaptiveRestart.State.work
#print axioms Optimlib.AdaptiveRestart.run_succ
#print axioms Optimlib.AdaptiveRestart.step_of_zero
#print axioms Optimlib.AdaptiveRestart.step_of_accepts
#print axioms Optimlib.AdaptiveRestart.step_of_reject
#print axioms Optimlib.AdaptiveRestart.step_cost
#print axioms Optimlib.AdaptiveRestart.accounting
#print axioms Optimlib.AdaptiveRestart.residual_le
#print axioms Optimlib.AdaptiveRestart.run_mem
#print axioms Optimlib.AdaptiveRestart.HasStartBound
#print axioms Optimlib.AdaptiveRestart.startBound_of_luoTseng
#print axioms Optimlib.AdaptiveRestart.distance_le
#print axioms Optimlib.AdaptiveRestart.stopped_iff
#print axioms Optimlib.AdaptiveRestart.trial_gap_le
#print axioms Optimlib.AdaptiveRestart.trial_residual_le
#print axioms Optimlib.AdaptiveRestart.accepts_of_length
#print axioms Optimlib.AdaptiveRestart.gap_le
#print axioms Optimlib.AdaptiveRestart.rejectionLimit
#print axioms Optimlib.AdaptiveRestart.rejectionLimit_spec
#print axioms Optimlib.AdaptiveRestart.rejected_le
#print axioms Optimlib.AdaptiveRestart.complexity
#print axioms Optimlib.AdaptiveRestart.complexity_residual
#print axioms Optimlib.Examples.AdaptiveRestart.grad
#print axioms Optimlib.Examples.AdaptiveRestart.grad_lipschitz
#print axioms Optimlib.Examples.AdaptiveRestart.mapping
#print axioms Optimlib.Examples.AdaptiveRestart.first
#print axioms Optimlib.Examples.AdaptiveRestart.second
#print axioms Optimlib.Examples.AdaptiveRestart.reject_despite_decrease
#print axioms Optimlib.Examples.AdaptiveRestart.retry_accepted
#print axioms Optimlib.Examples.AdaptiveRestart.zero_stops
#print axioms Optimlib.Examples.AdaptiveRestart.min_zero
#print axioms Optimlib.Examples.AdaptiveRestart.quadratic_bound
#print axioms Optimlib.Examples.AdaptiveRestart.accepted_rates
#print axioms Optimlib.Examples.AdaptiveRestart.work_to_one
