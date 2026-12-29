import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.Examples.SagaChecks

open SAGA

theorem singleton {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (η : ℝ) (x₀ : H) {N : ℕ} (ω : Fin N → Fin 1) {k : ℕ} (hk : k ≤ N) :
    (run (fun _ => gradient f) η x₀ ω k).x = gradientDescent f η x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_succ _ _ _ ω ⟨k, hk⟩, step_singleton _ _ _ _
      (run_invariant _ _ _ _ (Nat.le_of_succ_le hk)), gradientDescent_succ]
    exact congrArg (fun x => x - η • gradient f x) (ih (Nat.le_of_succ_le hk))

noncomputable def f (i : Bool) (x : ℝ) : ℝ := if i then x ^ 2 else 0

local notation "G" => (fun i => gradient (f i))

theorem grad (i : Bool) (x : ℝ) : gradient (f i) x = if i then 2 * x else 0 := by
  rw [gradient_eq_deriv']
  cases i
  · exact (hasDerivAt_const x (0 : ℝ)).deriv
  · change deriv (fun y : ℝ => y ^ 2) x = 2 * x
    norm_num [(hasDerivAt_pow 2 x).deriv]

theorem objective (x : ℝ) : uniformObjective f x = x ^ 2 / 2 := by
  norm_num [uniformObjective, expect_eq_sum_div_card, Fintype.sum_bool, f]

theorem model : FiniteSumModel f 2 1 0 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rintro (_ | _)
    · exact convexOn_const (0 : ℝ) convex_univ
    · exact Even.convexOn_pow even_two
  · rintro (_ | _) x
    · exact (hasDerivAt_const x (0 : ℝ)).differentiableAt
    · exact (hasDerivAt_pow 2 x).differentiableAt
  · intro i
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    cases i <;> norm_num [grad, Real.norm_eq_abs, ← mul_sub, abs_mul]
  · rw [strongConvexOn_iff_convex]
    refine (convexOn_const (0 : ℝ) convex_univ).congr fun x _ => ?_
    rw [objective, Real.norm_eq_abs, sq_abs]
    ring
  · intro x
    rw [objective, objective]
    norm_num
    positivity

theorem repeated_sample :
    let x := run G (1 / 12) 12 (fun _ : Fin 2 => true)
    (x 1).x = 11 ∧ (x 1).table true = 24 ∧ (x 1).mean = 12 ∧
    estimator G (x 1) true = 10 ∧ (x 2).x = 61 / 6 ∧
    (x 2).table true = gradient (f true) (x 1).x ∧ (x 2).table false = 0 ∧
    (x 2).mean = 11 ∧ (x 2).table true ≠ gradient (f true) (x 2).x := by
  norm_num [run, runWithCost, init, step, estimator, grad, uniformMean_real,
    expect_eq_sum_div_card, Fintype.sum_bool, Function.update_apply]

theorem early_read :
    let s := run G (1 / 12) 12 (fun _ : Fin 2 => true) 1
    let wrong := fun i => estimator G { step G (1 / 12) s i with x := s.x } i
    (𝔼 i, estimator G s i) = 11 ∧ (𝔼 i, wrong i) = 23 / 2 := by
  norm_num [run, runWithCost, init, step, estimator, grad, uniformMean_real,
    expect_eq_sum_div_card, Fintype.sum_bool, Function.update_apply]

theorem lookahead :
    PrefixAdapted 1 (fun ω : Fin 2 → Bool => run G (1 / 12) 12 ω 1) ∧
    ¬ PrefixAdapted 1 (fun ω : Fin 2 → Bool => (run G (1 / 12) 12 ω 2).table true) := by
  refine ⟨adapted _ _ _ (by decide), fun h => ?_⟩
  have he := h (fun _ => false) (fun i => decide (i.val = 1)) (fun i hi => by
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)])
  norm_num [run, runWithCost, init, step, grad, uniformMean_real,
    expect_eq_sum_div_card, Fintype.sum_bool, Function.update_apply] at he

theorem second_sample (ω : Fin 2 → Bool) :
    resampleMean 1 (fun ξ => tableError f 0 (run G (1 / 12) 12 ξ 2).table) ω = 265 := by
  refine (conditional_tableError f 0 (1 / 12) 12 (1 : Fin 2) ω).trans ?_
  change (1 - 1 / (Fintype.card Bool : ℝ)) * tableError f 0 (run G (1 / 12) 12 ω 1).table +
    gradientError f 0 (run G (1 / 12) 12 ω 1).x / Fintype.card Bool = 265
  norm_num [run, runWithCost, init, step, gradientError, tableError, componentGradients, grad,
    uniformMean_real, expect_eq_sum_div_card, Fintype.sum_bool, Function.update_apply,
    Real.norm_eq_abs, sq_abs]

theorem constant_path {N k : ℕ} (hk : k ≤ N) :
    let s := run G (1 / 12) 12 (fun _ : Fin N => false) k
    s.x = 12 - k ∧ s.table false = 0 ∧ s.table true = 24 ∧ s.mean = 12 := by
  induction k with
  | zero =>
    norm_num [run_zero, init, grad, uniformMean_real, expect_eq_sum_div_card, Fintype.sum_bool]
  | succ k ih =>
    obtain ⟨hx, ha, hb, hm⟩ := ih (Nat.le_of_succ_le hk)
    dsimp only
    rw [run_succ _ _ _ _ ⟨k, hk⟩]
    norm_num [step, Function.update_apply, grad, hx, ha, hb, hm]
    ring

theorem stale_at_optimum :
    let s := run G (1 / 12) 12 (fun _ : Fin 12 => false) 12
    s.x = 0 ∧ gradient (uniformObjective f) s.x = 0 ∧ s.mean = uniformMean s.table ∧
    tableError f 0 s.table = 288 ∧ estimator G s true = -12 ∧ estimator G s false = 12 ∧
    (step G (1 / 12) s true).x ≠ 0 := by
  intro s
  obtain ⟨hx, ha, hb, hm⟩ := constant_path (le_refl 12)
  have he : s.x = 0 := by norm_num at hx; exact hx
  refine ⟨he, he.symm ▸ model.gradient_min, run_invariant _ _ _ _ le_rfl, ?_⟩
  change s.table false = 0 at ha
  change s.table true = 24 at hb
  change s.mean = 12 at hm
  norm_num [step_x, estimator, tableError, expect_eq_sum_div_card, Fintype.sum_bool,
    grad, he, ha, hb, hm, Real.norm_eq_abs]

theorem initial : potential f 0 (1 / 12) (init G 12) = 160 := by
  norm_num [potential_init, gradientError, tableError, componentGradients, grad,
    expect_eq_sum_div_card, Fintype.sum_bool, Real.norm_eq_abs]

theorem factors : factor 1 (1 / 12) 2 = 11 / 12 ∧ factor 1 (1 / 12) 12 = 23 / 24 := by
  norm_num [factor, min_def]

theorem rates (N : ℕ) :
    (𝔼 ω : Fin N → Bool, ‖(run G (1 / 12) 12 ω N).x - 0‖ ^ 2) ≤ (11 / 12) ^ N * 160 ∧
    (𝔼 ω : Fin N → Bool, finiteSumError f 0 (run G (1 / 12) 12 ω N).x) ≤ (11 / 12) ^ N * 160 := by
  constructor
  · simpa only [Fintype.card_bool, factors.1, initial] using
      expected_distance model (η := 1 / 12) (by norm_num) (by norm_num) 12 N
  · have h := expected_error model (η := 1 / 12) (by norm_num) (by norm_num) 12 N
    rw [Fintype.card_bool, factors.1, initial] at h
    simpa using h

theorem budget {ε : ℝ} (hε : 0 < ε) :
    let N := ⌈Real.log (ε / 160) / Real.log (11 / 12)⌉₊
    (𝔼 ω : Fin N → Bool, finiteSumError f 0 (run G (1 / 12) 12 ω N).x) ≤ ε ∧
      ∀ ω : Fin N → Bool, (runWithCost G (1 / 12) 12 ω N).2 = 2 + N := by
  intro N
  constructor
  · apply error_le_epsilon model (by norm_num) (by norm_num) 12 hε
    norm_num [initial, sufficientSteps, factors.1, N]
  · intro ω
    simpa using gradient_evaluations G (1 / 12) 12 ω le_rfl

theorem zero_budget {ε : ℝ} (hε : 0 < ε) :
    (𝔼 ω : Fin 0 → Bool, ‖(run G (1 / 12) 0 ω 0).x - 0‖ ^ 2) ≤ ε := by
  apply distance_le_epsilon model (by norm_num) (by norm_num) 0 hε
  simp [potential_init, gradientError, tableError, componentGradients, sufficientSteps]

#print axioms SAGA.State
#print axioms SAGA.State.x
#print axioms SAGA.State.table
#print axioms SAGA.State.mean
#print axioms SAGA.estimator
#print axioms SAGA.factor
#print axioms SAGA.init
#print axioms SAGA.step
#print axioms SAGA.step_x
#print axioms SAGA.step_init_x
#print axioms SAGA.step_table
#print axioms SAGA.step_table_of_ne
#print axioms SAGA.step_mean
#print axioms SAGA.step_invariant
#print axioms SAGA.step_singleton
#print axioms SAGA.expect_step_table
#print axioms SAGA.runWithCost
#print axioms SAGA.run
#print axioms SAGA.run_zero
#print axioms SAGA.run_succ
#print axioms SAGA.gradient_evaluations
#print axioms SAGA.run_invariant
#print axioms SAGA.adapted
#print axioms SAGA.factor_pos
#print axioms SAGA.factor_lt_one
#print axioms SAGA.sufficientSteps
#print axioms SAGA.potential
#print axioms SAGA.potential_init
#print axioms SAGA.distance_le_potential
#print axioms SAGA.expect_tableError
#print axioms SAGA.conditional_tableError
#print axioms SAGA.conditional_estimator
#print axioms SAGA.expect_step_distance
#print axioms SAGA.expect_step_potential
#print axioms SAGA.conditional_potential
#print axioms SAGA.expected_potential
#print axioms SAGA.expected_distance
#print axioms SAGA.expected_error
#print axioms SAGA.distance_le_epsilon
#print axioms SAGA.error_le_epsilon
#print axioms singleton
#print axioms f
#print axioms grad
#print axioms objective
#print axioms model
#print axioms repeated_sample
#print axioms early_read
#print axioms lookahead
#print axioms second_sample
#print axioms constant_path
#print axioms stale_at_optimum
#print axioms initial
#print axioms factors
#print axioms rates
#print axioms budget
#print axioms zero_budget

end Optimlib.Examples.SagaChecks
