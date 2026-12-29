module

public import Optimlib.Analysis.FiniteSampling

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.SAGA

structure State (ι H : Type*) where
  x : H
  table : ι → H
  mean : H

variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (g : ι → H → H) (η : ℝ) (x₀ : H) (s : State ι H) (i : ι)

noncomputable def estimator : H := g i s.x - s.table i + s.mean

noncomputable def factor (μ η : ℝ) (n : ℕ) : ℝ := 1 - min (μ * η) (1 / (2 * n))

variable [Fintype ι]

noncomputable def init : State ι H :=
  let t := fun j => g j x₀
  ⟨x₀, t, uniformMean t⟩

variable [DecidableEq ι]

noncomputable def step : State ι H :=
  let y := g i s.x
  let d := y - s.table i
  ⟨s.x - η • (d + s.mean), Function.update s.table i y,
    s.mean + (Fintype.card ι : ℝ)⁻¹ • d⟩

theorem step_x : (step g η s i).x = s.x - η • estimator g s i := rfl

theorem step_init_x : (step g η (init g x₀) i).x = x₀ - η • uniformMean (fun j => g j x₀) := by
  simp [step, init]

theorem step_table : (step g η s i).table i = g i s.x := Function.update_self ..

theorem step_table_of_ne {j : ι} (h : j ≠ i) : (step g η s i).table j = s.table j :=
  Function.update_of_ne h _ _

theorem step_mean : (step g η s i).mean = s.mean +
    (Fintype.card ι : ℝ)⁻¹ • (g i s.x - s.table i) := rfl

private theorem mean_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → E) (b : E) : uniformMean (Function.update a i b) =
      uniformMean a + (Fintype.card ι : ℝ)⁻¹ • (b - a i) := by
  rw [← sub_eq_iff_eq_add', uniformMean, uniformMean, ← smul_sub, ← sum_sub_distrib,
    Fintype.sum_eq_single i (fun j hj => by rw [Function.update_of_ne hj, sub_self]),
    Function.update_self]

theorem step_invariant (hs : s.mean = uniformMean s.table) :
    (step g η s i).mean = uniformMean (step g η s i).table := by
  rw [step_mean, hs]
  exact (mean_update i s.table (g i s.x)).symm

theorem step_singleton [Subsingleton ι] (hs : s.mean = uniformMean s.table) :
    (step g η s i).x = s.x - η • g i s.x := by
  have : Nonempty ι := ⟨i⟩
  have h : s.mean = s.table i := hs.trans <| by
    simpa only [show (fun _ : ι => s.table i) = s.table from
      funext fun j => congrArg s.table (Subsingleton.elim _ j)] using
        uniformMean_const (ι := ι) (s.table i)
  rw [step_x, estimator, h, sub_add_cancel]

theorem expect_step_table [Nonempty ι] (loss : ι → H → ℝ) :
    (𝔼 a, 𝔼 j, loss j ((step g η s a).table j)) =
      (1 - 1 / (Fintype.card ι : ℝ)) * (𝔼 j, loss j (s.table j)) +
      (𝔼 j, loss j (g j s.x)) / Fintype.card ι := by
  have h (a : ι) : (𝔼 j, loss j ((step g η s a).table j)) =
      (𝔼 j, loss j (s.table j)) + (Fintype.card ι : ℝ)⁻¹ *
        (loss a (g a s.x) - loss a (s.table a)) := by
    have he : (fun j => loss j ((step g η s a).table j)) =
        Function.update (fun j => loss j (s.table j)) a (loss a (g a s.x)) := by
      funext j
      by_cases hj : j = a
      · rw [hj, step_table, Function.update_self]
      · rw [step_table_of_ne g η s a hj, Function.update_of_ne hj]
    rw [← uniformMean_real, he, mean_update, uniformMean_real, smul_eq_mul]
  simp only [h, expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_sub_distrib]
  ring

variable {N : ℕ} (ω : Fin N → ι)

noncomputable def runWithCost : ℕ → State ι H × ℕ
  | 0 => (init g x₀, Fintype.card ι)
  | k + 1 =>
    let prev := runWithCost k
    if hk : k < N then (step g η prev.1 (ω ⟨k, hk⟩), prev.2 + 1) else prev

noncomputable def run (k : ℕ) : State ι H := (runWithCost g η x₀ ω k).1

theorem run_zero : run g η x₀ ω 0 = init g x₀ := rfl

theorem run_succ (k : Fin N) : run g η x₀ ω (k.val + 1) =
    step g η (run g η x₀ ω k.val) (ω k) := by
  simp only [run, runWithCost, dite_eq_left k.isLt]

theorem gradient_evaluations {k : ℕ} (hk : k ≤ N) :
    (runWithCost g η x₀ ω k).2 = Fintype.card ι + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runWithCost, dite_eq_left (show k < N from hk), ih (Nat.le_of_succ_le hk)]
    rfl

theorem run_invariant {k : ℕ} (hk : k ≤ N) :
    (run g η x₀ ω k).mean = uniformMean (run g η x₀ ω k).table := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_succ g η x₀ ω ⟨k, hk⟩]
    exact step_invariant g η _ _ (ih (Nat.le_of_succ_le hk))

theorem adapted {k : ℕ} (hk : k ≤ N) :
    PrefixAdapted k (fun ω : Fin N → ι => run g η x₀ ω k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro ω ω' hω
    dsimp only
    rw [run_succ g η x₀ ω ⟨k, hk⟩, run_succ g η x₀ ω' ⟨k, hk⟩]
    exact PrefixAdapted.sample (i := ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk)) (fun a t => step g η t a)
      ω ω' hω

end Optimlib.SAGA
