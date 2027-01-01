module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset

theorem sum_inv_sqrt_le {D : ℝ} (hD : 0 ≤ D) (T : Finset ℕ)
    (hT : ∀ a ∈ T, 0 < a ∧ (a : ℝ) ≤ D) :
    (∑ a ∈ T, 1 / Real.sqrt (a : ℝ)) ≤ 2 * Real.sqrt D := by
  have hsub : T ⊆ Ico 1 (⌊D⌋₊ + 1) := fun a ha =>
    mem_Ico.mpr ⟨(hT a ha).1, Nat.lt_succ_of_le (Nat.le_floor (hT a ha).2)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [← sum_Ico_add' _ 0 ⌊D⌋₊ 1, Nat.Ico_zero_eq_range]
  calc
    _ ≤ 2 * ∑ a ∈ range ⌊D⌋₊, (Real.sqrt ↑(a + 1) - Real.sqrt (a : ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [Nat.cast_add_one, div_le_iff₀ (by positivity)]
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) a),
        Real.sq_sqrt (show 0 ≤ (a : ℝ) + 1 by positivity),
        sq_nonneg (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ))]
    _ ≤ _ := by
      rw [sum_range_sub (fun a => Real.sqrt (a : ℝ)), Nat.cast_zero, Real.sqrt_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hD)) (by norm_num)

theorem sum_inv_pow_le {s : ℕ} (hs : 1 ≤ s) (T : Finset ℕ)
    (hT : ∀ a ∈ T, 0 < a) :
    (∑ a ∈ T, 1 / (a : ℝ) ^ (s + 1)) ≤ 1 + 2 * (1 / 2 : ℝ) ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  let N := T.sup id
  have hsub : T ⊆ Ico 1 (N + 2) := fun a ha =>
    mem_Ico.mpr ⟨hT a ha, Nat.lt_add_right 1 (Nat.lt_succ_of_le (le_sup (f := id) ha))⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_eq_sum_Ico_succ_bot (show 1 < N + 2 by omega), ← sum_Ico_add' _ 0 N 2,
    Nat.Ico_zero_eq_range, Nat.cast_one, one_pow, div_one]
  refine add_le_add_right ?_ 1
  calc
    _ ≤ (1 / 2 : ℝ) ^ k * ∑ a ∈ range N, (1 / (↑(a + 1) : ℝ) - 1 / ↑(a + 2)) := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      push_cast
      calc
        _ = (1 / ((a : ℝ) + 2)) ^ k * (1 / ((a : ℝ) + 2) ^ 2) := by
          rw [one_div_pow, one_div_mul_one_div, ← pow_add]
        _ ≤ _ := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (by positivity))) k)
            ?_ (by positivity) (by positivity)
          field_simp
          linarith only
    _ ≤ (1 / 2 : ℝ) ^ k := by
      rw [sum_range_sub' (fun a => 1 / (↑(a + 1) : ℝ)), zero_add, Nat.cast_one, div_one]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    _ = _ := by rw [pow_succ]; ring

end Optimlib.RationalSubspace
