module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ShiftedGaussian

private theorem base_step {x : ℝ} (hx : 0 < x) :
    16 + Real.sqrt ((x + 2) / 4096) ≤
      Real.exp (2 / x) * (16 + Real.sqrt (x / 4096)) := by
  have h : 1 ≤ 2 / x + 1 := le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 / x)) (by positivity))
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left (by norm_num) h) ?_
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  calc
    (x + 2) / 4096 = (2 / x + 1) * (x / 4096) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide)) (by positivity)

private theorem base_sq_le {x : ℝ} (hx : 1048576 ≤ x) :
    Real.exp 2 * (16 + Real.sqrt ((x + 2) / 4096)) ^ 2 ≤
      Real.exp (-2) * (x / 2 + 1 / 4) := by
  have he : Real.exp (2 + 2) ≤ 256 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    rw [show (2 + 2 : ℝ) = (8 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) h 8).trans (by norm_num)
  have hs : 16 ≤ Real.sqrt ((x + 2) / 4096) := Real.le_sqrt_of_sq_le (by linarith)
  apply (mul_le_mul_iff_right₀ (Real.exp_pos 2)).mp
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]
  calc
    _ ≤ 256 * (Real.sqrt ((x + 2) / 4096) + Real.sqrt ((x + 2) / 4096)) ^ 2 := by gcongr
    _ = 1024 * ((x + 2) / 4096) := by
      rw [← two_mul, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    _ ≤ _ := by linarith

private theorem small_time_step (l : ℕ) (hl : 1048576 ≤ (l : ℝ)) :
    (16 + Real.sqrt (((l : ℝ) + 2) / 4096)) ^ (l + 2) ≤
      Real.exp (-2) * ((l : ℝ) / 2 + 1 / 4) * (16 + Real.sqrt ((l : ℝ) / 4096)) ^ l := by
  have hp : 0 < (l : ℝ) := by linarith
  rw [pow_add]
  calc
    _ ≤ (Real.exp (2 / (l : ℝ)) * (16 + Real.sqrt ((l : ℝ) / 4096))) ^ l *
        (16 + Real.sqrt (((l : ℝ) + 2) / 4096)) ^ 2 := by
      gcongr
      exact base_step hp
    _ = Real.exp 2 * (16 + Real.sqrt (((l : ℝ) + 2) / 4096)) ^ 2 *
        (16 + Real.sqrt ((l : ℝ) / 4096)) ^ l := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hp.ne', mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (base_sq_le hl) (by positivity)

theorem exists_small_time_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ l : ℕ,
    (16 + Real.sqrt ((l : ℝ) / 4096)) ^ l * Real.Gamma (1 / 4) ≤
      C * Real.exp (-c * (l : ℝ)) * Real.Gamma ((l : ℝ) / 2 + 1 / 4) := by
  let f (l : ℕ) := (16 + Real.sqrt ((l : ℝ) / 4096)) ^ l * Real.Gamma (1 / 4) /
    (Real.exp (-1 * (l : ℝ)) * Real.Gamma ((l : ℝ) / 2 + 1 / 4))
  obtain ⟨C, hC⟩ := ((Set.finite_Iio (1048578 : ℕ)).image f).bddAbove
  refine ⟨max C 1, 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), zero_lt_one, ?_⟩
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hl : l < 1048578
    · have hbound : f l ≤ C := hC ⟨l, hl, rfl⟩
      rw [mul_assoc]
      exact (div_le_iff₀ (by positivity)).mp (hbound.trans (le_max_left _ _))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ l by omega)
    have hk : 1048576 ≤ (k : ℝ) := by exact_mod_cast (show 1048576 ≤ k by omega)
    have hp : 0 < (k : ℝ) / 2 + 1 / 4 := by positivity
    push_cast
    calc
      _ ≤ Real.exp (-2) * ((k : ℝ) / 2 + 1 / 4) *
          (16 + Real.sqrt ((k : ℝ) / 4096)) ^ k * Real.Gamma (1 / 4) :=
        mul_le_mul_of_nonneg_right (small_time_step k hk) (by positivity)
      _ ≤ Real.exp (-2) * ((k : ℝ) / 2 + 1 / 4) *
          (max C 1 * Real.exp (-1 * (k : ℝ)) * Real.Gamma ((k : ℝ) / 2 + 1 / 4)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih k (by omega)) (by positivity)
      _ = _ := by
        rw [show ((k : ℝ) + 2) / 2 + 1 / 4 = (k / 2 + 1 / 4 : ℝ) + 1 by ring,
          Real.Gamma_add_one hp.ne', show -1 * ((k : ℝ) + 2) = -1 * (k : ℝ) + -2 by ring,
          Real.exp_add]
        ring

private theorem one_add_pow_le (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ l ≤ 1 + (l : ℝ) * x * Real.exp ((l : ℝ) * x) := by
  calc
    _ ≤ Real.exp x ^ l := by
      rw [add_comm]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) l
    _ = Real.exp ((l : ℝ) * x) := (Real.exp_natCast_mul l x).symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((l : ℝ) * x)))
        (Real.exp_nonneg ((l : ℝ) * x))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith

theorem exists_large_time_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ l : ℕ,
    (1 + 8 * Real.exp (-(l : ℝ) / 65536)) ^ l ≤ 1 + C * Real.exp (-c * (l : ℝ)) := by
  refine ⟨1048576 * Real.exp 1048576, 1 / 131072, by positivity, by positivity, ?_⟩
  intro l
  have h : (l : ℝ) * (8 * Real.exp (-(l : ℝ) / 65536)) ≤
      1048576 * Real.exp (-(1 / 131072) * (l : ℝ)) := by
    calc
      _ ≤ 131072 * Real.exp ((l : ℝ) / 131072) * (8 * Real.exp (-(l : ℝ) / 65536)) := by
        gcongr
        linarith [Real.add_one_le_exp ((l : ℝ) / 131072)]
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add,
          show (l : ℝ) / 131072 + -(l : ℝ) / 65536 = -(1 / 131072) * (l : ℝ) by ring]
        norm_num
  have hb := h.trans (mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (by simp)))
  calc
    _ ≤ _ := one_add_pow_le l (x := 8 * Real.exp (-(l : ℝ) / 65536)) (by positivity)
    _ ≤ 1 + 1048576 * Real.exp (-(1 / 131072) * (l : ℝ)) * Real.exp 1048576 := by gcongr
    _ = _ := by ring

end Optimlib.ShiftedGaussian
