module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.GridWidth

noncomputable def identityBits (n m k : ℕ) : ℕ :=
  ⌈(2 * (k : ℝ) + 4) * m * Real.logb 2 n⌉₊

variable {n m k r ℓ : ℕ}

private theorem triangle_le_sq (hn : 2 ≤ n) : n * (n + 1) / 2 ≤ n ^ 2 := by
  apply Nat.div_le_of_le_mul
  calc
    n * (n + 1) ≤ n * (n + n) := Nat.mul_le_mul_left n (by omega)
    _ = 2 * n ^ 2 := by ring

private theorem two_mul_le_sq (hn : 2 ≤ n) : 2 * n ≤ n ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul_right n hn

private theorem pow_le_two_rpow (hn : 2 ≤ n) {e : ℕ} {x : ℝ}
    (hx : (e : ℝ) * Real.logb 2 n ≤ x) : (n : ℝ) ^ e ≤ (2 : ℝ) ^ x := by
  have hn' : 0 < n := by omega
  rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.logb_pow]
  exact hx

theorem identity_cost_le (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m < n * (n + 1) / 2) (k : ℕ) :
    2 * m * ((2 * n) ^ m) ^ k ≤ 2 ^ identityBits n m k := by
  have hscale : 2 * m ≤ n ^ 3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul hn (hmn.le.trans (triangle_le_sq hn))
  calc
    _ ≤ n ^ 3 * ((n ^ 2) ^ m) ^ k := by gcongr; exact two_mul_le_sq hn
    _ = n ^ (3 + 2 * m * k) := by rw [pow_add, pow_mul, pow_mul]
    _ ≤ n ^ ((2 * k + 4) * m) := Nat.pow_le_pow_right (by omega) (by linarith only [hm])
    _ ≤ 2 ^ identityBits n m k := by
      have h : (((2 * k + 4) * m : ℕ) : ℝ) * Real.logb 2 n ≤ identityBits n m k := by
        push_cast
        exact Nat.le_ceil _
      have hp := pow_le_two_rpow hn h
      rw [Real.rpow_natCast] at hp
      exact_mod_cast hp

theorem identity_tail_le (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m < n * (n + 1) / 2) (hk : 1 ≤ k) :
    2 * (m : ℝ) / 2 ^ identityBits n m k ≤ 1 / (n : ℝ) ^ m := by
  have hn' : 0 < n := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow : n ^ m ≤ ((2 * n) ^ m) ^ k :=
    (Nat.pow_le_pow_left (show n ≤ 2 * n by omega) m).trans (Nat.le_self_pow (Nat.ne_of_gt hk) _)
  exact_mod_cast (Nat.mul_le_mul_left (2 * m) hpow).trans (identity_cost_le hn hm hmn k)

private theorem one_le_logb (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

private theorem ceil_mul_le {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) :
    (⌈a * x⌉₊ : ℝ) ≤ (a + 1) * x := by
  rw [add_mul, one_mul]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_right hx _)

theorem identity_bits_le (hn : 2 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    ((m * identityBits n m k : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 5) * m ^ 2 * Real.logb 2 n := by
  have hx : 1 ≤ (m : ℝ) * Real.logb 2 n := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hm) (one_le_logb hn)
  rw [Nat.cast_mul, identityBits, mul_assoc (2 * (k : ℝ) + 4)]
  calc
    _ ≤ (m : ℝ) * ((2 * k + 4 + 1) * (m * Real.logb 2 n)) := by
      gcongr
      exact ceil_mul_le (by positivity) hx
    _ = _ := by ring

theorem full_bits_le (hn : 2 ≤ n) (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ((m * (n * (n + 1) / 2) * ⌈C * Real.logb 2 n⌉₊ : ℕ) : ℝ) ≤
      (C + 1) * m * n ^ 2 * Real.logb 2 n := by
  rw [Nat.cast_mul, Nat.cast_mul]
  have htri : ((n * (n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast triangle_le_sq hn
  calc
    _ ≤ (m : ℝ) * n ^ 2 * ((C + 1) * Real.logb 2 n) := by
      gcongr
      exact ceil_mul_le hC (one_le_logb hn)
    _ = _ := by ring

theorem pow_le_of_logb_le (hn : 2 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (hℓ : 2 * (k : ℝ) / γ * r * Real.logb 2 n ≤ ℓ) :
    (2 * (n : ℝ)) ^ (k * r) ≤ (2 : ℝ) ^ (γ * ℓ) := by
  have hbase : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast two_mul_le_sq hn
  refine (pow_le_pow_left₀ (by positivity) hbase (k * r)).trans ?_
  rw [← pow_mul]
  apply pow_le_two_rpow hn
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hγ, mul_comm (ℓ : ℝ)] at hℓ
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hℓ

end Optimlib.GridWidth
