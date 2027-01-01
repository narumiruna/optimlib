module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib

structure AdaptiveSign where
  probe : ℕ → ℚ × ℕ
  fallback : Unit → Bool × ℕ

namespace AdaptiveSign

def radius (q : ℕ) : ℚ := 1 / 2 ^ q / 2

def runFrom (a : AdaptiveSign) : ℕ → ℕ → Bool × ℕ
  | 0, _ => a.fallback ()
  | fuel + 1, i =>
    let p := a.probe (2 ^ i)
    if radius (2 ^ i) < |p.1| then (decide (0 < p.1), p.2)
    else
      let r := runFrom a fuel (i + 1)
      (r.1, p.2 + r.2)

def run (a : AdaptiveSign) (B : ℕ) : Bool × ℕ :=
  a.runFrom (Nat.clog 2 B) 0

def Accurate (a : AdaptiveSign) (f : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → |((a.probe q).1 : ℝ) - f| ≤ 1 / 2 ^ q / 2

def CostBound (a : AdaptiveSign) (A k B : ℕ) : Prop :=
  (∀ q : ℕ, 0 < q → (a.probe q).2 ≤ A * q ^ k) ∧ (a.fallback ()).2 ≤ A * B ^ k

def budget (A k q : ℕ) : ℕ := 2 * (A * (2 * q) ^ k)

variable {a : AdaptiveSign} {f : ℝ} {A k B q : ℕ}

private theorem cast_radius (q : ℕ) : (radius q : ℝ) = 1 / 2 ^ q / 2 := by
  simp [radius]

private theorem certified {z : ℚ} {P : Prop} (he : |(z : ℝ) - f| ≤ 1 / 2 ^ q / 2)
    (hs : radius q < |z|) (hp : 0 < f → P) (hn : f < 0 → ¬P) :
    decide (0 < z) = true ↔ P := by
  rw [decide_eq_true_eq, ← Rat.cast_pos (K := ℝ)]
  rw [← Rat.cast_lt (K := ℝ), cast_radius, Rat.cast_abs] at hs
  have hr : 0 ≤ 1 / (2 : ℝ) ^ q / 2 := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp he
  rcases lt_abs.mp hs with h | h
  · exact iff_of_true (hr.trans_lt h) (hp (by linarith))
  · exact iff_of_false (by linarith) (hn (by linarith))

theorem run_correct {P : Prop} (ha : a.Accurate f) (hp : 0 < f → P) (hn : f < 0 → ¬P)
    (he : (a.fallback ()).1 = true ↔ P) (B : ℕ) : (a.run B).1 = true ↔ P := by
  suffices ∀ fuel i, (a.runFrom fuel i).1 = true ↔ P from this _ _
  intro fuel
  induction fuel with
  | zero => exact fun _ => he
  | succ fuel ih =>
    intro i
    rw [runFrom]
    dsimp only
    split
    · exact certified (ha _ (Nat.two_pow_pos i)) ‹_› hp hn
    · exact ih (i + 1)

private theorem unresolved {z : ℚ} (he : |(z : ℝ) - f| ≤ 1 / 2 ^ q / 2)
    (hs : ¬ radius q < |z|) : |f| ≤ 1 / 2 ^ q := by
  rw [← Rat.cast_lt (K := ℝ), cast_radius, Rat.cast_abs] at hs
  have h := abs_sub_abs_le_abs_sub f (z : ℝ)
  rw [abs_sub_comm] at h
  linarith [le_of_not_gt hs]

private theorem runFrom_cost (ha : a.Accurate f) (hc : a.CostBound A k B) (hk : 0 < k)
    (hstop : B ≤ q ∨ 1 / 2 ^ q < |f|) (fuel i : ℕ) (hcap : i + fuel = Nat.clog 2 B)
    (hi : 2 ^ i ≤ 2 * q) : (a.runFrom fuel i).2 + A * (2 ^ i) ^ k ≤ budget A k q := by
  induction fuel generalizing i with
  | zero =>
    have hB : B ≤ 2 ^ i := by simpa [← hcap] using Nat.le_pow_clog (by decide : 1 < 2) B
    have ht := hc.2.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hB k))
    have hu := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hi k)
    rw [runFrom, budget]
    omega
  | succ fuel ih =>
    have hp := hc.1 _ (Nat.two_pow_pos i)
    rw [runFrom]
    dsimp only
    split
    · have hu := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hi k)
      unfold budget
      omega
    · rename_i hs
      have hlt : 2 ^ i < q := by
        rcases hstop with h | h
        · exact lt_of_lt_of_le (Nat.pow_lt_of_lt_clog (by omega : i < Nat.clog 2 B)) h
        · apply lt_of_not_ge
          intro hq
          have hu := unresolved (ha _ (Nat.two_pow_pos i)) hs
          exact h.not_ge (hu.trans (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) hq)))
      have hr := ih (i + 1) (by omega) (by rw [pow_succ]; omega)
      have hd : A * (2 ^ i) ^ k * 2 ≤ A * (2 ^ (i + 1)) ^ k := by
        rw [pow_succ, mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_self_pow hk.ne' 2)
      omega

theorem run_cost_le (ha : a.Accurate f) (hc : a.CostBound A k B) (hk : 0 < k) (hq : 0 < q)
    (hstop : B ≤ q ∨ 1 / 2 ^ q < |f|) : (a.run B).2 ≤ budget A k q := by
  exact le_trans (Nat.le_add_right _ _) (runFrom_cost ha hc hk hstop _ 0 (zero_add _)
    (by rw [pow_zero]; omega))

theorem run_cost_bounds
    (ha : a.Accurate f) (hc : a.CostBound A k B) (hk : 0 < k) (hB : 0 < B) (hq : 0 < q) :
    (a.run B).2 ≤ budget A k q * B ^ k ∧
      (budget A k q < (a.run B).2 → |f| ≤ 1 / 2 ^ q) := by
  refine ⟨?_, fun h => le_of_not_gt fun hlt => h.not_ge (run_cost_le ha hc hk hq (.inr hlt))⟩
  refine le_trans (run_cost_le ha hc hk hB (.inl le_rfl)) ?_
  unfold budget
  rw [mul_assoc 2 (A * _), mul_assoc A, ← mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left B hq)) k))

end AdaptiveSign

end Optimlib
