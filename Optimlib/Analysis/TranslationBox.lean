module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset

/-- Tang and Lim (2026), arXiv:2612.27844, equation (43). -/
theorem card_le_box {ι : Type*} [Fintype ι] {W : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (s : Finset (ι → ℤ))
    (hs : ∀ x ∈ s, ∀ i, -r ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (W : ℝ) - 1 + r) :
    (s.card : ℝ) ≤ ((W : ℝ) + 2 * r) ^ Fintype.card ι := by
  classical
  let I := Icc ⌈-r⌉ ⌊(W : ℝ) - 1 + r⌋
  have hsub : s ⊆ Fintype.piFinset (fun _ : ι => I) := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr
      ⟨Int.ceil_le.mpr (hs x hx i).1, Int.le_floor.mpr (hs x hx i).2⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero,
    Int.cast_sub, Int.cast_add, Int.cast_one]
  refine max_le ?_ (add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hr))
  refine (sub_le_sub (add_le_add_left (Int.floor_le _) 1) (Int.le_ceil _)).trans_eq ?_
  rw [sub_add_eq_add_sub, sub_add_cancel, sub_neg_eq_add, add_assoc, two_mul]

end Optimlib.TranslationCount
