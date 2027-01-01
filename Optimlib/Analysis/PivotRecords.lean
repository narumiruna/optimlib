module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Finset

namespace Optimlib.PivotRecords

def size (j : ℕ) : ℕ := j * (j + 1) / 2

theorem size_succ (j : ℕ) : size (j + 1) = size j + (j + 1) := by
  unfold size
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring]
  omega

private theorem le_size_self (m : ℕ) : m ≤ size m := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => rw [size_succ]; omega

theorem exists_size_ge (m : ℕ) : ∃ j, m ≤ size j := ⟨m, le_size_self m⟩

def rank (m : ℕ) : ℕ := Nat.find (exists_size_ge m)

variable {n m s j : ℕ}

theorem rank_le_self (m : ℕ) : rank m ≤ m :=
  Nat.find_min' (exists_size_ge m) (le_size_self m)

theorem rank_le_of_lt_size (hmn : m < size n) : rank m ≤ n :=
  Nat.find_min' (exists_size_ge m) hmn.le

theorem le_size_rank (m : ℕ) : m ≤ size (rank m) :=
  Nat.find_spec (exists_size_ge m)

theorem size_lt_of_lt_rank (hj : j < rank m) : size j < m :=
  lt_of_not_ge (Nat.find_min (exists_size_ge m) hj)

theorem size_rank_le (m : ℕ) : size (rank m) ≤ 3 * m := by
  have hr := rank_le_self m
  cases h : rank m with
  | zero => simp [size]
  | succ j =>
    have := size_lt_of_lt_rank (show j < rank m by omega)
    rw [size_succ]
    omega

abbrev Record (n m : ℕ) :=
  Fin m × Bool × Option (Fin n) × {J : Finset (Fin n) // J.card ≤ rank m}

theorem card (n m : ℕ) : Fintype.card (Record n m) =
    2 * m * (n + 1) * ∑ j ∈ range (rank m + 1), n.choose j := by
  have h : Fintype.card {J : Finset (Fin n) // J.card ≤ rank m} =
      ∑ j ∈ range (rank m + 1), n.choose j := by
    rw [Fintype.card_subtype]
    simpa only [mem_range, Nat.lt_succ_iff, univ_filter_card_eq, card_powersetCard,
      card_univ, Fintype.card_fin] using
      (sum_card_fiberwise_eq_card_filter (univ : Finset (Finset (Fin n)))
        (range (rank m + 1)) Finset.card).symm
  simp only [Record, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option, h]
  ring

theorem card_le (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m < size n) :
    Fintype.card (Record n m) ≤ n ^ (8 * m) := by
  have hn2 : n + 1 ≤ n ^ 2 := by
    rw [sq]
    exact (show n + 1 ≤ 2 * n by omega).trans (Nat.mul_le_mul_right n hn)
  have hm3 : 2 * m ≤ n ^ 3 := by
    unfold size at hmn
    rw [pow_succ']
    exact (show 2 * m ≤ n * (n + 1) by omega).trans (Nat.mul_le_mul_left n hn2)
  have hsum : ∑ j ∈ range (rank m + 1), n.choose j ≤ n ^ 2 * n ^ m := by
    have hr := rank_le_of_lt_size hmn
    have h : rank m + 1 ≤ n ^ 2 := by omega
    refine (sum_le_card_nsmul _ _ (n ^ m) ?_).trans ?_
    · intro j hj
      exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right (by omega)
        ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (rank_le_self m)))
    · rw [card_range, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ h
  rw [card]
  calc
    _ ≤ n ^ 3 * n ^ 2 * (n ^ 2 * n ^ m) := Nat.mul_le_mul (Nat.mul_le_mul hm3 hn2) hsum
    _ = n ^ (3 + 2 + (2 + m)) := by rw [pow_add, pow_add, pow_add]
    _ ≤ n ^ (8 * m) := Nat.pow_le_pow_right (by omega) (by omega)

def columns (m j : ℕ) : ℕ := if j = rank m then size j else size j + m - 1

def params (m s j : ℕ) : ℕ := if j = rank m then s else s + size j - 1

theorem counts_of_lt_rank (hs : 1 ≤ s) (hsm : s < m) (hj : j < rank m) :
    columns m j ≤ 3 * m ∧ params m s j + (m - s) = columns m j := by
  rw [columns, params, ite_eq_right hj.ne, ite_eq_right hj.ne]
  have := size_lt_of_lt_rank hj
  omega

theorem counts (hs : 1 ≤ s) (hsm : s < m) (hj : j ≤ rank m) :
    columns m j ≤ 3 * m ∧ params m s j + (m - s) ≤ columns m j := by
  rcases hj.eq_or_lt with rfl | h
  · rw [columns, params, ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨size_rank_le m, ?_⟩
    rw [Nat.add_sub_of_le hsm.le]
    exact le_size_rank m
  · obtain ⟨hc, hp⟩ := counts_of_lt_rank hs hsm h
    exact ⟨hc, hp.le⟩

end Optimlib.PivotRecords
